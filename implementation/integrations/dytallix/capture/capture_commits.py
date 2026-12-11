#!/usr/bin/env python3
"""Capture Dytallix commit fixtures for the tower vote root (private).

Runs the Linux binaries that the public `node/scripts/run_tower_e2e.py --out
DIR` built (DIR/bin) on a 4-validator chain in the same container, and saves,
as served by node 0's engine RPC socket (the JSON-RPC body, byte for byte):

    h<H>-header.json       block?height=H     (header H, whose hash is certified)
    h<H>-block.json        block?height=H+1   (its last_commit is LastCommit(H+1))
    h<H>-validators.json   validators?height=H

for two heights with all four validators signing, then stops validator 3 and
saves the first commit with an absent signature. Nothing here is copied into
the public repository; the public script is only loaded and run.

    python3 -I integrations/dytallix/capture/capture_commits.py \
        --bin /tmp/e2e-out/bin --out tests/fixtures/dytallix/commits
"""
import argparse
import base64
import importlib.util
import json
import socket
import subprocess
import sys
import time
from pathlib import Path

IMAGE = 'dyt-tower-e2e-build'
FULL_HEIGHTS = 2  # commits captured with every validator signing
STOPPED = 3  # the validator stopped for the absent-signature commit


def host(args):
    bin_dir, out = args.bin.resolve(), args.out.resolve()
    seccomp = (args.seccomp or bin_dir.parent / 'seccomp.json').resolve()
    for path in (bin_dir / 'run_tower_e2e.py', seccomp):
        if not path.exists():
            raise SystemExit(f'missing {path}: run run_tower_e2e.py --out DIR first')
    out.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    command = ['docker', 'run', '--rm', '--init', '--network', 'none',
               '--security-opt', f'seccomp={seccomp}', '--security-opt', 'no-new-privileges',
               '-v', f'{bin_dir}:/e2e/bin:ro', '-v', f'{here}:/capture:ro', '-v', f'{out}:/out', IMAGE,
               'python3', '-I', '/capture/capture_commits.py', '--inside', '--bin', '/e2e/bin', '--out', '/out']
    print('+ ' + ' '.join(command), flush=True)
    sys.exit(subprocess.run(command).returncode)


def raw_get(home, method, query):
    """The JSON-RPC body bytes of GET /method?query on a node's rpc.sock."""
    request = json.dumps({'version': 1, 'method': 'GET', 'path': f'/{method}', 'query': query,
                          'body_base64': '', 'remote_addr': '127.0.0.1:1'}).encode()
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as conn:
        conn.settimeout(10)
        conn.connect(str(home / 'data' / 'rpc.sock'))
        conn.sendall(len(request).to_bytes(4, 'big') + request)
        length = int.from_bytes(read_exact(conn, 4), 'big')
        response = json.loads(read_exact(conn, length))
    if response.get('status') != 200:
        raise RuntimeError(f'{method}?{query}: status {response.get("status")}')
    body = base64.b64decode(response['body_base64'])
    if json.loads(body).get('error'):
        raise RuntimeError(f'{method}?{query}: {json.loads(body)["error"]}')
    return body


def read_exact(conn, n):
    data = b''
    while len(data) < n:
        chunk = conn.recv(n - len(data))
        if not chunk:
            raise RuntimeError('RPC connection closed')
        data += chunk
    return data


def inside(args):
    spec = importlib.util.spec_from_file_location('tower_e2e', args.bin / 'run_tower_e2e.py')
    e2e = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(e2e)
    scenario = e2e.Scenario(args.bin, Path('/tmp/capture'))
    home = scenario.home(0)

    def save(h):
        (args.out / f'h{h}-header.json').write_bytes(raw_get(home, 'block', f'height={h}'))
        block = raw_get(home, 'block', f'height={h + 1}')
        validators = raw_get(home, 'validators', f'height={h}')
        (args.out / f'h{h}-block.json').write_bytes(block)
        (args.out / f'h{h}-validators.json').write_bytes(validators)
        flags = [s['block_id_flag'] for s in json.loads(block)['result']['block']['last_commit']['signatures']]
        print(f'captured h={h} flags={flags}', flush=True)
        return flags

    try:
        scenario.setup()
        for n in e2e.VALIDATORS:
            scenario.start_node(n)
        first = 3
        scenario.wait_height(0, first + FULL_HEIGHTS + 1, 120)
        for h in range(first, first + FULL_HEIGHTS):
            save(h)
        scenario.stop_node(STOPPED)
        stopped_at = scenario.rpc(0).height()[0]
        h = stopped_at
        deadline = time.monotonic() + 120
        while time.monotonic() < deadline:
            scenario.wait_height(0, h + 2, 60)
            block = json.loads(raw_get(home, 'block', f'height={h + 1}'))
            if any(s['block_id_flag'] == 1 for s in block['result']['block']['last_commit']['signatures']):
                save(h)
                break
            h += 1
        else:
            raise RuntimeError('no commit with an absent signature within 120 s')
    finally:
        scenario.stop_all()


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--bin', type=Path, required=True, help='DIR/bin from run_tower_e2e.py --out DIR')
    parser.add_argument('--out', type=Path, required=True, help='fixture directory')
    parser.add_argument('--seccomp', type=Path, help='seccomp profile (default: BIN/../seccomp.json)')
    parser.add_argument('--inside', action='store_true', help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.inside:
        inside(args)
    else:
        host(args)


if __name__ == '__main__':
    main()
