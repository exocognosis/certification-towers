#!/usr/bin/env python3
"""A CometBFT localnet (kvstore application) on one host, for the QuantumCore reference
integration.

  localnet.py up   --dir DIR [--nodes 4] [--cometbft PATH]   generate, start, wait for blocks
  localnet.py tx   --dir DIR --tx STRING                       commit a transaction; prints its height
  localnet.py down --dir DIR                                   stop the nodes

`up` writes DIR/localnet.json: chain id, the RPC endpoint of every validator node, and pids.
Node i listens on 127.0.0.1, P2P port 26656 + 100 i and RPC port 26657 + 100 i. Every node
is a validator with equal power; the kvstore application keeps the validator set fixed.
"""
import argparse
import json
import os
import pathlib
import re
import signal
import subprocess
import sys
import time
import urllib.parse
import urllib.request

DEFAULT_COMETBFT = pathlib.Path.home() / "Developer" / "cometbft-bin" / "cometbft"


def rpc(url, method, **params):
    query = urllib.parse.urlencode(params)
    with urllib.request.urlopen(f"{url}/{method}?{query}", timeout=30) as r:
        body = json.loads(r.read())
    if "error" in body:
        raise RuntimeError(f"{method}: {body['error']}")
    return body["result"]


def set_config(path, edits):
    """edits: {(section, key): value-literal}; section "" is the top level."""
    section, out = "", []
    for line in path.read_text().splitlines():
        m = re.match(r"^\[(.+)\]\s*$", line)
        if m:
            section = m.group(1)
        k = re.match(r"^(\w+)\s*=", line)
        if k and (section, k.group(1)) in edits:
            line = f"{k.group(1)} = {edits[(section, k.group(1))]}"
        out.append(line)
    path.write_text("\n".join(out) + "\n")


def up(args):
    d = pathlib.Path(args.dir).resolve()
    if (d / "localnet.json").exists():
        sys.exit(f"{d} already has a localnet; run down first")
    d.mkdir(parents=True, exist_ok=True)
    subprocess.run([args.cometbft, "testnet", "--v", str(args.nodes), "--o", str(d),
                    "--populate-persistent-peers=false"], check=True, capture_output=True)
    ids = [subprocess.run([args.cometbft, "show-node-id", "--home", str(d / f"node{i}")],
                          check=True, capture_output=True, text=True).stdout.strip()
           for i in range(args.nodes)]
    for i in range(args.nodes):
        peers = ",".join(f"{ids[j]}@127.0.0.1:{26656 + 100 * j}"
                         for j in range(args.nodes) if j != i)
        set_config(d / f"node{i}" / "config" / "config.toml", {
            ("", "proxy_app"): '"kvstore"',
            ("rpc", "laddr"): f'"tcp://127.0.0.1:{26657 + 100 * i}"',
            ("p2p", "laddr"): f'"tcp://127.0.0.1:{26656 + 100 * i}"',
            ("p2p", "persistent_peers"): f'"{peers}"',
            ("p2p", "allow_duplicate_ip"): "true",
            ("p2p", "addr_book_strict"): "false",
            ("consensus", "timeout_commit"): '"1s"',
        })
    genesis = json.loads((d / "node0" / "config" / "genesis.json").read_text())
    pids = []
    for i in range(args.nodes):
        log = open(d / f"node{i}.log", "w")
        p = subprocess.Popen([args.cometbft, "start", "--home", str(d / f"node{i}")],
                             stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        pids.append(p.pid)
    rpcs = [f"http://127.0.0.1:{26657 + 100 * i}" for i in range(args.nodes)]
    state = {"chain_id": genesis["chain_id"], "rpc": rpcs, "pids": pids,
             "cometbft_version": subprocess.run([args.cometbft, "version"], capture_output=True,
                                                text=True).stdout.strip()}
    (d / "localnet.json").write_text(json.dumps(state, indent=1))
    deadline = time.time() + 120
    while True:
        try:
            if int(rpc(rpcs[0], "status")["sync_info"]["latest_block_height"]) >= 3:
                break
        except OSError:
            pass
        if time.time() > deadline:
            sys.exit("localnet did not produce blocks within 120 s; see node*.log")
        time.sleep(1)
    print(json.dumps(state))


def tx(args):
    state = json.loads((pathlib.Path(args.dir) / "localnet.json").read_text())
    res = rpc(state["rpc"][0], "broadcast_tx_commit", tx=f'"{args.tx}"')
    if res["check_tx"]["code"] != 0 or res["tx_result"]["code"] != 0:
        sys.exit(f"transaction rejected: {res}")
    print(json.dumps({"height": int(res["height"]), "hash": res["hash"]}))


def down(args):
    d = pathlib.Path(args.dir)
    state = json.loads((d / "localnet.json").read_text())
    for pid in state["pids"]:
        try:
            os.killpg(pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
    (d / "localnet.json").rename(d / "localnet.stopped.json")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("command", choices=["up", "tx", "down"])
    ap.add_argument("--dir", required=True)
    ap.add_argument("--nodes", type=int, default=4)
    ap.add_argument("--tx", default=None)
    ap.add_argument("--cometbft", default=str(DEFAULT_COMETBFT))
    args = ap.parse_args()
    {"up": up, "tx": tx, "down": down}[args.command](args)


if __name__ == "__main__":
    main()
