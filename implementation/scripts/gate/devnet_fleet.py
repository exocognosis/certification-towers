#!/usr/bin/env python3
"""Plan 2 Task 9 step 5 (P2-R73, P2-R74, P2-R75): the tower-certifier gate on a Dytallix devnet.

DEVELOPMENT ONLY, on a fleet made with fleet.py: hosts 0 and 1 run the MPC members (fleet.py
provision), host V (fleet.py add --role validators --ipv4-only) runs the Dytallix devnet: the
tower end-to-end fixture's four validators, each with its own RPC adapter on 127.0.0.1 (devnet.py,
in the e2e image built on that x86 host). Each member reads its own validator's node through an
ssh tunnel from its host (local 127.0.0.1:TUNNEL_BASE+n to V's 127.0.0.1:ADAPTER_BASE+n), whose key
V permits for those ports only. Members on host 0 compile and attest their programs; the others
run them precompiled on those attestations (P2-R75).

  devnet_fleet.py validators-provision RUN --dytallix DYTALLIX_CHECKOUT   (towers/public-hooks)
  devnet_fleet.py devnet-start RUN --epoch-length E
  devnet_fleet.py configure RUN --seats 63 --place 0,1,0,1 --parallel 4 --attempt-blocks B
  devnet_fleet.py run RUN --seats-epoch K
  devnet_fleet.py status RUN | collect RUN | devnet-stop RUN
"""
import argparse
import json
import pathlib
import shlex
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import fleet as F  # noqa: E402

TUNNEL_BASE = 26800   # on member hosts: below the MPC party ports (fleet.PORTS)
ADAPTER_BASE = 28800  # on the validators host: devnet.py's adapters (node n on ADAPTER_BASE + n)
DEVNET = "/root/devnet"
E2E_OUT = "/root/e2e-out"
IMAGE = "dyt-tower-e2e-build"


# --- the plan (pure, tested) ---------------------------------------------------------------

def validators_host(st):
    hosts = [h for h in st["hosts"] if h.get("role") == "validators"]
    if len(hosts) != 1:
        raise SystemExit(f"the fleet needs exactly one validators host (fleet.py add --role validators), has {len(hosts)}")
    return hosts[0]


def member_nodes(devnet, addresses):
    """Member i (validator i in the chain's order) -> the devnet node index running that validator."""
    by_address = {a.upper(): int(n) for n, a in devnet["validator_address"].items()}
    missing = [a for a in addresses if a.upper() not in by_address]
    if missing:
        raise SystemExit(f"devnet.json runs no node for validators {missing}")
    return [by_address[a.upper()] for a in addresses]


def tunnel_pairs(nodes):
    """(local port on the member host, adapter port on the validators host) per node, deduplicated."""
    return [(TUNNEL_BASE + n, ADAPTER_BASE + n) for n in sorted(set(nodes))]


def tunnel_unit(validators_ip, key, pairs):
    forwards = " ".join(f"-L 127.0.0.1:{lp}:127.0.0.1:{rp}" for lp, rp in pairs)
    return ("[Unit]\nDescription=tower gate: tunnels to this host's members' own validator nodes\n"
            "After=network-online.target\n\n[Service]\n"
            f"ExecStart=/usr/bin/ssh -N -i {key} -o BatchMode=yes -o ExitOnForwardFailure=yes "
            f"-o ServerAliveInterval=30 -o StrictHostKeyChecking=accept-new {forwards} root@{validators_ip}\n"
            "Restart=always\nRestartSec=5\n\n[Install]\nWantedBy=multi-user.target\n")


def authorized_line(pub, pairs):
    """The validators host accepts the tunnel key for port forwarding to those adapters only."""
    opens = ",".join(f'permitopen="127.0.0.1:{rp}"' for _, rp in pairs)
    return f'restrict,port-forwarding,{opens},command="/bin/false" {pub}'


def setup_args(devnet, addresses, nodes, attempt_blocks, phase_timeout, max_attempts, start_slack=6, batches=1):
    """members_dev setup arguments: dytallix finality on the devnet, each member's own node."""
    return ["--finality", "dytallix", "--chain-id", devnet["chain_id"],
            "--epoch-length", str(devnet["epoch_length"]), "--validator-addresses", ",".join(addresses),
            *[x for i, n in enumerate(nodes) for x in ("--rpc-of", f"{i}=http://127.0.0.1:{TUNNEL_BASE + n}")],
            "--attempt-blocks", str(attempt_blocks), "--phase-timeout", str(phase_timeout),
            "--max-attempts", str(max_attempts), "--attempt-start-slack", str(start_slack),
            *(["--batches", str(batches)] if batches > 1 else [])]


# --- commands --------------------------------------------------------------------------------

def validators_provision(a):
    st = F.load(a.run)
    v = validators_host(st)
    rundir = F.state_path(a.run).parent
    src = pathlib.Path(a.dytallix).resolve()
    head = subprocess.run(["git", "-C", str(src), "rev-parse", "HEAD"], capture_output=True, text=True,
                          check=True).stdout.strip()
    bundle = pathlib.Path(tempfile.mkdtemp()) / "dytallix.bundle"
    subprocess.run(["git", "-C", str(src), "bundle", "create", str(bundle), "HEAD"], check=True, capture_output=True)
    F.scp(bundle, v["ip"], "/root/dytallix.bundle")
    source = pathlib.Path(a.source or st.get("source") or "").resolve()  # the latagg checkout with devnet.py
    devnet_py = source / "integrations" / "dytallix" / "harness" / "devnet.py"
    if not devnet_py.is_file():
        raise SystemExit(f"{devnet_py} not found: pass --source (the checkout fleet.py provision deploys)")
    F.ssh(v["ip"], f"mkdir -p {DEVNET}")
    F.scp(devnet_py, v["ip"], f"{DEVNET}/devnet.py")
    cmd = ("set -e; apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq "
           "docker.io git python3 curl >/dev/null; "
           "GOV=$(curl -s 'https://go.dev/dl/?mode=json' | python3 -c \"import json,sys; "
           "print([r['version'] for r in json.load(sys.stdin) if r['stable']][0])\"); "
           "rm -rf /usr/local/go && curl -sL https://go.dev/dl/$GOV.linux-amd64.tar.gz | tar -C /usr/local -xz; "
           "export PATH=/usr/local/go/bin:$PATH; "
           f"rm -rf /root/dytallix {E2E_OUT} && git clone -q /root/dytallix.bundle /root/dytallix && "
           f"git -C /root/dytallix checkout -q {head} && cd /root/dytallix/node && "
           f"python3 -I scripts/run_tower_e2e.py --out {E2E_OUT} --build-only")
    t0 = time.time()
    with (rundir / "validators-provision.log").open("w") as fh:
        p = subprocess.run(["ssh", *F.SSH_OPTS, f"root@{v['ip']}", cmd], stdout=fh, stderr=subprocess.STDOUT)
    if p.returncode != 0:
        raise SystemExit(f"validators host build failed (exit {p.returncode}); see {rundir / 'validators-provision.log'}")
    st = F.load(a.run)  # fleet.py provision may have saved meanwhile (it runs in parallel)
    st["devnet_commit"], st["devnet_build_seconds"] = head, round(time.time() - t0)
    F.save(a.run, st)
    print(f"validators host {v['name']} built the e2e chain at {head[:7]} in {st['devnet_build_seconds']} s")


def devnet_start(a):
    st = F.load(a.run)
    v = validators_host(st)
    F.ssh(v["ip"], "ufw --force reset >/dev/null && ufw default deny incoming >/dev/null && "
                   "ufw allow 22/tcp >/dev/null && ufw --force enable >/dev/null")  # adapters stay on loopback
    F.ssh(v["ip"], f"docker rm -f devnet >/dev/null 2>&1; rm -rf {DEVNET}/work && "
                   f"docker run -d --name devnet --init --network host "
                   f"--security-opt seccomp={E2E_OUT}/seccomp.json --security-opt no-new-privileges "
                   f"-v {E2E_OUT}/bin:/e2e/bin:ro -v {DEVNET}:{DEVNET} {IMAGE} python3 -I {DEVNET}/devnet.py "
                   f"--bin /e2e/bin --work {DEVNET}/work --epoch-length {a.epoch_length} --adapter-base {ADAPTER_BASE}"
                   f"{' --archive' if a.archive else ''}")
    for _ in range(120):
        r = F.ssh(v["ip"], f"cat {DEVNET}/work/devnet.json", check=False)
        if r.returncode == 0 and r.stdout.strip():
            st["devnet"] = json.loads(r.stdout)
            F.save(a.run, st)
            (F.state_path(a.run).parent / "devnet.json").write_text(r.stdout)
            print(f"devnet up: chain {st['devnet']['chain_id']}, E = {a.epoch_length}, "
                  f"{len(st['devnet']['adapters'])} validators")
            return
        time.sleep(5)
    raise SystemExit("devnet.json did not appear in 10 min; see docker logs devnet on the validators host")


def chain_validators(v):
    """The validator addresses and powers in the chain's order (node 0's adapter, on V)."""
    body = json.loads(F.ssh(v["ip"], f"curl -s 'http://127.0.0.1:{ADAPTER_BASE}/validators?per_page=100'").stdout)
    vals = body["result"]["validators"]
    return [x["address"] for x in vals], [int(x["voting_power"]) for x in vals]


def configure(a):
    st = F.load(a.run)
    v, devnet = validators_host(st), st["devnet"]
    addresses, powers = chain_validators(v)
    place = a.place.split(",")
    if len(place) != len(addresses):
        raise SystemExit(f"--place needs one host per validator ({len(addresses)})")
    nodes = member_nodes(devnet, addresses)
    # tunnels: each member host forwards to its members' own nodes on V
    for token in sorted(set(place)):
        h = F.where(st, token)
        pairs = tunnel_pairs([nodes[i] for i, t in enumerate(place) if t == token])
        key = "/root/.ssh/gate_tunnel"
        F.ssh(h["ip"], f"test -f {key} || ssh-keygen -q -t ed25519 -N '' -C gate-tunnel -f {key}")
        pub = F.ssh(h["ip"], f"cat {key}.pub").stdout.strip()
        # replace this host's previous tunnel line (matched by its key data only), keep every other key
        F.ssh(v["ip"], f"grep -vF {shlex.quote(pub.split()[1])} /root/.ssh/authorized_keys > /root/.ssh/ak.new; "
                       f"echo {shlex.quote(authorized_line(pub, pairs))} >> /root/.ssh/ak.new && "
                       "cat /root/.ssh/ak.new > /root/.ssh/authorized_keys && rm /root/.ssh/ak.new")
        unit = tunnel_unit(v["ip"], key, pairs)
        F.ssh(h["ip"], f"cat > /etc/systemd/system/gate-tunnel.service <<'EOF'\n{unit}EOF\n"
                       "systemctl daemon-reload && systemctl enable --now gate-tunnel.service >/dev/null 2>&1 && "
                       "systemctl restart gate-tunnel.service")
        lp = pairs[0][0]
        for _ in range(30):
            if F.ssh(h["ip"], f"curl -s -m 5 http://127.0.0.1:{lp}/status | grep -q latest_block_height",
                     check=False).returncode == 0:
                break
            time.sleep(2)
        else:
            raise SystemExit(f"host {token}: tunnel to node port {pairs[0][1]} not answering")
    cfg = argparse.Namespace(run=a.run, powers=",".join(map(str, powers)), seats=a.seats, place=a.place,
                             parallel=a.parallel, roster=True, self_compile_hosts={"0"},
                             extra_setup=setup_args(devnet, addresses, nodes, a.attempt_blocks, a.phase_timeout,
                                                    a.max_attempts, a.attempt_start_slack, a.batches))
    F.configure(cfg)
    st = F.load(a.run)
    h0 = st["hosts"][0]
    F.ssh(h0["ip"], f"cat > {F.RUN_DIR}/devnet.json <<'EOF'\n{json.dumps(devnet)}\nEOF")
    st["step5"] = {"place": place, "nodes": nodes, "seats": a.seats, "attempt_blocks": a.attempt_blocks}
    F.save(a.run, st)
    print(f"configured step 5: members {list(enumerate(place))}, own nodes {nodes}; tunnels up")


def run(a):
    st = F.load(a.run)
    h0, s5 = st["hosts"][0], st["step5"]
    work = f"{F.RUN_DIR}/committee-work"
    env = f"LATAGG_SRC={F.REMOTE_REPO} CARGO_TARGET_DIR={F.REMOTE_REPO}/target"
    seats_height = f"--seats-height {a.seats_height} " if a.seats_height else ""
    F.ssh(h0["ip"], f"cd {F.REMOTE_REPO} && ({env} nohup setsid python3 -B integrations/dytallix/harness/certifier.py "
                    f"--devnet {F.RUN_DIR}/devnet.json --work {work} --members-file {F.RUN_DIR}/members.json "
                    f"--seats {s5['seats']} --seats-epoch {a.seats_epoch} --ports {F.PORTS[0]}-{F.PORTS[1]} "
                    f"{seats_height}--phase-timeout {a.phase_timeout} > {F.RUN_DIR}/certifier.log 2>&1 < /dev/null &)")
    for alias in st.get("push", []):  # member 0's programs to the precompiled hosts (P2-R75 attests them)
        F.ssh(h0["ip"], f"cd {F.REMOTE_REPO} && (nohup setsid python3 scripts/gate/push_programs.py "
                        f"--src {F.RUN_DIR}/member-0-state --dest {alias} --while harness/certifier.py "
                        f"> {F.RUN_DIR}.push-{alias}.log 2>&1 < /dev/null &)")
    st["started"] = time.time()
    F.save(a.run, st)
    print("keygen and bootstrap started on host 0; waiting for bootstrap.done to start the other hosts' daemons")
    marker = f"{work}/committee/bootstrap.done"
    deadline = time.time() + a.bootstrap_timeout
    while F.ssh(h0["ip"], f"test -f {marker}", check=False).returncode != 0:
        if time.time() > deadline:
            raise SystemExit(f"no bootstrap.done in {a.bootstrap_timeout} s; see {F.RUN_DIR}/certifier.log on host 0")
        time.sleep(30)
    for i, token in enumerate(s5["place"]):
        if token == "0":
            continue  # host 0's daemons run under certifier.py
        h = F.where(st, token)
        F.ssh(h["ip"], f"cd {F.REMOTE_REPO} && (nohup setsid python3 -B scripts/committee_signing/tower_certifier.py "
                       f"--config /root/members/member-{i}.json --metrics /root/members/metrics-member-{i}.jsonl "
                       f"--retry-s 2 --poll-s 2 > /root/members/daemon-member-{i}.log 2>&1 < /dev/null &)")
    st["daemons_started"] = time.time()
    F.save(a.run, st)
    print("bootstrap done; daemons running on every member host")


def status(a):
    st = F.load(a.run)
    v = validators_host(st)
    print(F.ssh(v["ip"], f"tail -1 {DEVNET}/work/devnet-status.jsonl", check=False).stdout.strip()[:400])
    for h in F.mpc_hosts(st):
        r = F.ssh(h["ip"], f"for f in {F.RUN_DIR}/committee-work/committee/metrics-*.jsonl /root/members/metrics-*.jsonl; "
                           "do [ -f $f ] && echo $f && tail -1 $f | cut -c1-260; done", check=False)
        print(f"host {h['i']}:\n{r.stdout.strip()}")
    left = (st["created"] + st["ttl_hours"] * 3600 - time.time()) / 60
    print(f"watchdog: {left:.0f} min left")


def collect(a):
    st = F.load(a.run)
    F.collect(a)
    v = validators_host(st)
    dst = F.state_path(a.run).parent / "out"
    F.ssh(v["ip"], f"tar czf /root/devnet-out.tgz -C {DEVNET} work", check=False)
    subprocess.run(["scp", "-q", *F.SSH_OPTS, f"root@{v['ip']}:/root/devnet-out.tgz", str(dst / "validators.tgz")])
    print("collected the devnet to", dst / "validators.tgz")


def devnet_stop(a):
    v = validators_host(F.load(a.run))
    F.ssh(v["ip"], "docker stop -t 60 devnet", check=False)
    print("devnet stopped")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    p = sub.add_parser("validators-provision")
    p.add_argument("run")
    p.add_argument("--dytallix", required=True, help="a Dytallix checkout at towers/public-hooks (with --build-only)")
    p.add_argument("--source", default=None, help="the latagg checkout with devnet.py (default: provision's)")
    p = sub.add_parser("devnet-start")
    p.add_argument("run")
    p.add_argument("--epoch-length", type=int, required=True)
    p.add_argument("--no-archive", dest="archive", action="store_false",
                   help="keep only the e2e 45-block horizon (gate3 failed on it: P2-R94)")
    p = sub.add_parser("configure")
    p.add_argument("run")
    p.add_argument("--seats", type=int, default=63)
    p.add_argument("--place", required=True, help="host per validator, in the chain's order")
    p.add_argument("--parallel", type=int, default=4)
    p.add_argument("--attempt-blocks", type=int, required=True)
    p.add_argument("--phase-timeout", type=int, default=3600)
    p.add_argument("--max-attempts", type=int, default=64)
    p.add_argument("--attempt-start-slack", type=int, default=6,
                   help="blocks after a window starts in which an attempt may start (dry run: 2 was too few)")
    p.add_argument("--batches", type=int, default=1,
                   help="concurrent S-attempt batches per window (P2-R89); members_dev must support it")
    p = sub.add_parser("run")
    p.add_argument("run")
    p.add_argument("--seats-epoch", type=int, default=1, help="the rotation's effective epoch")
    p.add_argument("--seats-height", type=int, default=None,
                   help="read the seats at this height instead of seats-epoch * E (a fixed validator set)")
    p.add_argument("--phase-timeout", type=int, default=3600)
    p.add_argument("--bootstrap-timeout", type=int, default=6 * 3600)
    for name in ("status", "collect", "devnet-stop"):
        sub.add_parser(name).add_argument("run")
    a = ap.parse_args()
    {"validators-provision": validators_provision, "devnet-start": devnet_start, "configure": configure,
     "run": run, "status": status, "collect": collect, "devnet-stop": devnet_stop}[a.command](a)


if __name__ == "__main__":
    main()
