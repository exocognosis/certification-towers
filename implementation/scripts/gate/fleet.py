#!/usr/bin/env python3
"""Multi-host gate runs on temporary Hetzner Cloud servers (DEVELOPMENT ONLY).

Every server this script creates carries the label dytallix-gate=RUN and a name
dytallix-gate-RUN-<i>. It never reads, changes or deletes any other server, and `up` refuses
to start if any server outside the fleet lacks delete protection.

  fleet.py up RUN --locations fsn1,nbg1,hel1 [--type ccx23] [--ttl-hours 3]
      create one server per location, wait for ssh, start a local watchdog that deletes the
      fleet after --ttl-hours whatever happens (a detached process; `down` also stops it)
      refuses before creating anything if the new servers' dedicated cores plus those in use
      exceed --core-limit (the account's limit; default 8, raise it once Hetzner approves)
  fleet.py provision RUN [--swap-gb G]
      on every host, in parallel: upload a git bundle of this checkout's HEAD (no public
      repository involved) and run scripts/desktop/install.sh --from-local (MP-SPDZ at the
      pinned commit with the overlay, Rust verifier, n = 3 preflight)
  fleet.py configure RUN [--powers 5,4,3,3] [--seats 15] [--place 0,1,2,0] [--parallel S]
      member i runs on host place[i]; host 0 also runs the coordinator. Writes the members
      setup on host 0, gives each remote member a coordinator key with a forced command
      (member.py only), copies its config, and firewalls the party ports to fleet addresses
  fleet.py run RUN [--certs 3] [--epoch-seconds 3600]
      start scripts/gate/rehearsal.py --prepared on host 0, detached
  fleet.py adopt RUN --ip IP --label L --throwaway [--bootstrap-user ubuntu]
      add a server made elsewhere (another cloud) as a fleet host. It must be a fresh, disposable
      Ubuntu 24.04 VM: configure resets its firewall. Never a Hetzner server of this account
      outside the fleet. With --bootstrap-user, ssh as that user first and copy its key to root
      (AWS-style images). down never deletes an adopted host: delete it in its provider console.
  fleet.py status RUN | collect RUN | down RUN
State: ~/Developer/sim-results/gate-fleet/RUN/fleet.json (and per-host logs).

The n = 15, S = 4 gate (real ~50 ms one-way fsn1 <-> ash; needs a core limit >= 16):
  fleet.py up gate24 --locations fsn1,ash --type ccx33 --ttl-hours 12 --core-limit 16
  fleet.py provision gate24 --swap-gb 16      (S = 4 compile peaks ~35 GB; ccx33 has 32 GB)
  fleet.py configure gate24 --powers 5,4,3,3 --seats 15 --place 0,1,0,0 --parallel 4
  fleet.py run gate24 --certs 24 --epoch-seconds 3600
"""
import argparse
import os
import json
import pathlib
import shlex
import subprocess
import sys
import tempfile
import threading
import time

HCLOUD = ["hcloud", "--context", os.environ.get("GATE_HCLOUD_CONTEXT", "default")]
SSH_KEY_ID = os.environ.get("GATE_HCLOUD_SSH_KEY", "<hcloud-ssh-key-name-or-id>")  # the account's key; used, never modified
LABEL = "dytallix-gate"
REPO = pathlib.Path(__file__).resolve().parents[2]
RESULTS = pathlib.Path.home() / "Developer" / "sim-results" / "gate-fleet"
REMOTE_WORK = "/root/lattice-aggregation-desktop"
REMOTE_REPO = f"{REMOTE_WORK}/lattice-aggregation"
REMOTE_MP = f"{REMOTE_WORK}/mp-spdz"
RUN_DIR = "/root/gate-run"
# Party ports stay below Linux's ephemeral range (32768-60999): gate24 lost a batch to "Address
# already in use" on 32798, where an outgoing connection had taken the port.
PORTS = (28000, 32000)
# The scheduler opens many concurrent ssh sessions to member hosts (S attempts x members); sshd's
# default MaxStartups 10:30:100 dropped them on step6 (2026-11-12), failing certs 2 and 3.
SSHD_CMD = ("printf 'MaxStartups 200:30:400\\nMaxSessions 64\\n' > /etc/ssh/sshd_config.d/gate.conf && "
            "sshd -t && (systemctl restart ssh || systemctl restart sshd); ")
SSH_OPTS = ["-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=accept-new",
            "-o", "UserKnownHostsFile=~/.ssh/known_hosts_gate_fleet", "-o", "ConnectTimeout=10"]


def hc(*args, json_out=False):
    p = subprocess.run(HCLOUD + list(args) + (["-o", "json"] if json_out else []),
                       capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit(f"hcloud {' '.join(args)}: {p.stderr.strip()}")
    return json.loads(p.stdout) if json_out else p.stdout


def create_args(name, server_type, location, run, ipv4_only=False):
    """hcloud server create arguments. ipv4_only: no IPv6 address (each public address counts
    against the account's Primary IPs limit; step 5's three hosts fit only IPv4-only)."""
    return ["server", "create", "--name", name, "--type", server_type, "--image", "ubuntu-24.04",
            "--location", location, "--ssh-key", SSH_KEY_ID, "--label", f"{LABEL}={run}",
            *(["--without-ipv6"] if ipv4_only else [])]


def mpc_hosts(st):
    """The hosts that run MPC members (provisioned with MP-SPDZ); not a validators host."""
    return [h for h in st["hosts"] if h.get("role", "members") == "members"]


def state_path(run):
    return RESULTS / run / "fleet.json"


def load(run):
    return json.loads(state_path(run).read_text())


def save(run, st):
    state_path(run).parent.mkdir(parents=True, exist_ok=True)
    state_path(run).write_text(json.dumps(st, indent=1) + "\n")


def ssh(ip, cmd, check=True, capture=True, timeout=None):
    p = subprocess.run(["ssh", *SSH_OPTS, f"root@{ip}", cmd], capture_output=capture, text=True,
                       timeout=timeout)
    if check and p.returncode != 0:
        raise SystemExit(f"ssh {ip}: {cmd[:80]}: {(p.stderr or '').strip()[-400:]}")
    return p


def scp(src, ip, dst):
    subprocess.run(["scp", "-q", *SSH_OPTS, str(src), f"root@{ip}:{dst}"], check=True)


def forget_host_key(ip):
    """Hetzner reuses addresses: a new fleet server must not inherit an old host key."""
    subprocess.run(["ssh-keygen", "-R", ip, "-f", str(pathlib.Path.home() / ".ssh" / "known_hosts_gate_fleet")],
                   capture_output=True)


def fleet_servers(run):
    return hc("server", "list", "-l", f"{LABEL}={run}", json_out=True) or []


def dedicated_cores(server_type):
    return server_type["cores"] if server_type.get("cpu_type") == "dedicated" else 0


def core_check(servers, new_type, count, limit):
    """Refuse a fleet whose dedicated cores, with those already in use, exceed `limit`."""
    used = sum(dedicated_cores(s["server_type"]) for s in servers)
    need = dedicated_cores(new_type) * count
    if used + need > limit:
        raise SystemExit(f"refusing: {count} x {new_type['name']} needs {need} dedicated cores, "
                         f"{used} in use, limit {limit} (pass --core-limit once Hetzner raises it)")


def up(a):
    if state_path(a.run).exists():
        raise SystemExit(f"run {a.run} already exists: {state_path(a.run)}")
    locs = a.locations.split(",")
    core_check(hc("server", "list", json_out=True) or [],
               hc("server-type", "describe", a.type, json_out=True), len(locs), a.core_limit)
    for s in hc("server", "list", json_out=True) or []:
        if s["labels"].get(LABEL):
            continue
        prot = s.get("protection", {})
        if not (prot.get("delete") and prot.get("rebuild")):
            raise SystemExit(f"refusing: server {s['name']} is not delete/rebuild protected")
    st = {"run": a.run, "type": a.type, "created": time.time(), "ttl_hours": a.ttl_hours, "hosts": []}
    save(a.run, st)
    # the watchdog first, so a failure half way through creation is still cleaned up
    log = open(state_path(a.run).parent / "watchdog.log", "a")
    # caffeinate keeps the Mac awake while the watchdog waits (macOS; plain python elsewhere)
    pre = ["caffeinate", "-i"] if sys.platform == "darwin" else []
    wd = subprocess.Popen([*pre, sys.executable, __file__, "watchdog", a.run, str(a.ttl_hours)],
                          stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    st["watchdog_pid"] = wd.pid
    save(a.run, st)
    for i, loc in enumerate(locs):
        name = f"{LABEL}-{a.run}-{i}"
        out = hc(*create_args(name, a.type, loc, a.run, a.ipv4_only), json_out=True)
        srv = out["server"]
        st["hosts"].append({"i": i, "name": name, "id": srv["id"], "location": loc,
                            "ip": srv["public_net"]["ipv4"]["ip"]})
        save(a.run, st)
        print(f"created {name} {loc} {st['hosts'][-1]['ip']}", flush=True)
        forget_host_key(st["hosts"][-1]["ip"])
    for h in st["hosts"]:
        for _ in range(60):
            if ssh(h["ip"], "true", check=False).returncode == 0:
                break
            time.sleep(5)
        else:
            raise SystemExit(f"{h['name']}: ssh not reachable")
    print(f"fleet up: {len(st['hosts'])} hosts; watchdog deletes it in {a.ttl_hours} h (pid {wd.pid})")


def add(a):
    """Add one host to an existing fleet (e.g. a shared-CPU type when the dedicated-core limit is hit)."""
    st = load(a.run)
    core_check(hc("server", "list", json_out=True) or [],
               hc("server-type", "describe", a.type, json_out=True), 1, a.core_limit)
    i = len(st["hosts"])
    name = f"{LABEL}-{a.run}-{i}"
    out = hc(*create_args(name, a.type, a.location, a.run, a.ipv4_only), json_out=True)
    srv = out["server"]
    st["hosts"].append({"i": i, "name": name, "id": srv["id"], "location": a.location, "type": a.type,
                        "ip": srv["public_net"]["ipv4"]["ip"], "role": a.role})
    save(a.run, st)
    forget_host_key(st["hosts"][-1]["ip"])
    for _ in range(60):
        if ssh(st["hosts"][-1]["ip"], "true", check=False).returncode == 0:
            break
        time.sleep(5)
    print(f"added {name} {a.type} {a.location} {st['hosts'][-1]['ip']}")


def adopt_check(st, ip, account_ips):
    """Refuse an address already in the run or held by this Hetzner account outside the fleet."""
    if ip in all_ips(st):
        raise SystemExit(f"refusing: {ip} is already in run {st['run']}")
    if ip in account_ips:
        raise SystemExit(f"refusing: {ip} is a Hetzner server of this account outside the fleet")


def adopted_hosts(st):
    return [h for h in st["hosts"] if h.get("adopted")]


def adopt(a):
    if not a.throwaway:
        raise SystemExit("adopt resets the host's firewall and installs the gate: pass --throwaway "
                         "to confirm it is a fresh, disposable VM")
    if state_path(a.run).exists():
        st = load(a.run)
    else:
        st = {"run": a.run, "type": "adopted", "created": time.time(), "ttl_hours": a.ttl_hours, "hosts": []}
    account_ips = [s["public_net"]["ipv4"]["ip"] for s in (hc("server", "list", json_out=True) or [])
                   if not s["labels"].get(LABEL)]
    adopt_check(st, a.ip, account_ips)
    forget_host_key(a.ip)
    if a.bootstrap_user:
        p = subprocess.run(["ssh", *SSH_OPTS, f"{a.bootstrap_user}@{a.ip}",
                            "sudo install -d -m 700 /root/.ssh && "
                            "sudo cp ~/.ssh/authorized_keys /root/.ssh/authorized_keys && "
                            "sudo chmod 600 /root/.ssh/authorized_keys"], capture_output=True, text=True)
        if p.returncode != 0:
            raise SystemExit(f"bootstrap as {a.bootstrap_user}@{a.ip}: {p.stderr.strip()[-400:]}")
    r = ssh(a.ip, ". /etc/os-release && echo $ID $VERSION_ID && command -v ufw >/dev/null && echo ufw && nproc && "
                  "awk '/MemTotal/{print int($2/1048576)}' /proc/meminfo", check=False)
    out = r.stdout.split()
    if r.returncode != 0 or out[:2] != ["ubuntu", "24.04"] or "ufw" not in out:
        raise SystemExit(f"{a.ip}: need root ssh, Ubuntu 24.04 and ufw; got {r.stdout.strip()!r} {r.stderr.strip()[-200:]!r}")
    cpus, mem_gb = int(out[3]), int(out[4])
    i = len(st["hosts"])
    st["hosts"].append({"i": i, "name": f"adopted-{a.run}-{i}", "id": None, "location": a.label,
                        "ip": a.ip, "adopted": True, "cpus": cpus, "mem_gb": mem_gb})
    save(a.run, st)
    print(f"adopted {a.ip} as host {i} ({a.label}, {cpus} CPUs, {mem_gb} GB); "
          "delete it in its provider console when done")


def watchdog(a):
    deadline = time.time() + float(a.ttl) * 3600
    while time.time() < deadline:
        time.sleep(30)
    print(time.strftime("%F %T"), "ttl reached: cleaning external hosts, deleting fleet", a.run, flush=True)
    try:
        st = load(a.run)
        ext_teardown_state(st)
        save(a.run, st)
    finally:
        delete_fleet(a.run)
        for h in adopted_hosts(load(a.run)):
            print(f"ttl reached: adopted host {h['ip']} ({h['location']}) still running; delete it in its console",
                  flush=True)


def delete_fleet(run):
    for s in fleet_servers(run):
        # only servers this script created: fleet label and name, never a protected server
        assert s["labels"].get(LABEL) == run and s["name"].startswith(f"{LABEL}-{run}-")
        assert not s.get("protection", {}).get("delete"), s["name"]
        hc("server", "delete", str(s["id"]))
        print("deleted", s["name"], flush=True)


def down(a):
    st = load(a.run)
    pid = st.get("watchdog_pid")
    ext_teardown_state(st)
    save(a.run, st)
    delete_fleet(a.run)
    if pid:
        subprocess.run(["kill", str(pid)], capture_output=True)
    left = fleet_servers(a.run)
    st["deleted"] = time.time()
    save(a.run, st)
    print("fleet down" if not left else f"STILL PRESENT: {[s['name'] for s in left]}")
    for h in adopted_hosts(st):
        print(f"NOT DELETED (adopted): {h['ip']} ({h['location']}): delete it in its provider console")


def parallel(hosts, fn):
    errs = {}

    def wrap(h):
        try:
            fn(h)
        except BaseException as e:  # noqa: BLE001 - report every host
            errs[h["name"]] = str(e)

    ts = [threading.Thread(target=wrap, args=(h,)) for h in hosts]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    if errs:
        raise SystemExit("failed: " + json.dumps(errs, indent=1))


def swap_cmd(gb):
    """Shell that adds a GB-gigabyte swapfile once (idempotent; empty for 0)."""
    if not gb:
        return ""
    if gb < 0:
        raise SystemExit("--swap-gb must be >= 0")
    return (f"if ! swapon --show=NAME --noheadings | grep -qx /swapfile; then "
            f"fallocate -l {int(gb)}G /swapfile && chmod 600 /swapfile && mkswap -q /swapfile && swapon /swapfile; fi; ")


def provision(a):
    st = load(a.run)
    rundir = state_path(a.run).parent
    # --source: deploy another checkout's HEAD (e.g. towers/certifier), with this checkout's
    # scripts/gate laid over it, since only this branch carries the gate harness
    src = pathlib.Path(a.source).resolve() if a.source else REPO
    head = subprocess.run(["git", "-C", str(src), "rev-parse", "HEAD"], capture_output=True,
                          text=True, check=True).stdout.strip()
    for repo in {src, REPO}:
        dirty = subprocess.run(["git", "-C", str(repo), "status", "--porcelain", "--untracked-files=no"],
                               capture_output=True, text=True).stdout.strip()
        if dirty:
            raise SystemExit(f"commit first in {repo}: the hosts get HEAD, and the working tree differs")
    bundle = pathlib.Path(tempfile.mkdtemp()) / "repo.bundle"
    subprocess.run(["git", "-C", str(src), "bundle", "create", str(bundle), "HEAD"], check=True,
                   capture_output=True)
    gate = None
    if src != REPO:
        gate = pathlib.Path(tempfile.mkdtemp()) / "gate.tgz"
        subprocess.run(["tar", "czf", str(gate), "-C", str(REPO / "scripts"), "--exclude", "__pycache__", "gate"],
                       check=True)
        st["gate_commit"] = subprocess.run(["git", "-C", str(REPO), "rev-parse", "HEAD"], capture_output=True,
                                           text=True, check=True).stdout.strip()
    st["commit"], st["source"] = head, str(src)
    save(a.run, st)

    def one(h):
        log = rundir / f"provision-{h['i']}.log"
        scp(bundle, h["ip"], "/root/repo.bundle")
        cmd = (swap_cmd(a.swap_gb) + SSHD_CMD + "set -e; rm -rf /root/repo-src;git clone -q /root/repo.bundle /root/repo-src; "
               f"git -C /root/repo-src checkout -q {head}; "
               f"bash /root/repo-src/scripts/desktop/install.sh --ref {head} --from-local /root/repo-src "
               "--no-sweep --no-evidence --no-churn --yes && "
               f". /root/.cargo/env 2>/dev/null; cd {REMOTE_REPO} && cargo build -q --all-features --bin latagg-checkpoint")
        with log.open("w") as fh:
            p = subprocess.run(["ssh", *SSH_OPTS, f"root@{h['ip']}", cmd], stdout=fh,
                               stderr=subprocess.STDOUT)
        if p.returncode != 0:
            raise RuntimeError(f"install.sh exit {p.returncode} (see {log})")
        if gate is not None:
            scp(gate, h["ip"], "/root/gate.tgz")
            ssh(h["ip"], f"tar xzf /root/gate.tgz -C {REMOTE_REPO}/scripts")
        print(f"provisioned {h['name']}", flush=True)

    t0 = time.time()
    parallel(mpc_hosts(st), one)  # a validators host is provisioned by devnet_fleet.py
    st["provision_seconds"] = round(time.time() - t0)
    save(a.run, st)
    print(f"provisioned all hosts in {st['provision_seconds']} s at {head[:7]}")


EXT_DIR = "/root/gate-member"            # on an external host: everything this script adds
EXT_CONTAINER = "gate-member"


def where(st, token):
    """A --place token: a fleet host index (0, 1, ...) or an external host (x0, x1, ...)."""
    if str(token).startswith("x"):
        e = st["externals"][int(str(token)[1:])]
        return {"ip": e["ip"], "external": True, "ext": e}
    return {"ip": st["hosts"][int(token)]["ip"], "external": False}


def all_ips(st):
    return [h["ip"] for h in st["hosts"]] + [e["ip"] for e in st.get("externals", [])]


def check_member_ports(ip, count):
    """Every member's port range must be exactly the firewall's (PORTS): members derive their
    party ports from it, and ufw opens only PORTS. A mismatch fails here, not in a run."""
    for i in range(count):
        cfg = json.loads(ssh(ip, f"cat {RUN_DIR}/member-{i}.json").stdout)
        got = (cfg.get("port_min"), cfg.get("port_max"))
        if got != PORTS:
            raise SystemExit(f"member {i}: ports {got[0]}-{got[1]} are not the firewall's "
                             f"{PORTS[0]}-{PORTS[1]} (fleet.py PORTS); refusing to configure")


def configure(a):
    st = load(a.run)
    hosts = st["hosts"]
    powers = [int(x) for x in a.powers.split(",")]
    place = a.place.split(",")
    if len(place) != len(powers):
        raise SystemExit("--place needs one host per validator")
    locs = [where(st, t) for t in place]
    if place[0] != "0":
        raise SystemExit("member 0 must run on host 0 (it compiles first and feeds precompiled members)")
    h0 = hosts[0]
    ips = all_ips(st)
    remote = [i for i, t in enumerate(place) if t != "0"]
    # one coordinator key per remote member (a forced command binds to a key, and two members
    # may share a host), one ssh alias per remote member
    keys = {}
    for i in remote:
        k = f"/root/.ssh/gate_coord_m{i}"
        ssh(h0["ip"], f"test -f {k} || ssh-keygen -q -t ed25519 -N '' -C gate-m{i} -f {k}")
        keys[i] = ssh(h0["ip"], f"cat {k}.pub").stdout.strip()
    aliases, remote_args, address_args = [], [], []
    for i, loc in enumerate(locs):
        address_args += ["--address-of", f"{i}={loc['ip']}"]
        if i in remote:
            alias = f"gate-m{i}"
            aliases.append(f"Host {alias}\n  HostName {loc['ip']}\n  User root\n  IdentityFile /root/.ssh/gate_coord_m{i}\n"
                           f"  IdentitiesOnly yes\n  StrictHostKeyChecking accept-new\n")
            remote_args += ["--remote", f"{i}={alias}:/root/members/member-{i}.json"]
    for k, e in enumerate(st.get("externals", [])):
        aliases.append(f"Host gate-push-x{k}\n  HostName {e['ip']}\n  User root\n  IdentityFile /root/.ssh/gate_push\n"
                       f"  IdentitiesOnly yes\n  StrictHostKeyChecking accept-new\n")
    # Only member 0 compiles. Every other member, on host 0 or on another fleet host, takes the
    # programs member 0 compiled (push_programs.py ships them; the member hashes them itself).
    # gate24 OOM-killed a 16 GB host compiling S = 4 itself, and members prepare serially.
    # step 5 (P2-R75): members on these hosts compile for themselves and attest their hashes;
    # only the others take precompiled programs
    self_compile = set(getattr(a, "self_compile_hosts", ()) or ())
    pre_hosts = sorted({place[i] for i in range(1, len(place))
                        if not locs[i]["external"] and place[i] not in self_compile})
    pre_dir = {t: (f"{RUN_DIR}/precompiled" if t == "0" else "/root/members/precompiled") for t in pre_hosts}
    if pre_hosts:
        ssh(h0["ip"], "test -f /root/.ssh/gate_push || ssh-keygen -q -t ed25519 -N '' -C gate-push -f /root/.ssh/gate_push")
        push_pub = ssh(h0["ip"], "cat /root/.ssh/gate_push.pub").stdout.strip()
    for t in pre_hosts:
        name = "127.0.0.1" if t == "0" else where(st, t)["ip"]
        aliases.append(f"Host gate-push-h{t}\n  HostName {name}\n  User root\n  IdentityFile /root/.ssh/gate_push\n"
                       f"  IdentitiesOnly yes\n  StrictHostKeyChecking accept-new\n")
    ssh(h0["ip"], f"cat > /root/.ssh/config <<'EOF'\n{''.join(aliases)}EOF\nchmod 600 /root/.ssh/config")
    setup = ["python3", f"{REMOTE_REPO}/scripts/committee_signing/members_dev.py", "setup", RUN_DIR,
             "--powers", a.powers, "--seats", str(a.seats), "--mpspdz", REMOTE_MP,
             "--address", ips[0], *address_args, "--ports", f"{PORTS[0]}-{PORTS[1]}",
             "--certificate-version", "2", "--parallel", str(a.parallel), *remote_args,
             *(["--roster"] if a.roster else []), *(getattr(a, "extra_setup", None) or [])]
    ssh(h0["ip"], f"rm -rf {RUN_DIR} && cd {REMOTE_REPO} && " + " ".join(shlex.quote(x) for x in setup))
    check_member_ports(h0["ip"], len(powers))
    vs = ssh(h0["ip"], f"cat {RUN_DIR}/validator-set.json").stdout
    # remote members: config with that host's paths, the validator set, forced-command key
    for i in remote:
        loc = locs[i]
        cfg = json.loads(ssh(h0["ip"], f"cat {RUN_DIR}/member-{i}.json").stdout)
        cfg["mpspdz"] = REMOTE_MP  # same path inside the external container
        cfg["state"] = f"/root/members/state-{i}"
        if loc["external"]:
            cfg["precompiled"] = "/root/members/precompiled"
            data = f"{EXT_DIR}/data"
            member_cmd = (f"docker exec -i -e SSH_ORIGINAL_COMMAND {EXT_CONTAINER} python3 "
                          f"{REMOTE_REPO}/scripts/committee_signing/member.py --config /root/members/member-{i}.json --ssh")
            loc["ext"].setdefault("keys", []).append(keys[i])
        else:
            data = "/root/members"
            if place[i] in pre_dir:
                cfg["precompiled"] = pre_dir[place[i]]
            member_cmd = f"python3 {REMOTE_REPO}/scripts/committee_signing/member.py --config /root/members/member-{i}.json --ssh"
        # a fresh setup means fresh member state: a previous run's enrolled epoch makes enroll refuse
        ssh(loc["ip"], f"rm -rf {data}/state-{i} && mkdir -p {data} && cat > {data}/member-{i}.json <<'EOF'\n{json.dumps(cfg, indent=1)}\nEOF\n"
                       f"cat > {data}/validator-set.json <<'EOF'\n{vs}\nEOF")
        if cfg.get("roster"):
            # the pinned roster, and only this member's own roster key (P2-R45/R55)
            roster = ssh(h0["ip"], f"cat {RUN_DIR}/roster.json").stdout
            rkey = ssh(h0["ip"], f"cat {RUN_DIR}/{cfg['roster_key']}").stdout.strip()
            ssh(loc["ip"], f"cat > {data}/roster.json <<'EOF'\n{roster}\nEOF\n"
                           f"umask 077; printf %s {rkey} > {data}/{cfg['roster_key']}")
        forced = f'command="{member_cmd}",no-port-forwarding,no-agent-forwarding,no-pty {keys[i]}'
        ssh(loc["ip"], f"grep -qF {shlex.quote(keys[i])} /root/.ssh/authorized_keys || "
                       f"echo {shlex.quote(forced)} >> /root/.ssh/authorized_keys")
    # members on host 0 besides member 0 read the programs from host 0's precompiled directory
    for i in range(1, len(place)):
        if place[i] == "0" and "0" in pre_dir:
            f = f"{RUN_DIR}/member-{i}.json"
            ssh(h0["ip"], f"python3 -c 'import json,sys; c=json.load(open(sys.argv[1])); c[\"precompiled\"]=sys.argv[2]; "
                          f"json.dump(c, open(sys.argv[1], \"w\"), indent=1)' {f} {pre_dir['0']}")
    for t in pre_hosts:
        ip, d = (h0["ip"] if t == "0" else where(st, t)["ip"]), pre_dir[t]
        line = f'command="tar xzf - -C {d} --no-same-owner",no-port-forwarding,no-agent-forwarding,no-pty {push_pub}'
        ssh(ip, f"rm -rf {d} && mkdir -p {d} && sed -i '/gate-push$/d' /root/.ssh/authorized_keys && "
                f"echo {shlex.quote(line)} >> /root/.ssh/authorized_keys")
    st["push"] = [f"gate-push-h{t}" for t in pre_hosts]
    # firewall. Fleet hosts: reset to party ports from fleet addresses only. External hosts: never
    # reset; add one allow rule per fleet address (removed by ext-teardown)
    for h in hosts:
        rules = " && ".join(f"ufw allow from {ip} to any port {PORTS[0]}:{PORTS[1]} proto tcp" for ip in ips)
        ssh(h["ip"], f"ufw --force reset >/dev/null && ufw default deny incoming >/dev/null && "
                     f"ufw allow 22/tcp >/dev/null && {rules} >/dev/null && ufw --force enable >/dev/null")
    for e in st.get("externals", []):
        for ip in ips:
            if ip != e["ip"]:
                ssh(e["ip"], f"ufw allow from {ip} to any port {PORTS[0]}:{PORTS[1]} proto tcp comment gate-fleet >/dev/null")
                if ip not in e.setdefault("ufw_from", []):
                    e["ufw_from"].append(ip)
    save(a.run, st)
    # the forced command must answer for each remote member
    for i in remote:
        r = ssh(h0["ip"], f"echo '{{}}' | ssh -o BatchMode=yes gate-m{i} member.py nonsense", check=False)
        if "unknown command" not in (r.stdout + r.stderr):
            raise SystemExit(f"member {i}: forced command not answering: {(r.stdout + r.stderr)[-300:]}")
    st["config"] = {"powers": powers, "seats": a.seats, "place": place, "parallel": a.parallel}
    save(a.run, st)
    print(f"configured: members {list(enumerate(place))} (member: host); coordinator on host 0")


def ext_add(a):
    """Register an existing server (never created or deleted by this script) as a member host."""
    st = load(a.run)
    for s_ in hc("server", "list", json_out=True) or []:
        if s_["public_net"]["ipv4"]["ip"] == a.host:
            if s_["labels"].get(LABEL):
                raise SystemExit("that server belongs to a fleet; use --place with its index")
            if not s_.get("protection", {}).get("delete"):
                raise SystemExit(f"{s_['name']} is not delete-protected: refusing to use it")
    st.setdefault("externals", []).append({"ip": a.host, "cpus": a.cpus, "memory": a.memory})
    save(a.run, st)
    print(f"external x{len(st['externals']) - 1}: {a.host} (cap {a.cpus} CPU, {a.memory})")


def ext_install(a):
    """Install the member container on every external host: runtime copied from host 0 (no
    compiler, no build on the external host), capped CPU and memory, lowest CPU weight."""
    st = load(a.run)
    h0 = st["hosts"][0]
    pkgs = ssh(h0["ip"], f"for b in {REMOTE_MP}/*.x {REMOTE_REPO}/target/debug/latagg-checkpoint; do ldd $b; done "
                         "| awk '/=> \\//{print $3}' | sort -u | while read l; do "
                         "dpkg -S \"$l\" 2>/dev/null || dpkg -S \"/usr$l\" 2>/dev/null || dpkg -S \"$(readlink -f $l)\" 2>/dev/null; "
                         "done | cut -d: -f1 | sort -u").stdout.split()
    pkgs = sorted(set(pkgs) | {"python3", "openssl", "ca-certificates", "time"})  # member runs parties under /usr/bin/time
    ssh(h0["ip"], f"cd {REMOTE_WORK}/.. && tar czf /root/la-runtime.tgz --exclude='*.o' --exclude='.git' "
                  "--exclude='lattice-aggregation-desktop/lattice-aggregation/target/debug/build' "
                  "--exclude='lattice-aggregation-desktop/lattice-aggregation/target/debug/deps' "
                  "--exclude='lattice-aggregation-desktop/lattice-aggregation/target/debug/incremental' "
                  "--exclude='lattice-aggregation-desktop/mp-spdz/deps' --exclude='lattice-aggregation-desktop/results' "
                  f"lattice-aggregation-desktop/lattice-aggregation lattice-aggregation-desktop/mp-spdz")
    size = ssh(h0["ip"], "du -m /root/la-runtime.tgz | cut -f1").stdout.strip()
    print(f"runtime tarball {size} MB; packages: {' '.join(pkgs)}", flush=True)
    ssh(h0["ip"], "test -f /root/.ssh/gate_push || ssh-keygen -q -t ed25519 -N '' -C gate-push -f /root/.ssh/gate_push")
    push_pub = ssh(h0["ip"], "cat /root/.ssh/gate_push.pub").stdout.strip()
    for k, e in enumerate(st.get("externals", [])):
        ip = e["ip"]
        free_gb = int(ssh(ip, "df -BG --output=avail / | tail -1 | tr -dc 0-9").stdout or 0)
        if free_gb < 6:
            raise SystemExit(f"x{k}: only {free_gb} GB free on /: refusing")
        ssh(ip, f"mkdir -p {EXT_DIR}/build {EXT_DIR}/data/precompiled")
        # one-shot upload key: may only write the tarball; removed right after
        ssh(h0["ip"], "test -f /root/.ssh/gate_upload || ssh-keygen -q -t ed25519 -N '' -C gate-upload -f /root/.ssh/gate_upload")
        up_pub = ssh(h0["ip"], "cat /root/.ssh/gate_upload.pub").stdout.strip()
        line = f'command="cat > {EXT_DIR}/build/la-runtime.tgz",no-port-forwarding,no-agent-forwarding,no-pty {up_pub}'
        ssh(ip, f"echo {shlex.quote(line)} >> /root/.ssh/authorized_keys")
        try:
            ssh(h0["ip"], f"ssh -i /root/.ssh/gate_upload -o IdentitiesOnly=yes -o StrictHostKeyChecking=accept-new "
                          f"root@{ip} < /root/la-runtime.tgz")
        finally:
            remove_key_line(ip, up_pub)
        dockerfile = ("FROM ubuntu:24.04\nENV DEBIAN_FRONTEND=noninteractive\n"
                      f"RUN apt-get update && apt-get install -y --no-install-recommends {' '.join(pkgs)} "
                      "&& rm -rf /var/lib/apt/lists/*\nADD la-runtime.tgz /root/\nWORKDIR /root\n"
                      f"LABEL gate-fleet={a.run}\n")
        ssh(ip, f"cat > {EXT_DIR}/build/Dockerfile <<'EOF'\n{dockerfile}EOF")
        ssh(ip, f"nice -n 19 docker build -q -t {EXT_CONTAINER}:{a.run} {EXT_DIR}/build >/dev/null")
        ssh(ip, f"docker rm -f {EXT_CONTAINER} >/dev/null 2>&1; docker run -d --name {EXT_CONTAINER} --network host "
                f"--cpus {e['cpus']} --memory {e['memory']} --memory-swap {e['memory']} --cpu-shares 128 "
                f"--pids-limit 8192 --restart no -v {EXT_DIR}/data:/root/members {EXT_CONTAINER}:{a.run} sleep infinity >/dev/null")
        ssh(ip, f"docker exec {EXT_CONTAINER} test -x {REMOTE_MP}/malicious-atlas-party.x && "
                f"docker exec {EXT_CONTAINER} python3 -c 'import sys; print(sys.version)' >/dev/null")
        line = (f'command="tar xzf - -C {EXT_DIR}/data/precompiled --no-same-owner",no-port-forwarding,'
                f'no-agent-forwarding,no-pty {push_pub}')
        ssh(ip, f"grep -qF {shlex.quote(push_pub)} /root/.ssh/authorized_keys || echo {shlex.quote(line)} >> /root/.ssh/authorized_keys")
        e.setdefault("keys", []).append(push_pub)
        e["installed"] = True
        save(a.run, st)
        print(f"x{k} {ip}: member container running (cap {e['cpus']} CPU, {e['memory']})", flush=True)
        ext_health_one(ip)


def remove_key_line(ip, pub):
    body = pub.split()[1]
    ssh(ip, f"cp /root/.ssh/authorized_keys /root/.ssh/authorized_keys.gate-bak && "
            f"grep -vF {shlex.quote(body)} /root/.ssh/authorized_keys.gate-bak > /root/.ssh/authorized_keys; "
            f"chmod 600 /root/.ssh/authorized_keys", check=False)


def ext_health_one(ip):
    r = ssh(ip, "uptime | sed 's/.*load/load/'; free -m | sed -n 2p; "
                f"docker ps --format '{{{{.Names}}}} {{{{.Status}}}}' | grep -v '^{EXT_CONTAINER} '; "
                f"docker stats --no-stream --format '{{{{.Name}}}} {{{{.CPUPerc}}}} {{{{.MemUsage}}}}' {EXT_CONTAINER} 2>/dev/null",
            check=False)
    print(r.stdout.strip())


def ext_health(a):
    for e in load(a.run).get("externals", []):
        print(f"== {e['ip']}")
        ext_health_one(e["ip"])


def ext_teardown_state(st):
    """Remove everything this script added to external hosts. Never touches other containers,
    images, firewall rules or keys."""
    for e in st.get("externals", []):
        ip = e["ip"]
        # images: only those carrying this run's label (a rebuild leaves the old one untagged)
        ssh(ip, f"docker rm -f {EXT_CONTAINER} >/dev/null 2>&1; docker rmi -f {EXT_CONTAINER}:{st['run']} >/dev/null 2>&1; "
                f"docker images -q --filter label=gate-fleet={st['run']} | xargs -r docker rmi -f >/dev/null 2>&1; "
                f"rm -rf {EXT_DIR}", check=False)
        for pub in e.get("keys", []):
            remove_key_line(ip, pub)
        for src in e.get("ufw_from", []):
            ssh(ip, f"ufw delete allow from {src} to any port {PORTS[0]}:{PORTS[1]} proto tcp >/dev/null", check=False)
        e.update({"installed": False, "keys": [], "ufw_from": []})
        print(f"external {ip}: gate container, keys and firewall rules removed", flush=True)
        ext_health_one(ip)


def ext_teardown(a):
    st = load(a.run)
    ext_teardown_state(st)
    save(a.run, st)


def run(a):
    st = load(a.run)
    h0 = st["hosts"][0]
    c = st["config"]
    cmd = (f"cd {REMOTE_REPO} && (nohup setsid python3 scripts/gate/rehearsal.py --out {RUN_DIR} "
           f"--mpspdz {REMOTE_MP} --powers {','.join(map(str, c['powers']))} --seats {c['seats']} "
           f"--certs {a.certs} --port {PORTS[0]} --parallel {c['parallel']} --prepared "
           + (f"--epoch-seconds {a.epoch_seconds} " if a.epoch_seconds else "")
           + f"> {RUN_DIR}.nohup.log 2>&1 < /dev/null &)")
    ssh(h0["ip"], cmd)
    for k, _ in enumerate(st.get("externals", [])):
        # member 0 compiles first; ship each finished program to the external members
        ssh(h0["ip"], f"cd {REMOTE_REPO} && (nohup setsid python3 scripts/gate/push_programs.py "
                      f"--src {RUN_DIR}/member-0-state --dest gate-push-x{k} > {RUN_DIR}.push-x{k}.log 2>&1 < /dev/null &)")
    for alias in st.get("push", []):
        ssh(h0["ip"], f"cd {REMOTE_REPO} && (nohup setsid python3 scripts/gate/push_programs.py "
                      f"--src {RUN_DIR}/member-0-state --dest {alias} > {RUN_DIR}.push-{alias}.log 2>&1 < /dev/null &)")
    st["started"] = time.time()
    save(a.run, st)
    print("rehearsal started on host 0" + (" (with program push)" if st.get("externals") else ""))


def status(a):
    st = load(a.run)
    h0 = st["hosts"][0]
    r = ssh(h0["ip"], f"pgrep -f rehearsal.py >/dev/null && echo RUNNING || echo STOPPED; "
                      f"grep -c 'signed in' {RUN_DIR}/service.log 2>/dev/null; tail -3 {RUN_DIR}/service.log 2>/dev/null; "
                      f"cat {RUN_DIR}/summary.json 2>/dev/null | head -c 600", check=False)
    print(r.stdout.strip())
    left = (st["created"] + st["ttl_hours"] * 3600 - time.time()) / 60
    print(f"watchdog: {left:.0f} min left")
    for h in adopted_hosts(st):
        print(f"adopted host {h['ip']} ({h['location']}) is billed until deleted in its provider console")


def collect(a):
    st = load(a.run)
    dst = state_path(a.run).parent / "out"
    dst.mkdir(exist_ok=True)
    h0 = st["hosts"][0]
    ssh(h0["ip"], f"tar czf /root/gate-out.tgz --exclude='*-state/*/mp-spdz/Player-Data' -C / "
                  f"{RUN_DIR.lstrip('/')} {RUN_DIR.lstrip('/')}.nohup.log", check=False)
    subprocess.run(["scp", "-q", *SSH_OPTS, f"root@{h0['ip']}:/root/gate-out.tgz", str(dst / "host0.tgz")])
    for h in st["hosts"][1:]:
        ssh(h["ip"], "tar czf /root/member-out.tgz --exclude='*/mp-spdz/Player-Data' -C /root members", check=False)
        subprocess.run(["scp", "-q", *SSH_OPTS, f"root@{h['ip']}:/root/member-out.tgz", str(dst / f"host{h['i']}.tgz")])
    print("collected to", dst)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("up")
    p.add_argument("run")
    p.add_argument("--locations", default="fsn1,nbg1,hel1")
    p.add_argument("--type", default="ccx23")
    p.add_argument("--ttl-hours", type=float, default=3)
    p.add_argument("--core-limit", type=int, default=8, help="the account's dedicated core limit")
    p.add_argument("--ipv4-only", action="store_true", help="no IPv6 address (Primary IPs limit)")
    p = sub.add_parser("watchdog")
    p.add_argument("run")
    p.add_argument("ttl")
    p = sub.add_parser("ext-add")
    p.add_argument("run")
    p.add_argument("--host", required=True)
    p.add_argument("--cpus", default="1")
    p.add_argument("--memory", default="1g")
    for name in ("ext-install", "ext-health", "ext-teardown"):
        sub.add_parser(name).add_argument("run")
    p = sub.add_parser("add")
    p.add_argument("run")
    p.add_argument("--location", required=True)
    p.add_argument("--type", required=True)
    p.add_argument("--core-limit", type=int, default=8, help="the account's dedicated core limit")
    p.add_argument("--ipv4-only", action="store_true", help="no IPv6 address (Primary IPs limit)")
    p.add_argument("--role", choices=["members", "validators"], default="members",
                   help="validators: a Dytallix devnet host (devnet_fleet.py), no MP-SPDZ")
    p = sub.add_parser("adopt")
    p.add_argument("run")
    p.add_argument("--ip", required=True)
    p.add_argument("--label", required=True, help="where it runs, e.g. aws-us-east-1")
    p.add_argument("--throwaway", action="store_true", help="confirm: a fresh VM whose firewall may be reset")
    p.add_argument("--bootstrap-user", help="ssh as this user first and give root its key (e.g. ubuntu)")
    p.add_argument("--ttl-hours", type=float, default=12, help="for status only; nothing deletes an adopted host")
    p = sub.add_parser("provision")
    p.add_argument("run")
    p.add_argument("--swap-gb", type=float, default=0, help="add a swapfile of this size on every host")
    p.add_argument("--source", default=None, help="deploy this checkout's HEAD instead (gate scripts laid over it)")
    for name in ("status", "collect", "down"):
        sub.add_parser(name).add_argument("run")
    p = sub.add_parser("configure")
    p.add_argument("run")
    p.add_argument("--powers", default="5,4,3,3")
    p.add_argument("--seats", type=int, default=15)
    p.add_argument("--place", default="0,1,2,0", help="host per member: fleet index, or xK for external K")
    p.add_argument("--parallel", type=int, default=1)
    p.add_argument("--roster", action="store_true", help="members pin a roster and sign enroll statements")
    p = sub.add_parser("run")
    p.add_argument("run")
    p.add_argument("--certs", type=int, default=3)
    p.add_argument("--epoch-seconds", type=float, default=3600)
    a = ap.parse_args()
    {"up": up, "add": add, "adopt": adopt, "ext-add": ext_add, "ext-install": ext_install, "ext-health": ext_health,
     "ext-teardown": ext_teardown, "watchdog": watchdog, "provision": provision, "configure": configure, "run": run,
     "status": status, "collect": collect, "down": down}[a.cmd](a)


if __name__ == "__main__":
    main()
