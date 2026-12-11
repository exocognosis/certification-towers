#!/usr/bin/env python3
"""Scaling sweep for the committee-signing prototype, all parties on one host.

Runs scripts/committee_signing/run_committee_signing.py at growing committee
sizes n = 2t + 1 (honest majority) with the semi-honest ATLAS protocol
(atlas-party.x) and the malicious-with-abort ATLAS protocol
(malicious-atlas-party.x), and records what each run costs.

Each cost run is one audit-mode attempt: seed 11...11, rnd 03...03 and the
message "checkpoint 1", for which FIPS 204 accepts the first attempt. Its
signature must be byte-identical to the Python FIPS 204 reference and to the
Rust reference signer, and verify with the RustCrypto verifier.
--include-random adds one random-mode signature per n.

--theta binary is the binary-SHAKE256 pass (docs/cryptography/binary-keccak.md;
prototype, internal, unreviewed): phase a hashes on binary shares. It needs the
patched MP-SPDZ that install.sh --binary builds, and by default runs
atlas-party.x (binary circuit over GF(2^8), n <= 128 only) and
malicious-atlas-party-gf128.x (binary circuit over GF(2^128)).

  sweep.py --mpspdz DIR [--parties 63,127,255,511] [--protocols ...] [--resume]
  sweep.py --mpspdz DIR --preflight          n = 3 audit runs; fail unless byte-identical
  sweep.py --check-limits [--parties ...]    print the host's limits for the planned runs
  sweep.py --mpspdz DIR --latency 10,50,100  print (and with --apply-netem, run) a
                                             loopback delay sweep (Linux, needs sudo)

Results go to --out (default ./desktop-results): results.jsonl (one row per
try, appended), runs/ (the orchestrator's reports, public data only), logs/,
summary.md, and a tarball desktop-results-<host>-<date>.tar.gz to send back.
Runs are sequential: at these sizes the n^2 party threads already use every
core, and concurrent runs would need separate MP-SPDZ directories.
Only the Python standard library is used.
"""
import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
import pathlib
import platform
import pwd
import re
import resource
import shutil
import signal
import socket
import subprocess
import sys
import tarfile
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
ORCHESTRATOR = REPO / "scripts" / "committee_signing" / "run_committee_signing.py"
ROUND_PROBE = REPO / "scripts" / "committee_signing" / "latency" / "measure_round_cost.py"
REFERENCE_CLI = REPO / "target" / "debug" / "committee_signing_reference"

SEMI_HONEST = "atlas-party.x"
MALICIOUS = "malicious-atlas-party.x"
GF128 = "malicious-atlas-party-gf128.x"  # binary circuit over GF(2^128); --theta binary only
# binary circuit over GF(2^128) under the overlay's own checks and the daBit check (Lemma 9)
BINCHK = "malicious-atlas-party-binchk.x"
SECURITY = {SEMI_HONEST: "semi-honest", MALICIOUS: "malicious-with-abort", GF128: "malicious-with-abort",
            BINCHK: "malicious-with-abort"}
BINARY = "binary"
BINARY_LABEL = "binary SHAKE256 prototype, internal, unreviewed"
# Semi-honest ATLAS draws its GF(2^8) randomness with get_randoms(G, 0): 2n distinct
# field points, so the patched extraction matrix (shamir-hyper-field.patch) needs n <= 128.
SEMI_HONEST_BINARY_MAX_N = 128
DEFAULT_PARTIES = [63, 127, 255, 511]
AUDIT_SEED = "11" * 32
AUDIT_RND = "03" * 32  # FIPS 204 accepts the first attempt for this seed, rnd and message
MESSAGE = "checkpoint 1"
EVEN_NOTE = "even n: untested, outside the n = 2t + 1 scope of the security notes"

# Peak memory per party (MB) measured on an 8-core Mac (artifacts/committee-signing-
# prototype/, /usr/bin/time). The n = 63 malicious reading is left out: that host was
# compressing memory. Until this host has its own measurements, a party at size n is
# assumed to need the largest of (measured + PRIOR_SLOPE_MB per extra party).
RSS_PRIOR_MB = {
    SEMI_HONEST: [(3, 51.0), (7, 44.0), (15, 51.0), (31, 63.0), (63, 79.0)],
    MALICIOUS: [(3, 204.0), (7, 166.0), (15, 167.0), (31, 166.0)],
    # --theta binary, same Mac (sim-results/binary-keccak/)
    f"{SEMI_HONEST}+{BINARY}": [(3, 55.9), (7, 62.1), (15, 69.2)],
    f"{MALICIOUS}+{BINARY}": [(3, 127.5)],
    f"{GF128}+{BINARY}": [(3, 130.8), (7, 158.0), (15, 206.5)],
    # binchk, measured on the Mac (binary-overlay-status.md, stage 5)
    f"{BINCHK}+{BINARY}": [(3, 121.0), (7, 117.0), (15, 143.0), (31, 168.0)],
}
PRIOR_SLOPE_MB = 0.9          # semi-honest growth from n = 3 to 31, rounded up
# The malicious binary circuits grow much faster per party: GF(2^128) from n = 7 to 15
# is about 6.1 MB per extra party (GF(2^40) is assumed the same until measured).
PRIOR_SLOPES_MB = {f"{MALICIOUS}+{BINARY}": 6.1, f"{GF128}+{BINARY}": 6.1, f"{BINCHK}+{BINARY}": 2.2}
RSS_SAFETY = 1.25             # multiplies every per-party estimate
KERNEL_STACK_KB = 16          # per thread, not in RSS
SOCKET_KB = 32                # kernel memory per socket end, a rough allowance
COMPILE_PEAK_GB = 10.0        # a phase-a compile (Linux; macOS RSS hides it by compression)
MAX_RESERVE_GB = 4.0          # left for the OS and everything else: 10% of RAM, 1 to 4 GB
# Threads per party, measured on Linux (Ubuntu 24.04, both protocols): 11, 15, 27
# and 59 at n = 3, 4, 7 and 15, that is 4 (n - 1) + 3. A larger extra measured
# on this host replaces THREAD_EXTRA.
THREADS_PER_PEER = 4
THREAD_EXTRA = 3
# Wall time of one attempt at n = 63 on the 8-core Mac, in seconds.
ATTEMPT_WALL_PRIOR = {SEMI_HONEST: (63, 8, 360.0), MALICIOUS: (63, 8, 400.0),
                      # --theta binary: phases a + b of one attempt on the same Mac
                      f"{SEMI_HONEST}+{BINARY}": (15, 8, 15.6), f"{MALICIOUS}+{BINARY}": (3, 8, 9.8),
                      f"{GF128}+{BINARY}": (15, 8, 42.3), f"{BINCHK}+{BINARY}": (15, 8, 60.0)}
COMPILE_S = 240.0
PORT_FLOOR = 10000
LATENCY_PORTS = (14336, 0xF800)  # 14336-16383: covers measure_round_cost.py's 15000-15999


# --- planning (pure) -------------------------------------------------------------------


def parse_int_list(text):
    out = []
    for part in str(text).split(","):
        part = part.strip()
        if part:
            out.append(int(part))
    return out


def profile(protocol, theta="parity"):
    """Key for the per-protocol priors and host measurements: binary runs are separate."""
    return protocol if theta != BINARY else f"{protocol}+{BINARY}"


def binary_skip_reason(n, protocol, theta):
    if theta == BINARY and protocol == SEMI_HONEST and n > SEMI_HONEST_BINARY_MAX_N:
        return (f"n = {n}: semi-honest ATLAS's binary circuit is over GF(2^8), whose patched "
                f"extraction matrix needs 2n <= 256 distinct points (n <= {SEMI_HONEST_BINARY_MAX_N})")
    return None


def plan_rows(parties, protocols, include_random=False, random_protocol=SEMI_HONEST,
              max_n=None, even=False, theta="parity", random_only=False):
    """The runs to make, in order: by n, then protocol; audit before random.
    random_only: one random-mode signature per protocol and no audit runs.
    A row with "skip" is recorded as skipped, not run.

    Raises ValueError for n < 3, or an even n without even=True."""
    rows = []
    for n in sorted(set(parties)):
        if n < 3:
            raise ValueError(f"n = {n}: the committee needs at least 3 parties")
        if n % 2 == 0 and not even:
            raise ValueError(f"n = {n} is even; the prototype is scoped to n = 2t + 1 "
                             f"(pass --even to run it anyway, labelled untested)")
        if max_n is not None and n > max_n:
            continue
        modes = [(protocol, "random" if random_only else "audit") for protocol in protocols]
        if include_random and not random_only:
            modes.append((random_protocol, "random"))
        for protocol, mode in modes:
            row = {"n": n, "protocol": protocol, "mode": mode, "theta": theta}
            reason = binary_skip_reason(n, protocol, theta)
            if reason:
                row["skip"] = reason
            rows.append(row)
    return rows


def row_key(n, protocol, mode, theta="parity"):
    name = protocol.replace("-party", "").removesuffix(".x")
    return f"n{n}-{name}-{mode}" + (f"-{BINARY}" if theta == BINARY else "")


def plan_key(plan):
    return row_key(plan["n"], plan["protocol"], plan["mode"], plan.get("theta", "parity"))


def completed_keys(rows):
    return {r["key"] for r in rows if r.get("success")}


def load_results(path):
    path = pathlib.Path(path)
    if not path.exists():
        return []
    rows = []
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            rows.append(json.loads(line))
        except json.JSONDecodeError:
            continue  # a line cut short by a crash
    return rows


def rss_per_party_mb(protocol, n, host_points=()):
    """Estimated peak RSS of one party (MB), before the safety factor.

    host_points: (n, MB) measured on this host for this protocol. With two or more
    distinct n, extrapolate from the two largest; with one, add PRIOR_SLOPE_MB per
    extra party; with none, use the priors measured on the Mac."""
    points = sorted({int(k): v for k, v in host_points}.items())
    if len(points) >= 2:
        (n1, r1), (n2, r2) = points[-2], points[-1]
        slope = max(0.0, (r2 - r1) / (n2 - n1))
        return max(r2, r2 + slope * (n - n2))
    if len(points) == 1:
        n1, r1 = points[0]
        return max(r1, r1 + PRIOR_SLOPES_MB.get(protocol, PRIOR_SLOPE_MB) * (n - n1))
    slope = PRIOR_SLOPES_MB.get(protocol, PRIOR_SLOPE_MB)
    return max(r + slope * max(0, n - k) for k, r in RSS_PRIOR_MB[protocol])


def threads_per_party(n, extra=THREAD_EXTRA):
    return THREADS_PER_PEER * (n - 1) + extra


def memory_estimate_gb(protocol, n, host_points=(), thread_extra=THREAD_EXTRA,
                       safety=RSS_SAFETY):
    """Peak memory of one run with n parties on this host (GB): every party's RSS
    times the safety factor, plus kernel stacks and socket buffers."""
    party = rss_per_party_mb(protocol, n, host_points) * safety
    threads = n * threads_per_party(n, thread_extra)
    kernel_mb = threads * KERNEL_STACK_KB / 1024 + n * (n - 1) * SOCKET_KB / 1024
    return (n * party + kernel_mb) / 1024


def default_reserve_gb(total_gb):
    return max(1.0, min(MAX_RESERVE_GB, 0.1 * total_gb))


def memory_verdict(protocol, n, available_gb, host_points=(), reserve_gb=MAX_RESERVE_GB,
                   thread_extra=THREAD_EXTRA, safety=RSS_SAFETY, compiles=True):
    """(fits, needed_gb, budget_gb). compiles: the run must compile its programs first."""
    need = memory_estimate_gb(protocol, n, host_points, thread_extra, safety)
    if compiles:
        need = max(need, COMPILE_PEAK_GB)
    budget = available_gb - reserve_gb
    return need <= budget, round(need, 1), round(budget, 1)


def limit_problems(n, limits, thread_extra=THREAD_EXTRA):
    """Host limits that n parties on this host would exceed.

    limits: as from read_limits(). Returns (blocking, warnings), each a list of
    (message, fix) pairs; fix is a command to run as root, or advice."""
    blocking, warnings = [], []
    threads = n * threads_per_party(n, thread_extra)
    need = int(threads * 1.1) + int(limits.get("user_threads_now") or 0) + 512
    sysname = limits.get("system")
    if sysname == "Linux":
        for name, value, fix in [
            ("kernel.threads-max", limits.get("threads_max"),
             f"sudo sysctl -w kernel.threads-max={max(need, 1 << 20)}"),
            ("kernel.pid_max", limits.get("pid_max"),
             f"sudo sysctl -w kernel.pid_max={min(max(need, 1 << 22), 1 << 22)}"),
            ("ulimit -u (RLIMIT_NPROC, hard)", limits.get("nproc_hard"),
             f"add '{limits.get('user', '<user>')} hard nproc {need}' and '... soft nproc {need}' "
             f"to /etc/security/limits.conf, then log in again"),
            (f"cgroup pids.max ({limits.get('cgroup_pids_max_path')})", limits.get("cgroup_pids_max"),
             f"raise TasksMax on the systemd unit of that cgroup, e.g. 'sudo systemctl set-property "
             f"user-{limits.get('uid', '<uid>')}.slice TasksMax=infinity' when it is the user slice"),
            ("systemd user slice TasksMax", limits.get("tasks_max"),
             f"sudo systemctl set-property user-{limits.get('uid', '<uid>')}.slice TasksMax=infinity"),
        ]:
            if value is not None and value < need:
                blocking.append((f"{name} = {value}, but {n} parties need about {need} threads", fix))
        nofile = limits.get("nofile_hard")
        if nofile is not None and nofile < 2 * n + 256:
            blocking.append((f"ulimit -n hard limit {nofile} is below {2 * n + 256} file descriptors per party",
                             f"add '{limits.get('user', '<user>')} hard nofile 1048576' to "
                             f"/etc/security/limits.conf, then log in again"))
        maps = limits.get("max_map_count")
        if maps is not None and maps < 4 * threads_per_party(n, thread_extra) + 4096:
            warnings.append((f"vm.max_map_count = {maps} is low for {threads_per_party(n, thread_extra)} "
                             f"threads per party", "sudo sysctl -w vm.max_map_count=1048576"))
        somax = limits.get("somaxconn")
        if somax is not None and somax < n:
            warnings.append((f"net.core.somaxconn = {somax} is below n = {n}; party 0 may see refused "
                             f"connections at start-up", f"sudo sysctl -w net.core.somaxconn={max(4096, 2 * n)}"))
        if limits.get("overcommit_memory") == 2:
            warnings.append(("vm.overcommit_memory = 2: thread stacks may fail to allocate",
                             "sudo sysctl -w vm.overcommit_memory=0"))
    elif sysname == "Darwin":
        per_proc = limits.get("num_taskthreads")
        if per_proc is not None and per_proc < threads_per_party(n, thread_extra):
            blocking.append((f"kern.num_taskthreads = {per_proc} is below "
                             f"{threads_per_party(n, thread_extra)} threads per party", "macOS has no setting to raise this"))
        total = limits.get("num_threads")
        if total is not None and total < need:
            blocking.append((f"kern.num_threads = {total}, but {n} parties need about {need} threads",
                             "macOS has no setting to raise this; use a Linux host for this n"))
        nofile = limits.get("nofile_hard")
        if nofile is not None and nofile < 2 * n + 256:
            blocking.append((f"ulimit -n hard limit {nofile} is below {2 * n + 256}",
                             f"sudo sysctl -w kern.maxfilesperproc={max(65536, 4 * n)}"))
        somax = limits.get("somaxconn")
        if somax is not None and somax < n:
            warnings.append((f"kern.ipc.somaxconn = {somax} is below n = {n}",
                             f"sudo sysctl -w kern.ipc.somaxconn={max(1024, 2 * n)}"))
    low = limits.get("ephemeral_low")
    if low is not None and low - PORT_FLOOR < 2 * (n + 16) + 16:
        blocking.append((f"only ports {PORT_FLOOR}-{low - 1} lie below the ephemeral range; "
                         f"{n} parties need {2 * (n + 16)}",
                         "sudo sysctl -w net.ipv4.ip_local_port_range='40000 60999'"))
    return blocking, warnings


def port_window(ephemeral_low):
    """[first, last) for party ports: below the ephemeral range, which outgoing
    connections use."""
    hi = min(ephemeral_low or 32768, 65536)
    return PORT_FLOOR, hi - 1


def first_port(seq, n, window):
    """A starting port for the seq-th run, rotated through the window so that
    consecutive runs do not reuse the same ports."""
    lo, hi = window
    span = hi - lo - (n + 16)
    if span <= 0:
        return lo
    return lo + (seq * 3 * (n + 16)) % span


def predicted_attempt_s(protocol, n, cores, host_walls=()):
    """Rough wall time of one attempt (s): CPU work grows about as n^2.

    host_walls: (n, seconds per attempt) measured on this host for this protocol."""
    if host_walls:
        n0, w0 = max(host_walls)
        return w0 * (n / n0) ** 2
    n0, cores0, w0 = ATTEMPT_WALL_PRIOR[protocol]
    return w0 * (n / n0) ** 2 * cores0 / max(1, min(cores, n))


def run_timeout_s(protocol, n, cores, attempts, host_walls=(), hours=None):
    if hours:
        return hours * 3600
    per = predicted_attempt_s(protocol, n, cores, host_walls)
    return max(3600.0, 6 * (COMPILE_S + attempts * per))


def summarize_report(report):
    """Per-attempt cost from an orchestrator report: rounds and MB per party in
    phases a + b, averaged over the attempts made."""
    ms = report.get("measurements") or []
    a = [m for m in ms if m["phase"] == "a"]
    b = [m for m in ms if m["phase"] == "b"]
    attempts = min(len(a), len(b))
    out = {"attempts": attempts}
    if attempts:
        def avg(key, rows):
            vals = [m[key] for m in rows[:attempts] if m.get(key) is not None]
            return sum(vals) / len(vals) if vals else None
        ra, rb = avg("rounds", a), avg("rounds", b)
        ma, mb = avg("per_party_mb", a), avg("per_party_mb", b)
        wa, wb = avg("wall_s", a), avg("wall_s", b)
        out["rounds_per_attempt"] = round(ra + rb) if ra is not None and rb is not None else None
        out["mb_per_party_per_attempt"] = round(ma + mb, 2) if ma is not None and mb is not None else None
        out["wall_per_attempt_s"] = round(wa + wb, 1) if wa is not None and wb is not None else None
    setup = [m for m in ms if m["phase"] in ("key", "handover", "keygen", "coin")]
    out["key_phase_mb_per_party"] = round(sum(m.get("per_party_mb") or 0 for m in setup), 3)
    rss = [m["max_rss_mb"] for m in ms if m.get("max_rss_mb") is not None]
    out["peak_rss_party_mb"] = max(rss) if rss else None
    return out


def protocol_label(r):
    label = SECURITY.get(r["protocol"], r["protocol"])
    if r.get("theta") == BINARY:
        label += ", binary" + {GF128: " GF(2^128), library checks",
                               BINCHK: " GF(2^128), overlay checks"}.get(r["protocol"], "")
    return label


def summary_markdown(rows, host):
    best = {}
    for r in rows:
        if r.get("preflight"):
            continue
        k = r["key"]
        if k not in best or (r.get("success") and not best[k].get("success")) or \
                (r.get("success") == best[k].get("success") and r.get("finished_at", "") > best[k].get("finished_at", "")):
            best[k] = r
    lines = [
        "# Committee-signing scaling sweep",
        "",
        "Single host, all parties on loopback TCP. Semi-honest ATLAS and malicious-with-abort "
        "ATLAS, honest majority (n = 2t + 1). Research prototype with no outside review; "
        "wall times on one host do not carry over to a network.",
        "",
    ]
    if any(r.get("theta") == BINARY for r in rows):
        lines += [f"Rows marked binary: phase a's SHAKE256 on binary shares ({BINARY_LABEL}; "
                  "docs/cryptography/binary-keccak.md). malicious-atlas-party-gf128 checks its binary "
                  "circuit over GF(2^128), the others over GF(2^8) (semi-honest) or GF(2^40).", ""]
    lines += [
        f"Host: {host.get('cpu_model')}, {host.get('cores')} cores, {host.get('mem_total_gb')} GB RAM, "
        f"{host.get('os')}, kernel {host.get('kernel')}{' (WSL2)' if host.get('wsl') else ''}.",
        "",
        "| n | protocol | mode | status | rounds/attempt | MB/party/attempt | wall/attempt (s) | "
        "peak RSS/party (MB) | peak RSS total (GB) | threads/party | verified | byte-identical |",
        "|---|---|---|---|---|---|---|---|---|---|---|---|",
    ]

    def fmt(v):
        return "–" if v is None else (f"{v:,}" if isinstance(v, int) and not isinstance(v, bool) else str(v))

    for r in sorted(best.values(), key=lambda r: (r["n"], r.get("theta", "parity"), r["protocol"], r["mode"])):
        status = "ok" if r.get("success") else r.get("status", "failed")
        if r.get("even_n"):
            status += " (even n, untested)"
        total = r.get("peak_rss_total_mb")
        lines.append("| " + " | ".join(fmt(v) for v in [
            r["n"], protocol_label(r), r["mode"], status,
            r.get("rounds_per_attempt"), r.get("mb_per_party_per_attempt"), r.get("wall_per_attempt_s"),
            r.get("peak_rss_party_mb"), round(total / 1024, 1) if total else None,
            r.get("threads_per_party"), r.get("signature_verified"), r.get("byte_identical")]) + " |")
    failures = [r for r in rows if not r.get("success") and r.get("status") == "failed"]
    if failures:
        lines += ["", f"{len(failures)} failed tries are recorded in results.jsonl with their error tails."]
    skipped = [r for r in best.values() if r.get("status") == "skipped"]
    for r in skipped:
        lines.append(f"- {r['key']} skipped: {r.get('reason')}")
    return "\n".join(lines) + "\n"


# --- latency (pure) --------------------------------------------------------------------


def netem_commands(delay_ms, dev="lo"):
    """tc commands that delay loopback TCP to and from ports 14336-16383 by
    delay_ms one way, and leave all other loopback traffic alone."""
    port, mask = LATENCY_PORTS
    cmds = [["tc", "qdisc", "replace", "dev", dev, "root", "handle", "1:", "prio", "bands", "4",
             "priomap"] + ["0"] * 16,
            ["tc", "qdisc", "replace", "dev", dev, "parent", "1:4", "handle", "40:", "netem",
             "delay", f"{delay_ms}ms"]]
    for proto, match, prio in (("ip", "ip", "1"), ("ipv6", "ip6", "2")):  # one protocol per prio
        for field in ("dport", "sport"):
            cmds.append(["tc", "filter", "add", "dev", dev, "parent", "1:0", "protocol", proto, "prio", prio,
                         "u32", "match", match, field, str(port), hex(mask), "flowid", "1:4"])
    return cmds


def netem_off_command(dev="lo"):
    return ["tc", "qdisc", "del", "dev", dev, "root"]


# --- host ------------------------------------------------------------------------------


def _read(path):
    try:
        return pathlib.Path(path).read_text().strip()
    except OSError:
        return None


def _int(text):
    try:
        return int(str(text).split()[0])
    except (TypeError, ValueError, IndexError):
        return None


def _sysctl(name):
    try:
        return subprocess.run(["sysctl", "-n", name], capture_output=True, text=True, timeout=10).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return None


def memory_gb():
    """(total, available) in GB."""
    if platform.system() == "Linux":
        info = {}
        for line in (_read("/proc/meminfo") or "").splitlines():
            k, _, v = line.partition(":")
            info[k] = _int(v)
        total = (info.get("MemTotal") or 0) / 2 ** 20
        avail = (info.get("MemAvailable") or 0) / 2 ** 20
        return round(total, 1), round(avail, 1)
    total = (_int(_sysctl("hw.memsize")) or 0) / 2 ** 30
    avail = total * 0.6
    try:
        vm = subprocess.run(["vm_stat"], capture_output=True, text=True, timeout=10).stdout
        page = _int(re.search(r"page size of (\d+)", vm).group(1))
        pages = sum(_int(m) or 0 for m in re.findall(
            r"Pages (?:free|inactive|speculative|purgeable):\s+(\d+)", vm))
        avail = pages * page / 2 ** 30
    except (OSError, AttributeError, subprocess.SubprocessError):
        pass
    return round(total, 1), round(avail, 1)


def host_info(mpspdz=None):
    system = platform.system()
    total, avail = memory_gb()
    info = {"hostname": socket.gethostname().split(".")[0], "system": system,
            "machine": platform.machine(), "kernel": platform.release(),
            "cores": os.cpu_count(), "mem_total_gb": total, "mem_available_gb_at_start": avail,
            "python": platform.python_version(), "wsl": False}
    if system == "Linux":
        osr = dict(line.split("=", 1) for line in (_read("/etc/os-release") or "").splitlines() if "=" in line)
        info["os"] = osr.get("PRETTY_NAME", "Linux").strip('"')
        info["wsl"] = "microsoft" in (_read("/proc/version") or "").lower()
        m = re.search(r"model name\s*:\s*(.+)", _read("/proc/cpuinfo") or "")
        info["cpu_model"] = m.group(1).strip() if m else platform.machine()
    elif system == "Darwin":
        info["os"] = f"macOS {platform.mac_ver()[0]}"
        info["cpu_model"] = _sysctl("machdep.cpu.brand_string") or platform.machine()
    else:
        info["os"] = system
        info["cpu_model"] = platform.machine()
    info["repo_commit"] = _git(REPO, "rev-parse", "HEAD")
    if mpspdz:
        info["mpspdz_commit"] = _git(pathlib.Path(mpspdz), "rev-parse", "HEAD")
    return info


def _git(path, *args):
    try:
        return subprocess.run(["git", "-C", str(path), *args], capture_output=True, text=True,
                              timeout=30).stdout.strip() or None
    except (OSError, subprocess.SubprocessError):
        return None


def _cgroup_pids_max():
    """(smallest pids.max on this process's cgroup path (v2 or v1), the cgroup that sets it)."""
    best, where = None, None
    for line in (_read("/proc/self/cgroup") or "").splitlines():
        parts = line.split(":", 2)
        if len(parts) != 3:
            continue
        hier, controllers, path = parts
        if hier == "0" and controllers == "":
            base = pathlib.Path("/sys/fs/cgroup")
        elif "pids" in controllers.split(","):
            base = pathlib.Path("/sys/fs/cgroup/pids")
        else:
            continue
        p = base / path.lstrip("/")
        while True:
            v = _read(p / "pids.max")
            if v and v != "max" and (best is None or int(v) < best):
                best, where = int(v), str(p)
            if p == base or p == p.parent:
                break
            p = p.parent
    return best, where


def _user_threads_now():
    if platform.system() != "Linux":
        return None
    uid, count = os.getuid(), 0
    for d in pathlib.Path("/proc").iterdir():
        if not d.name.isdigit():
            continue
        try:
            st = (d / "status").read_text()
        except OSError:
            continue
        m_uid = re.search(r"^Uid:\s+(\d+)", st, re.M)
        m_thr = re.search(r"^Threads:\s+(\d+)", st, re.M)
        if m_uid and m_thr and int(m_uid.group(1)) == uid:
            count += int(m_thr.group(1))
    return count


def raise_session_limits():
    """Raise this process's soft limits to the hard ones (inherited by the parties)."""
    for res in (resource.RLIMIT_NOFILE, getattr(resource, "RLIMIT_NPROC", None)):
        if res is None:
            continue
        try:
            soft, hard = resource.getrlimit(res)
            target = hard
            if platform.system() == "Darwin" and res == resource.RLIMIT_NOFILE and hard == resource.RLIM_INFINITY:
                target = _int(_sysctl("kern.maxfilesperproc")) or 10240
            if soft != target:
                resource.setrlimit(res, (target, hard))
        except (ValueError, OSError):
            pass


def read_limits():
    def rl(name):
        res = getattr(resource, name, None)
        if res is None:
            return None, None
        soft, hard = resource.getrlimit(res)
        inf = resource.RLIM_INFINITY
        return (None if soft == inf else soft), (None if hard == inf else hard)

    system = platform.system()
    try:
        user = pwd.getpwuid(os.getuid()).pw_name
    except KeyError:
        user = str(os.getuid())
    out = {"system": system, "uid": os.getuid(), "user": user}
    out["nofile_soft"], out["nofile_hard"] = rl("RLIMIT_NOFILE")
    out["nproc_soft"], out["nproc_hard"] = rl("RLIMIT_NPROC")
    if system == "Linux":
        out["threads_max"] = _int(_read("/proc/sys/kernel/threads-max"))
        out["pid_max"] = _int(_read("/proc/sys/kernel/pid_max"))
        out["max_map_count"] = _int(_read("/proc/sys/vm/max_map_count"))
        out["somaxconn"] = _int(_read("/proc/sys/net/core/somaxconn"))
        out["overcommit_memory"] = _int(_read("/proc/sys/vm/overcommit_memory"))
        out["ephemeral_low"] = _int(_read("/proc/sys/net/ipv4/ip_local_port_range"))
        out["cgroup_pids_max"], out["cgroup_pids_max_path"] = _cgroup_pids_max()
        out["user_threads_now"] = _user_threads_now()
        if shutil.which("systemctl") and os.getuid() != 0:
            try:
                tm = subprocess.run(["systemctl", "show", f"user-{os.getuid()}.slice", "-p", "TasksMax",
                                     "--value"], capture_output=True, text=True, timeout=10).stdout.strip()
                out["tasks_max"] = _int(tm) if tm and tm != "infinity" and tm.isdigit() else None
            except (OSError, subprocess.SubprocessError):
                out["tasks_max"] = None
    elif system == "Darwin":
        out["num_threads"] = _int(_sysctl("kern.num_threads"))
        out["num_taskthreads"] = _int(_sysctl("kern.num_taskthreads"))
        out["somaxconn"] = _int(_sysctl("kern.ipc.somaxconn"))
        out["ephemeral_low"] = _int(_sysctl("net.inet.ip.portrange.first"))
    return out


def print_limits(limits, parties, thread_extra=THREAD_EXTRA):
    print("Host limits:")
    for k, v in sorted(limits.items()):
        print(f"  {k}: {v}")
    ok = True
    for n in sorted(set(parties)):
        blocking, warnings = limit_problems(n, limits, thread_extra)
        threads = n * threads_per_party(n, thread_extra)
        state = "OK" if not blocking else "BLOCKED"
        print(f"n = {n}: about {threads:,} threads in all ({threads_per_party(n, thread_extra)} per party): {state}")
        for msg, fix in blocking:
            ok = False
            print(f"  blocking: {msg}\n    fix: {fix}")
        for msg, fix in warnings:
            print(f"  warning: {msg}\n    fix: {fix}")
    if not ok:
        print("Nothing was changed. The sweep skips any n whose limits are too low; run the fix commands "
              "yourself if you want those sizes.")
    return ok


# --- running ---------------------------------------------------------------------------


class Sampler(threading.Thread):
    """Samples the party processes in one process group: total RSS and threads."""

    def __init__(self, pgid, interval=2.0):
        super().__init__(daemon=True)
        self.pgid, self.interval = pgid, interval
        self.peak_rss_mb = 0.0
        self.peak_threads = 0
        self.peak_party_threads = 0
        self.peak_parties = 0
        self.peak_compile_mb = 0.0
        self.stop_event = threading.Event()

    def sample(self):
        rss_kb, threads, parties, party_threads, compile_kb = 0, 0, 0, 0, 0
        if platform.system() == "Linux":
            for d in pathlib.Path("/proc").iterdir():
                if not d.name.isdigit():
                    continue
                try:
                    stat = (d / "stat").read_text()
                    if int(stat.rsplit(")", 1)[1].split()[2]) != self.pgid:
                        continue
                    argv = (d / "cmdline").read_bytes().split(b"\0")[:3]  # [1]: under an emulator
                    status = (d / "status").read_text()
                except (OSError, ValueError, IndexError):
                    continue
                if any(a.endswith(b"compile.py") for a in argv):
                    m = re.search(r"^VmRSS:\s+(\d+)", status, re.M)
                    compile_kb = max(compile_kb, int(m.group(1)) if m else 0)
                    continue
                if not any(a.endswith(b"party.x") for a in argv[:2]):
                    continue
                m = re.search(r"^VmRSS:\s+(\d+)", status, re.M)
                t = re.search(r"^Threads:\s+(\d+)", status, re.M)
                rss_kb += int(m.group(1)) if m else 0
                n_threads = int(t.group(1)) if t else 0
                threads += n_threads
                party_threads = max(party_threads, n_threads)
                parties += 1
        else:
            try:
                out = subprocess.run(["ps", "-A", "-o", "pgid=,rss=,command="], capture_output=True,
                                     text=True, timeout=20).stdout
            except (OSError, subprocess.SubprocessError):
                return
            for line in out.splitlines():
                parts = line.split(None, 2)
                if len(parts) == 3 and parts[0] == str(self.pgid) and parts[2].split()[0].endswith("party.x"):
                    rss_kb += int(parts[1])
                    parties += 1
        self.peak_rss_mb = max(self.peak_rss_mb, rss_kb / 1024)
        self.peak_threads = max(self.peak_threads, threads)
        self.peak_party_threads = max(self.peak_party_threads, party_threads)
        self.peak_parties = max(self.peak_parties, parties)
        self.peak_compile_mb = max(self.peak_compile_mb, compile_kb / 1024)

    def run(self):
        while not self.stop_event.wait(self.interval):
            self.sample()


CURRENT = {"proc": None}  # the orchestrator run in progress, for the signal handlers


def on_terminate(signum, _frame):
    """SIGHUP (terminal closed) or SIGTERM: stop the running committee too. Its
    parties run in their own session and would otherwise keep running for hours."""
    proc = CURRENT["proc"]
    if proc is not None:
        print(f"\nsignal {signum}: stopping the running committee", flush=True)
        kill_group(proc)
    sys.exit(128 + signum)


def stray_parties(mpspdz):
    """PIDs of *party.x processes whose working directory is this MP-SPDZ dir:
    leftovers of an interrupted run, which would collide with a new one."""
    root = os.path.realpath(mpspdz)
    pids = []
    if platform.system() == "Linux":
        for d in pathlib.Path("/proc").iterdir():
            if not d.name.isdigit():
                continue
            try:
                argv = (d / "cmdline").read_bytes().split(b"\0")[:2]
                if any(a.endswith(b"party.x") for a in argv) and os.path.realpath(d / "cwd") == root:
                    pids.append(int(d.name))
            except OSError:
                continue
    else:
        try:
            out = subprocess.run(["lsof", "-a", "-d", "cwd", "-c", "party.x", "-Fpn"], capture_output=True,
                                 text=True, timeout=30).stdout
        except (OSError, subprocess.SubprocessError):
            return []
        pid = None
        for line in out.splitlines():
            if line.startswith("p"):
                pid = int(line[1:])
            elif line.startswith("n") and pid and os.path.realpath(line[1:]) == root:
                pids.append(pid)
    return pids


def kill_group(proc):
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(proc.pid, sig)
        except (ProcessLookupError, PermissionError):
            return
        try:
            proc.wait(timeout=15)
        except subprocess.TimeoutExpired:
            continue
        if sig == signal.SIGTERM:
            # the orchestrator is gone; its parties may still be alive in the group
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            return


def rust_reference_signature(seed_hex, message, rnd_hex):
    try:
        out = subprocess.run([str(REFERENCE_CLI), "sign", "--seed", seed_hex, "--message",
                              message.encode().hex(), "--rnd", rnd_hex],
                             capture_output=True, text=True, timeout=120)
    except OSError:
        return None
    if out.returncode != 0:
        return None
    text = out.stdout.strip()
    try:
        data = json.loads(text)
        return data.get("signature") if isinstance(data, dict) else None
    except json.JSONDecodeError:
        return text if re.fullmatch(r"[0-9a-f]+", text) else None


def tail(text, chars=3000):
    return text[-chars:] if text else ""


def run_one(args, plan, try_index, seq, host, limits, host_points, host_walls, thread_extra):
    n, protocol, mode = plan["n"], plan["protocol"], plan["mode"]
    theta = plan.get("theta", "parity")
    key = plan_key(plan)
    out = pathlib.Path(args.out)
    (out / "runs").mkdir(parents=True, exist_ok=True)
    (out / "logs").mkdir(parents=True, exist_ok=True)
    stem = f"{'preflight-' if args.preflight else ''}{key}-try{try_index}-{time.strftime('%Y%m%dT%H%M%S')}"
    report_path = out / "runs" / f"{stem}.json"
    log_path = out / "logs" / f"{stem}.log"
    window = port_window(limits.get("ephemeral_low"))
    port = first_port(seq, n, window)
    attempts = 1 if mode == "audit" else args.random_max_attempts
    cmd = [sys.executable, str(ORCHESTRATOR), "--mpspdz", str(args.mpspdz), "--parties", str(n),
           "--protocol", protocol, "--mode", mode, "--max-attempts", str(attempts),
           "--port", str(port), "--port-max", str(window[1]), "--message", MESSAGE, "--reuse-compiled",
           "--report", str(report_path)]
    if mode == "audit":
        cmd += ["--seed", AUDIT_SEED, "--rnd", AUDIT_RND]
    if theta == BINARY:
        cmd += ["--theta", BINARY]
    timeout = run_timeout_s(profile(protocol, theta), n, host["cores"], attempts, host_walls, args.timeout_hours)
    row = {"key": key, "n": n, "t": (n - 1) // 2, "protocol": protocol, "security": SECURITY.get(protocol),
           "mode": mode, "theta": theta, "try": try_index, "even_n": n % 2 == 0, "preflight": bool(args.preflight),
           "started_at": datetime.datetime.now().isoformat(timespec="seconds"),
           "command": " ".join(cmd[1:]).replace(str(pathlib.Path.home()), "~"), "timeout_s": round(timeout)}
    if n % 2 == 0:
        row["scope_note"] = EVEN_NOTE
    if theta == BINARY:
        row["label"] = BINARY_LABEL
    print(f"[{row['started_at']}] {key} try {try_index}: n={n} {SECURITY.get(protocol)} {mode}"
          f"{' ' + BINARY if theta == BINARY else ''}, "
          f"timeout {timeout / 3600:.1f} h, log {log_path}", flush=True)
    t0 = time.time()
    with open(log_path, "w") as log:
        proc = subprocess.Popen(cmd, cwd=str(REPO), stdout=log, stderr=subprocess.STDOUT,
                                stdin=subprocess.DEVNULL, start_new_session=True)
        CURRENT["proc"] = proc
        sampler = Sampler(proc.pid)
        sampler.start()
        timed_out = False
        try:
            proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
        except KeyboardInterrupt:
            kill_group(proc)
            raise
        finally:
            sampler.stop_event.set()
            sampler.join(timeout=10)
        kill_group(proc)  # strays: a crashed party can leave the others waiting
        CURRENT["proc"] = None
    row["wall_total_s"] = round(time.time() - t0, 1)
    row["finished_at"] = datetime.datetime.now().isoformat(timespec="seconds")
    row["peak_rss_total_mb"] = round(sampler.peak_rss_mb, 1) or None
    row["peak_threads_total"] = sampler.peak_threads or None
    row["threads_per_party"] = sampler.peak_party_threads or None
    row["parties_seen"] = sampler.peak_parties or None
    row["peak_compile_rss_mb"] = round(sampler.peak_compile_mb, 1) or None  # Linux only
    log_text = log_path.read_text(errors="replace")
    report = None
    if report_path.exists():
        try:
            report = json.loads(report_path.read_text())
        except json.JSONDecodeError:
            report = None
    if report:
        row.update(summarize_report(report))
        row["accepted"] = report.get("accepted", "signature" in report)
        row["python_verify"] = report.get("python_verify")
        row["rustcrypto_verify"] = report.get("rustcrypto_verify")
        row["signature_verified"] = bool(report.get("python_verify") and report.get("rustcrypto_verify"))
        sig = report.get("signature")
        if sig:
            row["signature_sha256"] = hashlib.sha256(bytes.fromhex(sig)).hexdigest()
        if mode == "audit":
            rust_sig = rust_reference_signature(AUDIT_SEED, MESSAGE, AUDIT_RND)
            row["matches_python_reference"] = report.get("signature_matches_reference")
            row["matches_rust_reference"] = (sig == rust_sig) if sig and rust_sig else None
            if rust_sig:
                row["rust_reference_sha256"] = hashlib.sha256(bytes.fromhex(rust_sig)).hexdigest()
            row["byte_identical"] = bool(row["matches_python_reference"] and row["matches_rust_reference"])
        else:
            row["byte_identical"] = None
    ok = (not timed_out and proc.returncode == 0 and report is not None and row.get("signature_verified")
          and (mode != "audit" or row.get("byte_identical")))
    row["exit_code"] = proc.returncode
    row["success"] = bool(ok)
    row["status"] = "ok" if ok else "failed"
    if not ok:
        row["error"] = "timeout" if timed_out else f"exit code {proc.returncode}"
        row["error_tail"] = tail(log_text)
    row["host"] = host
    with open(results_file(args), "a") as f:
        f.write(json.dumps(row) + "\n")
    print(f"  -> {row['status']}: {row.get('rounds_per_attempt')} rounds, "
          f"{row.get('mb_per_party_per_attempt')} MB/party/attempt, wall {row['wall_total_s']} s, "
          f"peak RSS/party {row.get('peak_rss_party_mb')} MB, total {row.get('peak_rss_total_mb')} MB, "
          f"threads/party {row.get('threads_per_party')}, verified {row.get('signature_verified')}, "
          f"byte-identical {row.get('byte_identical')}", flush=True)
    if not ok:
        print("  error tail:\n    " + "\n    ".join(tail(log_text, 1200).splitlines()[-15:]), flush=True)
    return row


def compiled_already(mpspdz, n, mode, theta="parity"):
    """True if an audit run at n can reuse compiled programs (the orchestrator checks
    the stamps again). Random mode deals a fresh key, whose matrix is compiled in."""
    if mode != "audit":
        return False
    sched = pathlib.Path(mpspdz) / "Programs" / "Schedules"
    suffix = f"-{BINARY}" if theta == BINARY else ""
    return all((sched / f"mldsa65_sign_attempt-{phase}-{n}-{m}-0{suffix}.stamp").exists()
               for phase, m in (("key", "random"), ("b", "random"), ("a", "audit")))


def results_file(args):
    return pathlib.Path(args.out) / ("preflight.jsonl" if args.preflight else "results.jsonl")


def record_skip(args, plan, reason, host):
    plan = {k: v for k, v in plan.items() if k != "skip"}
    row = {"key": plan_key(plan), **plan, "status": "skipped",
           "success": False, "reason": reason, "even_n": plan["n"] % 2 == 0,
           "finished_at": datetime.datetime.now().isoformat(timespec="seconds"), "host": host}
    with open(results_file(args), "a") as f:
        f.write(json.dumps(row) + "\n")
    print(f"skip {row['key']}: {reason}", flush=True)
    return row


def openssl_binary():
    if platform.system() == "Darwin":
        for prefix in ("/opt/homebrew/opt/openssl@3", "/usr/local/opt/openssl@3"):
            if os.access(f"{prefix}/bin/openssl", os.X_OK):
                return f"{prefix}/bin/openssl"
    return shutil.which("openssl") or "openssl"


def ensure_certs(mpspdz, n):
    """TLS certificates for parties 0..n-1 in Player-Data, as Scripts/setup-ssl.sh
    makes them (CN=P<i>), valid for ten years, and the hash links MP-SPDZ looks up."""
    data = pathlib.Path(mpspdz) / "Player-Data"
    data.mkdir(parents=True, exist_ok=True)
    missing = [i for i in range(n) if not (data / f"P{i}.pem").exists() or not (data / f"P{i}.key").exists()]
    if not missing and any(data.glob("*.0")):
        return 0
    openssl = openssl_binary()
    print(f"generating {len(missing)} TLS certificates in {data}", flush=True)

    def make(i):
        subprocess.run([openssl, "req", "-newkey", "rsa:2048", "-nodes", "-x509", "-days", "3650",
                        "-out", str(data / f"P{i}.pem"), "-keyout", str(data / f"P{i}.key"),
                        "-subj", f"/CN=P{i}"], check=True, capture_output=True, stdin=subprocess.DEVNULL)

    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as pool:
        list(pool.map(make, missing))
    for link in data.glob("*.[0-9]"):
        if link.is_symlink() or re.fullmatch(r"[0-9a-f]{8}\.\d+", link.name):
            link.unlink()
    r = subprocess.run([openssl, "rehash", str(data)], capture_output=True, text=True)
    if r.returncode != 0:
        subprocess.run(["c_rehash", str(data)], check=True, capture_output=True)
    return len(missing)


def host_measurements(rows):
    """Per profile (protocol, and theta if binary): (n, peak RSS per party) and (n, wall per attempt) from this host's
    successful runs, and the extra threads per party beyond THREADS_PER_PEER*(n-1)."""
    rss, walls, extras = {}, {}, []
    for r in rows:
        if not r.get("success"):
            continue
        prof = profile(r["protocol"], r.get("theta", "parity"))
        if r.get("peak_rss_party_mb"):
            rss.setdefault(prof, {})[r["n"]] = max(r["peak_rss_party_mb"], rss.get(prof, {}).get(r["n"], 0))
        if r.get("wall_per_attempt_s"):
            walls.setdefault(prof, []).append((r["n"], r["wall_per_attempt_s"]))
        if r.get("threads_per_party"):
            extras.append(r["threads_per_party"] - THREADS_PER_PEER * (r["n"] - 1))
    thread_extra = max([THREAD_EXTRA] + extras)
    return {p: sorted(v.items()) for p, v in rss.items()}, walls, thread_extra


def make_tarball(out, host, tag=""):
    out = pathlib.Path(out)
    name = f"desktop-results{tag}-{re.sub(r'[^A-Za-z0-9_.-]', '_', host['hostname'])}-" \
           f"{datetime.date.today().isoformat()}.tar.gz"
    path = out / name
    with tarfile.open(path, "w:gz") as tar:
        for rel in ["results.jsonl", "preflight.jsonl", "summary.md", "host.json", "limits.json",
                    "round_cost.jsonl", "latency.txt", "churn.json", "churn.txt"]:
            if (out / rel).exists():
                tar.add(out / rel, arcname=f"desktop-results/{rel}")
        for sub in ("runs", "logs"):
            if (out / sub).exists():
                tar.add(out / sub, arcname=f"desktop-results/{sub}")
    return path


def latency(args, host):
    delays = [d for d in parse_int_list(args.latency) if d > 0]
    if host["system"] == "Darwin":
        print("On macOS, use scripts/committee_signing/latency/sweep.sh (dummynet):\n"
              f"  {REPO}/scripts/committee_signing/latency/sweep.sh {args.mpspdz} round_cost.jsonl atlas-party.x")
        return 0
    if host["system"] != "Linux":
        print("--latency supports Linux (tc netem) and macOS (dummynet) only")
        return 2
    sudo = [] if os.getuid() == 0 else ["sudo"]
    print("The latency sweep changes the queueing discipline of the loopback interface 'lo' with these "
          "commands (as root), one delay at a time, and removes it at the end:")
    for d in delays:
        for c in netem_commands(d):
            print("  " + " ".join(sudo + c))
    print("  " + " ".join(sudo + netem_off_command()))
    print("Only TCP to or from ports 14336-16383 is delayed (the round probe uses 15000-15999).")
    if not args.apply_netem:
        print("Nothing was changed. Re-run with --apply-netem to run them.")
        return 0
    if not shutil.which("tc"):
        print("tc not found: install iproute2 (apt) or iproute-tc (dnf)")
        return 2
    out = pathlib.Path(args.out)
    results = out / "round_cost.jsonl"
    protocols = parse_int_list_str(args.protocols)
    parties = parse_int_list(args.latency_parties)
    try:
        for d in [0] + delays:
            subprocess.run(sudo + netem_off_command(), capture_output=True)
            if d:
                for c in netem_commands(d):
                    subprocess.run(sudo + c, check=True)
            for protocol in protocols:
                for n in parties:
                    subprocess.run([sys.executable, str(ROUND_PROBE), "--mpspdz", str(args.mpspdz),
                                    "--delay-ms", str(d), "--parties", str(n), "--protocol", protocol,
                                    "--results", str(results)], check=True, stdin=subprocess.DEVNULL)
    except subprocess.CalledProcessError as e:
        print(f"netem step failed: {e}. If the kernel lacks sch_netem (some WSL2 kernels), "
              "the latency sweep is not available on this host.")
        return 1
    finally:
        subprocess.run(sudo + netem_off_command(), capture_output=True)
        print("loopback delay removed")
    analysis = subprocess.run([sys.executable, str(ROUND_PROBE), "--analyze", "--results", str(results)],
                              capture_output=True, text=True).stdout
    (out / "latency.txt").write_text(analysis)
    print(analysis)
    return 0


def parse_int_list_str(text):
    return [p.strip() for p in str(text).split(",") if p.strip()]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mpspdz", help="MP-SPDZ directory with atlas-party.x and malicious-atlas-party.x")
    ap.add_argument("--out", default="desktop-results")
    ap.add_argument("--parties", default=",".join(map(str, DEFAULT_PARTIES)))
    ap.add_argument("--protocols", default=None,
                    help=f"default {SEMI_HONEST},{MALICIOUS}; with --theta binary {SEMI_HONEST},{BINCHK}")
    ap.add_argument("--theta", choices=["parity", BINARY], default="parity",
                    help="binary: phase a's SHAKE256 on binary shares (prototype; needs install.sh --binary)")
    ap.add_argument("--include-random", action="store_true", help="add one random-mode signature per n")
    ap.add_argument("--random-protocol", default=SEMI_HONEST)
    ap.add_argument("--random-only", action="store_true",
                    help="one random-mode signature per protocol in --protocols, no audit runs")
    ap.add_argument("--random-max-attempts", type=int, default=15)
    ap.add_argument("--max-n", type=int, default=None)
    ap.add_argument("--even", action="store_true", help="allow even n (untested; labelled in the results)")
    ap.add_argument("--resume", action="store_true", help="skip runs that already succeeded in results.jsonl")
    ap.add_argument("--retries", type=int, default=2, help="extra tries after a failed run")
    ap.add_argument("--reserve-gb", type=float, default=None,
                    help="memory left for everything else (default: 10%% of RAM, 1 to 4 GB)")
    ap.add_argument("--force", action="store_true", help="run sizes the memory or limit checks would skip")
    ap.add_argument("--timeout-hours", type=float, default=None)
    ap.add_argument("--dry-run", action="store_true", help="print the plan and the sizing, run nothing")
    ap.add_argument("--preflight", action="store_true",
                    help="n = 3 audit runs of the given protocols; exit 1 unless byte-identical")
    ap.add_argument("--check-limits", action="store_true", help="print the host limits for --parties and exit")
    ap.add_argument("--latency", default=None, help="one-way delays in ms, e.g. 10,50,100")
    ap.add_argument("--latency-parties", default="3")
    ap.add_argument("--apply-netem", action="store_true", help="actually run the tc commands (sudo)")
    args = ap.parse_args(argv)

    raise_session_limits()
    if args.protocols is None:
        args.protocols = f"{SEMI_HONEST},{BINCHK}" if args.theta == BINARY else f"{SEMI_HONEST},{MALICIOUS}"
    protocols = parse_int_list_str(args.protocols)
    for p in protocols + [args.random_protocol]:
        if p not in SECURITY:
            ap.error(f"unknown protocol {p}; use {SEMI_HONEST}, {MALICIOUS}, {GF128} or {BINCHK}")
        if p in (GF128, BINCHK) and args.theta != BINARY:
            ap.error(f"{p} only differs in its binary circuit; use it with --theta binary")
    parties = [3] if args.preflight else parse_int_list(args.parties)
    try:
        plan = plan_rows(parties, protocols, args.include_random and not args.preflight,
                         args.random_protocol, args.max_n, args.even, args.theta,
                         args.random_only and not args.preflight)
    except ValueError as e:
        ap.error(str(e))
    limits = read_limits()
    out = pathlib.Path(args.out)
    if args.check_limits:
        print_limits(limits, [p["n"] for p in plan])
        return 0
    if not args.mpspdz:
        ap.error("--mpspdz is required")
    args.mpspdz = str(pathlib.Path(args.mpspdz).resolve())
    out.mkdir(parents=True, exist_ok=True)
    args.out = str(out.resolve())
    for sig in (signal.SIGHUP, signal.SIGTERM):
        signal.signal(sig, on_terminate)
    strays = stray_parties(args.mpspdz)
    if strays:
        print(f"stopping {len(strays)} party processes left in {args.mpspdz} by an interrupted run", flush=True)
        for pid in strays:
            try:
                os.kill(pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
        time.sleep(2)
    host = host_info(args.mpspdz)
    if args.reserve_gb is None:
        args.reserve_gb = round(default_reserve_gb(host["mem_total_gb"]), 1)
    if args.preflight:
        args.force = True  # n = 3 is tiny; a too-small host fails visibly instead
    (out / "host.json").write_text(json.dumps(host, indent=1))
    (out / "limits.json").write_text(json.dumps({k: v for k, v in limits.items() if k not in ("user", "uid")},
                                                indent=1))
    if args.latency:
        return latency(args, host)

    for binary in sorted(set(p["protocol"] for p in plan if not p.get("skip"))):
        if not os.access(pathlib.Path(args.mpspdz) / binary, os.X_OK):
            print(f"missing {args.mpspdz}/{binary}; build it first (scripts/desktop/install.sh)")
            return 2
    if not REFERENCE_CLI.exists():
        print(f"missing {REFERENCE_CLI}; run: cargo build --features raw-real-mldsa --bin committee_signing_reference")
        return 2
    if not os.access("/usr/bin/time", os.X_OK):
        print("missing /usr/bin/time; install the 'time' package")
        return 2

    results_path = results_file(args)
    previous = load_results(results_path)
    done = completed_keys(previous) if args.resume and not args.preflight else set()
    rss_points, walls, thread_extra = host_measurements(previous if not args.preflight else [])
    print(f"Host: {host['cpu_model']}, {host['cores']} cores, {host['mem_total_gb']} GB RAM "
          f"({host['mem_available_gb_at_start']} GB available), {host['os']}, kernel {host['kernel']}"
          f"{', WSL2' if host['wsl'] else ''}")
    if args.theta == BINARY:
        print(f"Binary pass: {BINARY_LABEL} (docs/cryptography/binary-keccak.md)")
    print("Plan (sequential):")
    for p in plan:
        key = plan_key(p)
        if p.get("skip"):
            print(f"  {key:<40} skip: {p['skip']}")
            continue
        prof = profile(p["protocol"], p["theta"])
        fits, need, budget = memory_verdict(prof, p["n"], host["mem_available_gb_at_start"],
                                            rss_points.get(prof, ()), args.reserve_gb, thread_extra,
                                            compiles=not compiled_already(args.mpspdz, p["n"], p["mode"], p["theta"]))
        blocking, _ = limit_problems(p["n"], limits, thread_extra)
        attempts = 1 if p["mode"] == "audit" else args.random_max_attempts
        eta = predicted_attempt_s(prof, p["n"], host["cores"], walls.get(prof, ()))
        state = "done" if key in done else ("ok" if fits and not blocking else
                                            ("needs-memory" if not fits else "blocked-by-limits"))
        if args.force and state not in ("done", "ok"):
            state += ", running anyway (--force)"
        print(f"  {key:<40} est. peak {need:>7} GB of {budget} GB, ~{eta / 60:.0f} min/attempt "
              f"(x{attempts if p['mode'] == 'audit' else '~5'}), {state}")
    if args.dry_run:
        print_limits(limits, sorted(set(p["n"] for p in plan)), thread_extra)
        return 0
    max_n = max(p["n"] for p in plan) if plan else 3
    ensure_certs(args.mpspdz, max_n)

    seq = 0
    rows = list(previous)
    skipped_mem = set()
    failures = 0
    for p in plan:
        key = plan_key(p)
        if key in done:
            print(f"done already: {key}")
            continue
        if p.get("skip"):
            rows.append(record_skip(args, p, p["skip"], host))
            continue
        prof = profile(p["protocol"], p["theta"])
        rss_points, walls, thread_extra = host_measurements(rows if not args.preflight else [])
        if (prof, p["mode"]) in skipped_mem and not args.force:
            rows.append(record_skip(args, p, "a smaller n of this protocol and mode did not fit in memory", host))
            continue
        _, avail = memory_gb()
        fits, need, budget = memory_verdict(prof, p["n"], avail, rss_points.get(prof, ()),
                                            args.reserve_gb, thread_extra,
                                            compiles=not compiled_already(args.mpspdz, p["n"], p["mode"], p["theta"]))
        blocking, warnings = limit_problems(p["n"], read_limits(), thread_extra)
        if (not fits or blocking) and not args.force:
            if not fits:
                reason = (f"estimated peak {need} GB exceeds the {budget} GB available now "
                          f"(after a {args.reserve_gb} GB reserve); --force runs it anyway")
                skipped_mem.add((prof, p["mode"]))
            else:
                reason = "; ".join(f"{m} (fix: {f})" for m, f in blocking)
            rows.append(record_skip(args, p, reason, host))
            continue
        for msg, fix in warnings:
            print(f"  warning: {msg} (fix: {fix})")
        for try_index in range(args.retries + 1):
            row = run_one(args, p, try_index, seq, host, limits, rss_points.get(prof, ()),
                          walls.get(prof, ()), thread_extra)
            seq += 1
            rows.append(row)
            if row["success"]:
                break
        else:
            failures += 1

    if not args.preflight:
        summary = summary_markdown([r for r in rows if not r.get("preflight")], host)
        (out / "summary.md").write_text(summary)
        print()
        print(summary)
    else:
        latest = {}
        for r in rows:
            latest[r["key"]] = r
        ok = all(latest.get(plan_key(p), {}).get("byte_identical") for p in plan)
        for p in plan:
            r = latest.get(plan_key(p), {})
            print(f"preflight {r.get('key')}: byte-identical={r.get('byte_identical')} "
                  f"(python={r.get('matches_python_reference')}, rust={r.get('matches_rust_reference')}), "
                  f"signature sha256 {r.get('signature_sha256')}, rust reference sha256 "
                  f"{r.get('rust_reference_sha256')}, wall {r.get('wall_total_s')} s")
        print("PREFLIGHT PASSED" if ok else "PREFLIGHT FAILED")
        return 0 if ok else 1
    tarball = make_tarball(out, host, f"-{BINARY}" if args.theta == BINARY else "")
    print(f"Results: {out / 'results.jsonl'}\nSummary: {out / 'summary.md'}\nSend back: {tarball}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
