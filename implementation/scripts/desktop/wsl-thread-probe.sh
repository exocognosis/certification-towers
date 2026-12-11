#!/usr/bin/env bash
# Measures how many threads this host really allows in total: starts processes of 1,000
# threads each (default stack size, as MP-SPDZ's parties) until one fails, prints the total
# and the error, then releases them all. Run it while no sweep is running. As root inside WSL:
#   wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/wsl-thread-probe.sh?ref=proto/binary-keccak' | bash"
echo "sweeps running: $(pgrep -fc sweep.py)  parties running: $(pgrep -fc 'party.*[.]x')"
echo "limits: pid_max $(cat /proc/sys/kernel/pid_max) threads-max $(cat /proc/sys/kernel/threads-max)" \
     "nproc $(ulimit -u) stack $(ulimit -s) KB  cgroup $(cut -d: -f3 /proc/self/cgroup)" \
     "pids.max $(cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/pids.max 2>/dev/null)"
cat > /tmp/latagg-thread-probe.py <<'EOF'
import os, subprocess, sys, threading
PER = 1000
if len(sys.argv) > 1 and sys.argv[1] == "child":
    ev, n, err = threading.Event(), 0, ""
    try:
        for _ in range(PER):
            threading.Thread(target=ev.wait, daemon=True).start()
            n += 1
    except Exception as e:
        err = repr(e)
    print(n, err, flush=True)
    sys.stdin.read()
    sys.exit(0)
target = int(sys.argv[1])
kids, total, err = [], 0, ""
while total < target and not err:
    try:
        p = subprocess.Popen([sys.executable, __file__, "child"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, text=True)
    except OSError as e:
        err = "fork: " + repr(e)
        break
    kids.append(p)
    parts = p.stdout.readline().strip().split(" ", 1)
    total += int(parts[0] or 0)
    if len(parts) > 1 and parts[1]:
        err = parts[1]
    if len(kids) % 20 == 0:
        print(f"  {total} threads so far", flush=True)
print(f"RESULT: {total} threads in {len(kids)} processes; error: {err or 'none (target reached)'}", flush=True)
for p in kids:
    try:
        p.stdin.close()
    except OSError:
        pass
for p in kids:
    p.wait()
EOF
python3 /tmp/latagg-thread-probe.py 280000
echo "kernel messages:"; dmesg 2>/dev/null | grep -iE 'pids|fork|oom|memory' | tail -3
echo "memory: $(free -g | awk '/Mem/{print $3 " GB used of " $2}')   commit: $(grep -E 'Committed_AS|CommitLimit' /proc/meminfo | tr -s ' ' | tr '\n' ' ')"
