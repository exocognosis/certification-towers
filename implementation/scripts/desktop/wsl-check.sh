#!/usr/bin/env bash
# Status check (and thread-limit fix) for a sweep running as root inside WSL2.
# Fetch-and-run, so that no quoting has to survive a chat message:
#   wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/wsl-check.sh?ref=proto/binary-keccak' | bash"
# It raises every cgroup pids.max to max (WSL caps threads below what n = 255 needs),
# then prints what the sweep is doing. It never stops or restarts anything.
W=/root/lattice-aggregation-desktop
[ -d /root/lattice-aggregation-desktop-binary/results ] && [ -n "$(ls -t /root/lattice-aggregation-desktop-binary/results/logs 2>/dev/null | head -1)" ] \
    && W=/root/lattice-aggregation-desktop-binary
for f in $(find /sys/fs/cgroup -name pids.max); do echo max > "$f"; done 2>/dev/null
systemctl set-property --runtime user-0.slice TasksMax=infinity >/dev/null 2>&1
echo "time $(date +%T)   workdir $W"
echo "sweep processes: $(pgrep -fc sweep.py)   party processes: $(pgrep -fc 'party.*[.]x')"
echo "load: $(cut -d' ' -f1-3 /proc/loadavg)   memory used: $(free -g | awk '/Mem/{print $3}') GB of $(free -g | awk '/Mem/{print $2}') GB"
pid=$(pgrep -of sweep.py)
if [ -n "$pid" ]; then
    c=$(cut -d: -f3 /proc/$pid/cgroup)
    echo "sweep cgroup chain (each should be max):"
    while [ -n "$c" ]; do echo "  $c $(cat /sys/fs/cgroup$c/pids.max 2>/dev/null)"; c=${c%/*}; done
fi
echo "party states (R running, S waiting, D disk, Z dead):"
ps -eo stat,comm | awk '/party/{print "  " substr($1,1,1)}' | sort | uniq -c
echo "kernel messages about limits or memory:"
dmesg 2>/dev/null | grep -iE 'pids controller|fork rejected|oom|killed process|out of memory' | tail -5 | sed 's/^/  /'
log=$(ls -t $W/results/logs/*.log 2>/dev/null | head -1)
echo "last lines of $log:"
tail -12 "$log" 2>/dev/null | cut -c1-200 | sed 's/^/  /'
echo "finished runs (key, status, rounds, wall s, error):"
python3 - "$W/results/results.jsonl" <<'EOF' 2>/dev/null
import json, sys
for line in open(sys.argv[1]):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    print("  %-40s %-8s %-8s %-8s %s" % (r.get("key"), r.get("status"), r.get("rounds_per_attempt"),
                                         r.get("wall_total_s"), (r.get("error") or r.get("reason") or "")[:80]))
rows = [json.loads(l) for l in open(sys.argv[1]) if l.strip().startswith("{")]
failed = [r for r in rows if r.get("status") == "failed"]
if failed:
    r = failed[-1]
    print("last failure: %s try %s" % (r.get("key"), r.get("try")))
    tail = [l for l in (r.get("error_tail") or "").splitlines() if l.strip()]
    for l in tail[-25:]:
        print("  | " + l[:220])
EOF
