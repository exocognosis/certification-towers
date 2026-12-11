#!/usr/bin/env bash
# Live monitor for a sweep running as root inside WSL2: one status line every 5 seconds, and a
# line whenever a run finishes. Read-only; Ctrl+C stops the monitor, not the sweep.
#   wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/wsl-watch.sh?ref=proto/binary-keccak' | bash"
seen=0
while true; do
    W=/root/lattice-aggregation-desktop
    b=/root/lattice-aggregation-desktop-binary
    [ -n "$(ls -t $b/results/logs/*.log 2>/dev/null | head -1)" ] && W=$b
    log=$(ls -t $W/results/logs/*.log 2>/dev/null | head -1)
    run=$(basename "${log:-none}" .log | sed 's/-[0-9]\{8\}T[0-9]\{6\}$//')
    last=$(tail -1 "$log" 2>/dev/null | cut -c1-90)
    parties=$(pgrep -xc atlas-party.x)
    mal=$(pgrep -xc malicious-atlas)
    printf '%s load %5s mem %3sGB parties %3s+%-3s %-38s %s\n' "$(date +%T)" "$(cut -d' ' -f1 /proc/loadavg)" \
        "$(free -g | awk '/Mem/{print $3}')" "$parties" "$mal" "$run" "$last"
    res=$W/results/results.jsonl
    n=$( { wc -l < "$res"; } 2>/dev/null || echo 0)
    if [ "$n" -gt "$seen" ]; then
        tail -n $((n - seen)) "$res" | python3 -c '
import json, sys
for line in sys.stdin:
    try:
        r = json.loads(line)
    except ValueError:
        continue
    print("   >>> FINISHED %s: %s, %s rounds, %s s, %s MB/party, verified %s%s" % (
        r.get("key"), r.get("status"), r.get("rounds_per_attempt"), r.get("wall_total_s"),
        r.get("mb_per_party_per_attempt"), r.get("signature_verified"),
        "" if r.get("success") else ", " + str(r.get("error") or r.get("reason"))[:60]))
' 2>/dev/null
        seen=$n
    fi
    sleep 5
done
