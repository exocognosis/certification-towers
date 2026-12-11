#!/usr/bin/env bash
# Watchdog for a sweep running as root inside WSL2. Run it in its own window; Ctrl+C stops it.
#   wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/wsl-watchdog.sh?ref=proto/binary-keccak' | bash"
#
# 1. Stall: if a run has fewer than n parties alive and the load stays below 2 for 3 minutes
#    (the failure mode seen at n = 191: parties died at start-up, the rest wait forever), it
#    ends the party processes only (pkill -x). The sweep then records the failure and retries
#    or moves on at once, instead of after its timeout. It never stops the sweep itself.
# 2. Copy: every 5 minutes it copies results, summaries and logs of both workdirs to
#    latagg-results\live on the Windows Desktop, so they survive a WSL or PC failure.
out=$(ls -d /mnt/c/Users/*/Desktop/latagg-results /mnt/c/Users/*/OneDrive*/Desktop/latagg-results 2>/dev/null | head -1)
[ -n "$out" ] || out=/root/latagg-results-copy
live="$out/live"; mkdir -p "$live"
echo "watchdog started $(date +%T); copies go to $live"
low=0; tick=0
while true; do
    orch=$(pgrep -of run_committee_signing.py)
    if [ -n "$orch" ]; then
        n=$(tr '\0' ' ' < /proc/$orch/cmdline | sed -n 's/.*--parties \([0-9]*\).*/\1/p')
        alive=$(( $(pgrep -xc atlas-party.x) + $(pgrep -xc malicious-atlas) ))
        load=$(cut -d' ' -f1 /proc/loadavg)
        if [ -n "$n" ] && [ "$alive" -gt 0 ] && [ "$alive" -lt "$n" ] && awk -v l="$load" 'BEGIN{exit !(l < 2)}'; then
            low=$((low + 1))
            echo "$(date +%T) possible stall: $alive of $n parties alive, load $load ($low/6)"
        else
            low=0
        fi
        if [ "$low" -ge 6 ]; then
            echo "$(date +%T) STALL: $alive of $n parties alive for 3 minutes; ending the parties so the sweep moves on"
            pkill -x atlas-party.x; pkill -x malicious-atlas
            echo "$(date +%T) stall at n=$n: ended $alive parties" >> "$live/watchdog-events.txt"
            low=0
        fi
    else
        low=0
    fi
    if [ $((tick % 10)) -eq 0 ]; then
        for w in /root/lattice-aggregation-desktop /root/lattice-aggregation-desktop-binary; do
            [ -d "$w/results" ] || continue
            d="$live/$(basename "$w")"; mkdir -p "$d"
            cp -r "$w/results/." "$d/" 2>/dev/null
        done
        echo "$(date +%T) copied results to $live"
    fi
    tick=$((tick + 1))
    sleep 30
done
