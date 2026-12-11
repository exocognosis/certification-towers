#!/usr/bin/env bash
# Reads what the parties of a hung run have written so far, from the orchestrator's pipes
# (parties that exited early leave their error there), plus the host's port and file limits.
# Read-only, except that it drains those pipes. Run as root inside WSL:
#   wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/wsl-party-errors.sh?ref=proto/binary-keccak' | bash"
orch=$(pgrep -of run_committee_signing.py)
[ -n "$orch" ] || { echo "no orchestrator running"; exit 0; }
echo "orchestrator $orch: $(tr '\0' ' ' < /proc/$orch/cmdline | cut -c1-160)"
echo "parties alive: $(pgrep -xc atlas-party.x) atlas-party.x, $(pgrep -xc malicious-atlas) malicious"
tmp=$(mktemp)
for fd in /proc/$orch/fd/*; do
    case "$(readlink "$fd")" in
        pipe:*) timeout 0.3 cat "$fd" >> "$tmp" 2>/dev/null ;;
    esac
done
dump=/root/latagg-party-dump-$(date +%H%M%S).txt; cp "$tmp" "$dump"
echo "full copy: $dump ($(wc -l < "$dump") lines)"
echo "which party the others blame (count, party):"
grep -o 'because party [0-9]*' "$tmp" | sort | uniq -c | sort -rn | head -5
echo "everything except the knock-on errors and timing lines (count, line):"
grep -v '^\s*$' "$tmp" | grep -vE 'Connection reset by peer|stream truncated|probably because party|^\s+[A-Z][A-Za-z ()/:-]+: |Command exited with non-zero|Command being timed' \
    | sort | uniq -c | sort -rn | head -40 | cut -c1-250
rm -f "$tmp"
echo "ip_local_port_range: $(cat /proc/sys/net/ipv4/ip_local_port_range)   somaxconn: $(cat /proc/sys/net/core/somaxconn)"
p=$(pgrep -xo atlas-party.x || pgrep -fo 'party.*[.]x')
[ -n "$p" ] && echo "a live party's limits: $(grep -E 'open files|processes' /proc/$p/limits | tr -s ' ' | tr '\n' ';')"
echo "listening TCP sockets: $(ss -ltn 2>/dev/null | wc -l)   established: $(ss -tn state established 2>/dev/null | wc -l)"
echo "WSL networking mode: $(grep -iE 'networkingMode' /mnt/c/Users/*/.wslconfig 2>/dev/null | head -1)"
