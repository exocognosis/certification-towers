#!/usr/bin/env bash
# Lists the result files on the Windows Desktop and the end of the run log. Read-only.
#   wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/wsl-results.sh?ref=proto/binary-keccak' | bash"
found=0
while IFS= read -r d; do
    found=1
    echo "folder: $d"
    ls -la "$d"
    [ -f "$d/latagg-run.log" ] && { echo "--- end of latagg-run.log:"; tail -6 "$d/latagg-run.log"; }
done < <(find /mnt/c/Users -maxdepth 4 -type d -name latagg-results 2>/dev/null)
[ "$found" = 1 ] || echo "no latagg-results folder found under /mnt/c/Users"
echo "--- tarballs inside WSL:"
ls -la /root/lattice-aggregation-desktop/results/desktop-results-*.tar.gz /root/lattice-aggregation-desktop/evidence-*.tar.gz \
       /root/lattice-aggregation-desktop-binary/results/desktop-results-*.tar.gz /root/lattice-aggregation-desktop-binary/evidence-*.tar.gz 2>&1
echo "--- running now: $(pgrep -fc 'install.sh|sweep.py|adversarial.py|custody_churn_run|collect_evidence') processes"
