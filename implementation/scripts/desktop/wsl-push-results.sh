#!/usr/bin/env bash
# Collects the run's result files (tarballs and log) and pushes them to a results-only branch
# of the private repository, using the GitHub login already set up in WSL (run before logout).
#   wsl -d Ubuntu-24.04 -u root -- bash -c "gh api -H 'Accept: application/vnd.github.raw' 'repos/exocognosis/lattice-aggregation/contents/scripts/desktop/wsl-push-results.sh?ref=proto/binary-keccak' | bash"
set -euo pipefail
BRANCH="results/andrew-desktop-$(date +%Y-%m-%d)"
REPO="https://github.com/exocognosis/lattice-aggregation.git"
work=/root/latagg-results-push
rm -rf "$work"; mkdir -p "$work/files"

src=$(find /mnt/c/Users -maxdepth 4 -type d -name latagg-results 2>/dev/null | head -1 || true)
echo "Windows folder: ${src:-none}"
copy() { [ -f "$1" ] && cp "$1" "$work/files/" && echo "  + $(basename "$1")"; return 0; }
for f in /root/lattice-aggregation-desktop/results/desktop-results-*.tar.gz \
         /root/lattice-aggregation-desktop/evidence-*.tar.gz \
         /root/lattice-aggregation-desktop-binary/results/desktop-results-*.tar.gz \
         /root/lattice-aggregation-desktop-binary/evidence-*.tar.gz; do
    copy "$f"
done
[ -n "$src" ] && copy "$src/latagg-run.log"
[ -n "$src" ] && [ -f "$src/live/watchdog-events.txt" ] && copy "$src/live/watchdog-events.txt"
n=$(ls "$work/files" | wc -l)
[ "$n" -gt 0 ] || { echo "no result files found"; exit 1; }

cd "$work/files"
sha256sum ./* > SHA256SUMS
cat > README.md <<EOF
# Desktop run results, $(date +%Y-%m-%d)

Raw results of the committee-signing scaling run on the collaborator's desktop
(AMD Threadripper PRO 5975WX, 64 threads, 169 GB, Ubuntu 24.04 on WSL2).
Internal, unreviewed.

- desktop-results-*.tar.gz: baseline sweep (commit 00f73e4), n = 63..255, both protocols
- desktop-results-binary-*.tar.gz: binary-SHAKE256 sweep (commit 13a991a)
- evidence-*.tar.gz: build provenance, signature re-verification, SHA-256 checksums
- latagg-run.log: the run's log
- SHA256SUMS: checksums of the files in this commit
EOF
cd "$work"
git init -q -b "$BRANCH"
git -C "$work" config user.name "Rick Glenn"
git -C "$work" config user.email "${LATAGG_GIT_EMAIL:?set LATAGG_GIT_EMAIL}"
mkdir -p results && mv files "results/$(echo "$BRANCH" | sed 's|results/||')"
git add -A
git commit -q -F - <<EOF
Desktop run results: baseline n = 63..255, binary-SHAKE256 pass, evidence packages

Raw tarballs and log from the collaborator's desktop (Threadripper PRO 5975WX, WSL2).
Internal, unreviewed.
EOF
gh auth setup-git >/dev/null 2>&1 || true
git push -q "$REPO" "HEAD:refs/heads/$BRANCH"
echo "pushed $n files to branch $BRANCH:"
git ls-tree -r --name-only HEAD
echo "commit $(git rev-parse HEAD)"
