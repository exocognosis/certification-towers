#!/bin/bash
# Chain host: stop the devnet at block $1, keep its status log, wipe it to block 0 and start a
# fresh chain that runs until stopped. Fires once: exits at once if the reset already happened.
T=${1:-25000}
grep -q "fresh chain started" /root/reset.log 2>/dev/null && { echo "reset already done"; exit 0; }
while true; do
  h=$(curl -s 127.0.0.1:28800/status | python3 -c "import json,sys; print(json.load(sys.stdin)['result']['sync_info']['latest_block_height'])" 2>/dev/null)
  [ -n "$h" ] && [ "$h" -ge "$T" ] && break
  sleep 30
done
echo "$(date -u +%FT%TZ) reached $h; stopping and wiping" >> /root/reset.log
docker rm -f devnet >/dev/null
mkdir -p /root/devnet/run1 && cp /root/devnet/work/devnet-status.jsonl /root/devnet/work/devnet.json /root/devnet/run1/ 2>/dev/null
rm -rf /root/devnet/work
docker run -d --name devnet --restart unless-stopped --init --network host \
  --security-opt seccomp=/root/e2e-out/seccomp.json --security-opt no-new-privileges \
  -v /root/e2e-out/bin:/e2e/bin:ro -v /root/devnet:/root/devnet dyt-tower-e2e-build \
  python3 -I /root/devnet/devnet.py --bin /e2e/bin --work /root/devnet/work --epoch-length 5500 \
  --adapter-base 28800 --archive >/dev/null
echo "$(date -u +%FT%TZ) fresh chain started" >> /root/reset.log
