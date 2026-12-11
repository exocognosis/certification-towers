#!/usr/bin/env python3
"""Plan 2 Task 9 step 5 (P2-R73/R74): a long-running Dytallix devnet for the certifier gate.

DEVELOPMENT ONLY. It runs in the e2e image (`dyt-tower-e2e-build` or `dyt-tower-certifier`) with
the e2e binaries (a run_tower_e2e.py --out directory's bin/, mounted at --bin), and reuses that
script's Scenario: the fixture's four validators (P2-R74), the test committee key from the public
test seed, the configured tower epoch length. Unlike the end-to-end run it asserts nothing and
never stops on its own: every validator gets its own RPC adapter on 127.0.0.1 (so each member
reads its own validator's node), it writes devnet.json once the chain is up, and it appends the
height and the tower status to devnet-status.jsonl every --status-s seconds until SIGTERM.

    python3 -I devnet.py --bin /e2e/bin --work /tmp/devnet --epoch-length 7200

devnet.json: {"chain_id", "epoch_length", "committee_key_hex", "seed_hex",
              "adapters": {node: "http://127.0.0.1:PORT"}, "validator_address": {node: ADDR}}
"""
import argparse
import json
import pathlib
import signal
import sys
import time
import urllib.request


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--bin", type=pathlib.Path, required=True)
    ap.add_argument("--work", type=pathlib.Path, required=True)
    ap.add_argument("--epoch-length", type=int, required=True)
    ap.add_argument("--adapter-base", type=int, default=28800, help="node n's adapter listens on BASE + n")
    ap.add_argument("--status-s", type=float, default=30)
    ap.add_argument("--archive", action="store_true",
                    help="every node keeps its whole block history (block_history: archive), so members "
                         "can read validators?height=h however late they check (P2-R94); the e2e "
                         "default keeps only the 45-block evidence horizon")
    a = ap.parse_args()
    sys.path.insert(0, str(a.bin))
    import run_tower_e2e as T  # noqa: E402 - the e2e scenario, copied next to its binaries

    T.EPOCH_LENGTH = a.epoch_length
    scenario = T.Scenario(a.bin, a.work)
    stopping = []
    signal.signal(signal.SIGTERM, lambda *_: stopping.append(True))
    signal.signal(signal.SIGINT, lambda *_: stopping.append(True))
    try:
        scenario.setup()
        adapters = {}
        for n in T.VALIDATORS:
            listen = f"127.0.0.1:{a.adapter_base + n}"
            scenario.start_node(n, archive=a.archive, adapter=listen)
            adapters[n] = f"http://{listen}"
        scenario.wait_height(0, 3, 300)

        def get(n, method):
            return json.loads(urllib.request.urlopen(f"{adapters[n]}/{method}", timeout=30).read())["result"]

        info = {"chain_id": T.CHAIN, "epoch_length": a.epoch_length, "committee_key_hex": scenario.committee_key,
                "seed_hex": T.SEED_HEX, "adapters": adapters,
                "validator_address": {n: get(n, "status")["validator_info"]["address"] for n in adapters}}
        (a.work / "devnet.json").write_text(json.dumps(info, indent=1))
        T.say(f"devnet up: {json.dumps(info)}")
        with open(a.work / "devnet-status.jsonl", "a") as out:
            while not stopping:
                scenario.nodes_alive()
                row = {"time": time.time(), "heights": {n: int(get(n, "status")["sync_info"]["latest_block_height"])
                                                         for n in adapters}}
                try:
                    row["tower"] = scenario.status()
                except Exception as e:  # noqa: BLE001 - recorded, the devnet keeps running
                    row["tower_error"] = f"{type(e).__name__}: {e}"
                out.write(json.dumps(row) + "\n")
                out.flush()
                for _ in range(int(a.status_s)):
                    if stopping:
                        break
                    time.sleep(1)
    finally:
        scenario.stop_all()


if __name__ == "__main__":
    main()
