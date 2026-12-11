"""Route note, premise A-hint, evidence only: for honest ML-DSA-65 keys, Pr[hint weight > omega | z and r0 checks pass]."""
import json, os, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.expanduser("~/Developer/latagg-core-v1/scripts/committee_signing"))
import mldsa65_ref as R

ATT = int(sys.argv[2])
def one(i):
    k = R.keygen_from_seed(os.urandom(32)); mu = os.urandom(64); rho = os.urandom(64)
    passed = over = 0; wmax = 0; wsum = 0; n = 0
    for a in range(ATT):
        r = R.attempt(k, mu, R.expand_mask(rho, a * R.L))
        n += 1; wsum += r["hint_weight"]; wmax = max(wmax, r["hint_weight"])
        if r["z_ok"] and r["r0_ok"]:
            passed += 1; over += r["hint_weight"] > R.OMEGA
    return passed, over, wmax, wsum / n

if __name__ == "__main__":
    keys = int(sys.argv[1])
    with Pool(os.cpu_count()) as p:
        res = p.map(one, range(keys))
    P = sum(r[0] for r in res); O = sum(r[1] for r in res)
    rates = [r[1] / r[0] for r in res if r[0]]
    print(json.dumps({"keys": keys, "attempts_per_key": ATT, "passed_z_r0": P, "omega_rejected": O,
                      "pooled_rate": O / P, "max_per_key_rate": max(rates),
                      "min_passed_per_key": min(r[0] for r in res),
                      "max_weight_any_attempt": max(r[2] for r in res),
                      "mean_weight": sum(r[3] for r in res) / keys, "omega": R.OMEGA}))
