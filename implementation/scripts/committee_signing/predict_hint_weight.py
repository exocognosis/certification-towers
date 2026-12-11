"""A-hint corroboration: predicted Pr[weight > omega | r0 ok] under KLS18's uniform-lowBits heuristic,
with the hint bits independent, from the actual c*t0 of random honest keys and challenges."""
import json, os, sys
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.expanduser("~/Developer/latagg-core-v1/scripts/committee_signing"))
import mldsa65_ref as R

G2, B, OM = R.GAMMA2, R.BETA, R.OMEGA
M = 2 * (G2 - B) - 1
NC = int(sys.argv[2])

def tail(p):
    dist = np.zeros(len(p) + 1); dist[0] = 1.0
    for x in p:
        if x > 0:
            dist[1:] = dist[1:] * (1 - x) + dist[:-1] * x; dist[0] *= (1 - x)
    return dist[OM + 1:].sum(), float(np.dot(np.arange(len(dist)), dist))

def one(i):
    k = R.keygen_from_seed(os.urandom(32)); out = []
    for _ in range(NC):
        c_hat = R.ntt(R.sample_in_ball(os.urandom(R.CTILDE_BYTES)))
        a = np.array([R.centered(x) for p in k["t0"] for x in R.poly_mul(c_hat, p)])
        p = np.maximum(0, np.abs(a) - B) / M
        out.append(tail(p))
    return out

if __name__ == "__main__":
    with Pool(os.cpu_count()) as pool:
        res = pool.map(one, range(int(sys.argv[1])))
    per_key = [np.mean([t for t, _ in r]) for r in res]
    print(json.dumps({"keys": len(res), "challenges_per_key": NC,
                      "pred_pooled_rate": float(np.mean(per_key)), "pred_max_per_key": float(max(per_key)),
                      "pred_mean_weight": float(np.mean([m for r in res for _, m in r]))}))
