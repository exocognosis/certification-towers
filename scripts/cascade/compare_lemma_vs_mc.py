#!/usr/bin/env python3
"""Check Lemma 1 against every Monte Carlo configuration: the proved per-coefficient
bound P[|Y[j]| > t*sigma] <= min_p (2p-1)!! r_h(p) / t^(2p) must lie above every
measured tail, and the proved excess-kurtosis bound 3*r_h(2) - 3 above every
measured kurtosis."""
import json, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from h1_bound import r_profile, double_factorial_odd, flog, P_MAX

HERE = os.path.dirname(os.path.abspath(__file__))

def lemma_tail(r, t):
    return min(math.exp(math.log(double_factorial_odd(p)) + flog(r[p]) - 2 * p * math.log(t))
               for p in range(1, P_MAX + 1))

rows, violations = [], 0
for fname in ("montecarlo_h1_results.json", "montecarlo_h1_constant.json"):
    data = json.load(open(os.path.join(HERE, fname)))
    for key, res in data["results"].items():
        fam, h = key.split("|h=")
        fan = data["meta"]["trees"][h]
        r = r_profile(list(fan))
        kurt_bound = float(3 * r[2] - 3)
        grid, counts, n = res["survival_grid"], res["survival_counts"], res["samples"]
        worst = 0.0
        for t, c in zip(grid, counts):
            if t < 2.0 or c < 5:
                continue
            emp_hi = (c + 2 * math.sqrt(c)) / n          # measured tail + 2 standard errors
            worst = max(worst, emp_hi / lemma_tail(r, t))
        ok = worst <= 1.0 and res["excess_kurtosis"] <= kurt_bound
        violations += not ok
        t45 = res["tails"]["4.5"]
        rows.append((fam, int(h), res["excess_kurtosis"], kurt_bound,
                     t45["empirical"], lemma_tail(r, 4.5), math.erfc(4.5 / math.sqrt(2)), worst, ok))

print(f"{'family':<18}{'h':>2}{'kurt meas':>11}{'kurt bound':>11}{'P>4.5s meas':>13}"
      f"{'Lemma 1':>11}{'Gaussian':>11}{'max meas/bound':>16}  ok")
for f, h, k, kb, e, lb, g, w, ok in sorted(rows):
    print(f"{f:<18}{h:>2}{k:>+11.4f}{kb:>11.4f}{e:>13.2e}{lb:>11.2e}{g:>11.2e}{w:>16.3f}  {'yes' if ok else 'NO'}")
print(f"\nviolations: {violations} (a violation would mean Lemma 1 or its code is wrong)")
