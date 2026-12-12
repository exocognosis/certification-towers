# Local multi-epoch runs, 2026-12-11

One machine (Apple silicon Mac, 16 GB; Docker given 12 GiB for the S = 1 runs and 14 GiB plus 8 GiB swap for the S = 2 runs), no WAN. The S = 2 runs ran on 2026-12-12 UTC. These runs are **not comparable to gate4 or gate48** and change no number in either paper. They answer three questions: does a from-scratch public harness reproduce a multi-epoch run, does member-side κ_max hold on a live chain, and what drives certificate latency.

## Setup

| | |
|---|---|
| Chain | Dytallix devnet, 4 validators, public commit `6886eb8` (`DytallixHQ/dytallix`, branch `towers/public-hooks`), `dytallix` finality |
| Harness | `integrations/dytallix/harness/local_run.py` at `a03a4ee` |
| Committee | 4 member daemons, 12 seats (15 requested, floor-rounded over 4 equal validators), n = 2t+1 |
| MPC | MP-SPDZ with the repository patches, including `pq-tls.patch` (TLS 1.3, X25519MLKEM768, ML-DSA-65 certificates). The gate4 and gate48 runs predate that patch and used classical TLS |
| Attempts per window | S = 1, except `s2-*`. At 12 GiB the S = 2 and S = 4 phase-a compiles were killed (S = 2 at 11.3 GB). At 14 GiB S = 2 compiles (peak 13.6 GB, 4 minutes); S = 4 was not tried. gate4 used S = 4 |
| Timing | epoch 720 blocks, window 60 blocks (about 80 s at the measured 1.32 to 1.35 s per block), max attempts 64, phase timeout 3,600 s |
| κ_max | Member-side, on. Configs carry no `kappa_max`, so members use `DEFAULT_KAPPA_MAX` = 512 and `a_max` = 2^40. At 64 attempts per epoch 512 is never reached: enforced, not binding. `head-kappa4` sets 4 to show it binding |

**Code under test.**

- `base-*`: members at `core/v1` behaviour. Tree: `a03a4ee` with `scripts/committee_signing/tower_certifier.py` and `members_dev.py` taken from `5305a46`. `tower_certifier.py`, `member.py`, `members.py` and `share_vault.py` are byte-identical to `e573a79`. The run records name the local commit `88fd65d` for this tree; it is not published.
- `dl-*`: `a03a4ee` with the opt-in `window_deadline` (each phase ends at its window's end) **and** start slack 30 blocks instead of 6. Two settings changed at once; these runs cannot separate them.
- `head-kappa4`: `a03a4ee` without the deadline, `--kappa-max 4`. Valid as a `core/v1` member test because the member files above are byte-identical to `e573a79`.

## Results

Latency of boundary h: first status row with certified height ≥ h minus first row with chain height ≥ h (`scripts/gate/gate_verdict.py`, unchanged). Boundary 720 is warm-up: it includes the dealerless keygen (about 11 to 15 minutes) and the key rotation, so it is not a signing latency.

"Signed" lists the heights the chain actually recorded. A boundary missing from it was covered by a later certificate, which `gate_verdict.py` counts as certified.

| Run | Fault | Signed heights | Latency per boundary, s (720 is warm-up) |
|---|---|---|---|
| base-clean | none | 1440, 2160, 2880, 3600 | 1228 · 277, 281, 770, 277 |
| dl-clean | none | 1440, 2880, 3600 | 986 · 35, 1408, 442, 437 |
| base-late | member 1 paused 20 s at each boundary | 720, 1440, 2160, 2880, 3600 | 669 · 759, 684, 116, 689 |
| dl-late | same | 720, 1440, 2160, 2880, 4320 | 599 · 121, 605, 282, 1092, 121 |
| base-offline | member 1 paused 300 s in epoch 3 | 1440, 2160, 2880, 3600 | 1196 · 222, 822, 211, 51 |
| dl-offline | same | 720, 1440, 2160, 2880, 3600 | 840 · 212, 754, 201, 196 |
| head-kappa4 | κ_max = 4 | 720, 1440, 3600 | 589 · 35, 1943, 992, 35 |

Per-run files: `run.json` (parameters, commits, injected faults), `verdict.json`, `devnet-status.jsonl` (chain status every 5 s) and each member's `*.attempts.jsonl` (attempt decisions and timings; no key material). `summary.json` is `local_summary.py` over all of them. Member state directories hold key shares and are not exported.

## What the runs show

1. **The public harness reproduces a multi-epoch run from scratch.** Every valid run kept the chain certified through 4 to 5 boundaries after warm-up, with no boundary left uncovered.
2. **Latency here is set by rejection sampling, not by scheduling.** About one attempt in five or six is accepted. With one attempt per 80 s window, latency follows the window index of the first accepted attempt: accepted in window 3, about 280 s; in window 9, about 770 s. The faults are second order.
3. **The hour-long block hypothesis is refuted for this code.** The earlier hypothesis was that on-time members block in phase a for up to the 3,600 s phase timeout when a member is late, losing several windows. Across all valid runs no on-time member's phase lasted longer than 70.7 s: with a party absent, MP-SPDZ fails within about 60 to 70 s. (The paused member's own log shows one 304.8 s phase in `base-offline`; its clock ran while it was stopped.) A late member cost the baseline one window per epoch (`missed_window`), not several. This data does not explain the gate4 tail (p95 4,263 s); that remains unexplained.
4. **The window deadline removed the missed windows** (0 and 1 versus 3 and 8 in the late and offline pairs). At five boundaries per run the latency differences between `base-*` and `dl-*` are within noise. No latency improvement is claimed.
5. **Member κ_max binds when set low.** In `head-kappa4` all members refused attempts 5 onward for boundaries 2160 and 2880 (`attempt cap for this mu: 4 + 1 > 4 (kappa_max)`, 64 refusals in total). Neither boundary was signed; the certificate for 3600 covered both. `gate_verdict.py` reports 0 skipped because it counts coverage, which is why the signed heights are listed.
6. **A member that stays offline blocks signing.** The MPC needs all n parties connected and gives no guaranteed output. A 300 s pause was absorbed because it ended; a member that does not return stops every attempt until handover or reshare replaces it. These runs did not exercise handover.

## Two attempts per window (S = 2)

Same chain and settings as `base-clean` (no window deadline, slack 6, no fault), code at `eaa5323` (member files unchanged since `a03a4ee`), with `--parallel 2`. Keygen took 29 to 31 minutes (three larger programs to compile), so boundaries 720 and 1440 are both warm-up.

| Run | Window | Signed heights | Latency per boundary, s (720 and 1440 are warm-up) |
|---|---|---|---|
| s2-clean | 60 blocks | 2160, 2880, 3600 | 2127, 1154 · 181, 600, 80 |
| s2-long | 70 blocks (about 94 s) | 2160 to 6480, all 7 | 2303, 1333 · 373, 272, 662, 473, 70, 70, 287 |

- One S = 2 attempt took about 74 s on this machine (phase a median 46 s, phase b 28 s), against about 33 s for S = 1. In `s2-clean` that exceeded the 60-block window (about 81 s) by a little; `s2-long` uses 70 blocks so an attempt fits.
- Per-window acceptance rose as expected: 7 of 25 windows in `s2-long` (0.28), against about 0.17 at S = 1 across the valid S = 1 runs.
- Latency did not improve. `s2-long` median after warm-up is 287 s at n = 7 (range 70 to 662), against 279 s at n = 4 for `base-clean` (range 277 to 770): the same within noise. On one machine the two attempts share the same cores, so a window that is twice as likely to succeed is also more than twice as long. The fastest S = 2 certificate is about 70 s (one window); S = 1 reached 35 s.

## Excluded runs

- `dl-clean-slept`: the first `dl-clean`. The Mac entered clamshell sleep at 03:21 local time during the run; block time rose from 1.33 s to 3.83 and 5.15 s in epochs 3 and 4, and one phase a lasted 1,853 s. Kept here for the record, not used above. `dl-clean` is the rerun with the lid open.
- `base-kappa4` (not exported): failed at setup. `members_dev.py` at `5305a46` has no `--kappa-max` argument, so no member ran. Its verdict ("0 certified") does not describe κ_max. Replaced by `head-kappa4`.

## Not established

- Seconds-scale latency. On one machine more attempts per window do not help: S = 2 raised acceptance per window but lengthened the window by more. Shorter latency needs more compute per attempt, that is several hosts so parallel attempts do not share cores. Not tested here.
- Anything about WAN latency, more than 4 validators, or 60 seats.
- Statistical claims: 3 to 7 boundaries per run is too few for a p95.

## Reproduce

```bash
python3 integrations/dytallix/harness/local_run.py --out RUN --seats 15 --parallel 1 \
  --epoch-length 720 --attempt-blocks 60 --max-attempts 64 --phase-timeout 3600 \
  --attempt-start-slack 6 --epochs 4 --hours 3 [--late 1:20 | --offline 1:3:300 | --kappa-max 4]
# window-deadline runs: --attempt-start-slack 30 --window-deadline
python3 integrations/dytallix/harness/local_summary.py RUN --markdown
```

The first run clones the chain and builds two images; the committee image alone took about 8 minutes here. Keep the host awake for the whole run.
