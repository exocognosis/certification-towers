# Committee signing prototype: evidence

- `runs/`: one JSON report per signature, with debug off, recorded before the
  round reduction below (phases a and b as in commit `3aaa130`). Each report holds only public data: the public key, the
  message, the per-attempt `c~` and accept bit, the signature, and MP-SPDZ's
  traffic counts. `summary.md` is generated from these reports by
  `scripts/committee_signing/summarize_runs.py`.
- `handover/`: five runs of the handover key check alone. One is an honest
  handover at n = 63, and four have a corrupt dealer at n = 15 (offset, shift
  on two keys, consistent). Each report holds the check's outcome, the number
  of nonzero residual coefficients (and, for the shift, the residual itself),
  and whether the residual matched the value predicted from the deviation
  alone. For the shift runs, the trusted dealer also records, as a test
  oracle, what a check with a secret t0 would have decided. That field is one
  bit about each test key, and is recorded only to show the difference.
  Signing runs after an honest handover are in `runs/` (`*handover*`).
- `debug-replays/`: two runs, at n = 15 and n = 63 in random mode, built with
  test-only reveals. For every attempt the orchestrator rebuilt `y = z - c*s1`
  (the trusted dealer knows `s1`) and replayed the attempt in the FIPS 204
  reference. `w`, `c~` and the accept decision matched in every attempt, and
  `y` was in range. These runs show that random-mode sampling is correct; they
  are not prototype signatures, because they reveal extra values.

- `round-reduction/`: four audit runs at n = 3 of the round reduction, with
  the same key and `rnd`, so all four make the same 13 attempts, one per step
  in the table below. Each signature is byte-identical to the FIPS 204
  reference. See "Round reduction" below.

- `malicious/`: runs of `malicious-atlas-party.x`, the protocol secure with
  abort against a malicious minority (`mpc/mp-spdz-malicious-atlas/`):
  audit signatures at n = 3, 7, 15, 31 and 63 (`audit-n*.json`), the same
  runs with the semi-honest `atlas-party.x` (`semi-honest-baseline/`),
  dealerless signatures at n = 3 and 15 (`dealerless-n*.json`), handovers at
  n = 3 and 15 (`handover/`), and error-injection runs at n = 3 and 7
  (`injection-n*.json`).
  `all-to-all-openings/` holds an n = 63 run of an earlier version that sent
  every share to every party. See "Malicious security with abort" below.

- `keccak-theta/`: audit runs at n = 3 (13 attempts, batch 100,000) with
  Keccak's theta as XOR layers and as one parity polynomial, under both
  protocols. See "Keccak theta" below.
- `batch-size/`: one-attempt audit runs at n = 3 with MP-SPDZ preprocessing
  batches of 1,000 to 1,000,000 (`-b`). See "Preprocessing batch size" below.
- `multi-host/`: malicious-protocol audit signatures with the parties on three
  separate MP-SPDZ installations (n = 3 and n = 7), through the orchestrator's
  `--hosts`. See "Several hosts" below.

## Keccak theta

Theta makes each state bit the parity of 11 bits. As XOR layers over Z_q,
that takes 5 multiplication rounds. Their sum is local, though, and one
degree-11 parity polynomial (Paterson-Stockmeyer) gives the parity in 4
rounds, with 6 products per bit instead of 2. A Keccak round takes 6 rounds
instead of 7. The parity theta is the default; `--theta xor` (program
argument `xor`) selects the XOR layers.

Per attempt at n = 3, with the same 13 attempts and byte-identical
signatures:

| Protocol | XOR theta, rounds / MB | Parity theta, rounds / MB |
|---|---|---|
| Semi-honest | 2,626 / 34.19 | 2,312 / 45.73 (-12.0% / +33.8%) |
| Malicious | 2,771 / 36.25 | 2,460 / 47.78 (-11.2% / +31.8%) |

Peak memory per party rises from 164 to 204 MB with the malicious protocol.
The parity theta is the default because rounds cost more than traffic at
any realistic network delay. At one round per one-way delay of 25 to 150 ms,
311 fewer rounds save 8 to 47 s per attempt, and 11.5 MB more takes about
1 s at 100 Mbit/s. A phase-a compile needs about 4 GB of memory with either
theta.

One malicious parity run failed: party 0 ended with a segmentation fault
after it had finished phase b of attempt 1, with every check passed and its
output printed. The repeat ran all 13 attempts. With the one start-up
failure in the multi-host runs, this is an open reliability issue of
unknown cause.

## Preprocessing batch size

The orchestrator now passes `-b 100000` to the parties. MP-SPDZ makes
randomness for multiplications (ATLAS's double sharings) and random bits in
batches, and each batch costs rounds. At its own default of 10,000, those
rounds were part of every attempt. Per attempt at n = 3 (one attempt,
`rnd` 03...03):

| Batch | Semi-honest rounds / MB | Malicious rounds / MB |
|---|---|---|
| 1,000 | 9,140 / 33.83 | – |
| 10,000 (MP-SPDZ default) | 3,220 / 33.98 | 3,392 / 35.03 |
| **100,000 (orchestrator default)** | **2,630 / 34.21** | **2,778 / 36.27** |
| 1,000,000 | 2,571 / 33.82 | 2,717 / 43.71 |

At 100,000 an attempt takes 18% fewer rounds, for under 4% more traffic. That
is close to the floor of 2 counted rounds per compile-time round. The
malicious check uses its own ATLAS instance with batches of 2,000, so its
randomness does not grow with `-b`. An excess that does grow with `-b`
remains at 1,000,000 and is not explained. The earlier tables in this README
were measured at the default of 10,000.

## Several hosts

`run_committee_signing.py --hosts FILE` places each party on a host; see
`scripts/committee_signing/hosts.py` and `hosts.example.json`. The
orchestrator:
- compiles once and copies the bytecode, certificates and public inputs to
  every host;
- writes each party's private inputs on its own host;
- starts each party there (over ssh, or as a local directory);
- scrubs the inputs and persistence files afterwards.

Tested here with three MP-SPDZ directories on this machine, so not over ssh
or a real network. n = 3 (one party per host) and n = 7 (3, 2 and 2) signed
byte-identically to FIPS 204. At n = 3 the run took the same rounds and
traffic as on one host. One earlier n = 7 attempt failed at start-up with
one party terminating abnormally; the repeat succeeded, and the cause is
unknown.

## Malicious security with abort

`malicious-atlas-party.x` keeps ATLAS's multiplication and openings. It adds
two checks, which MP-SPDZ runs before and after every opening instruction:

- **Products.** A distributed zero-knowledge proof of every product since the
  last check, with challenges in F_q[X]/(X^6 - 7).
- **Openings.** One random combination of all values opened since the last
  check, opened with full error detection.

All runs are on one host, in audit mode, and every signature is
byte-identical to the FIPS 204 reference. The n = 3 runs make 13 attempts
(`rnd` 22...22). The others use `rnd` 03...03, for which FIPS 204 accepts the
first attempt. Per party and per attempt:

| n | Rounds, semi-honest / malicious | MB, semi-honest / malicious | Wall time on this host |
|---|---|---|---|
| 3 | 3,216 / 3,379 (+5.0%) | 33.96 / 35.09 (+3.3%) | 1.5 / 12.5 s |
| 7 | 3,250 / 3,384 (+4.1%) | 45.07 / 45.27 (+0.4%) | 5.4 / 15.6 s |
| 15 | 3,250 / 3,384 (+4.1%) | 49.15 / 49.40 (+0.5%) | 16.8 / 36.6 s |
| 31 | 3,248 / 3,384 (+4.2%) | 50.97 / 51.33 (+0.7%) | 60 / 104 s |
| 63 | 3,248 / 3,384 (+4.2%) | 51.86 / 52.34 (+0.9%) | 340 / 398 s |

Per attempt the committee runs five product checks:
- before the validity bits of the bit-decomposition masks in each phase
  (113,600 and 322,064 products);
- before `c~` (1,452,480);
- before the accept bit (1,209,344, then 381).

The earlier version opened every value by sending every share to every party.
That made it 2.5 times as expensive in traffic at n = 63 (130.67 MB against
51.86 MB, `all-to-all-openings/`), so openings now go through the king and
are verified in batches. Peak memory is about 150 MB per party, against
40-60 MB semi-honest; at n = 63 this host compressed memory, so its readings
there are unreliable.

Error injection (`scripts/committee_signing/malicious_injection.py`, test
build `malicious-atlas-party-test.x`, party 1 deviates, batch size 100,000,
parity theta).
The harness first measures, in an honest run, how many products each check
covers, and places each error relative to those counts. In every run the
honest parties aborted before the value the check protects was opened:

| Deviation | Aborted | Detected by |
|---|---|---|
| Error in a squaring that makes a random bit | before the mask validity bits | product check, or the bit generation's own square root when r^2 + e is not a square |
| Error in the comparison that makes a validity bit | before the mask validity bits | product check |
| Wrong share in the first opening | before the mask validity bits | opening check (the deviating party's share of the combination was inconsistent; a party that hid this would fail the value comparison), or the bit generation's square root, because the first opening is the squares behind random bits |
| Error in a HighBits adder | before `c~` | product check |
| Error in SHAKE256 | before `c~` | product check |
| Error in a phase-b product | before the accept bit | product check |
| Error in a product of dealerless key generation | before anything is opened, so before t | product check |
| Error in a product of the handover's range check | before the range sums (the residual, linear in the inputs, is opened earlier by design) | product check |

The other phases also run on this protocol:
- Dealerless key generation (phases `coin` and `keygen`) signed at n = 3 and
  15, after 8 and 21 attempts in random mode.
- An honest handover was accepted at n = 3 and 15, and the audit signature
  after it is byte-identical to FIPS 204.
- The corrupt-dealer handovers (offset at n = 3 and 15; shift and consistent
  at n = 15) were rejected, each with the residual predicted from the
  deviation.

Limits:
- A party can still enter a wrong value as an input: its share in phase `key`,
  or audit-mode `y`. In the handover, the key check rejects wrong values from
  dealers. An inconsistent input sharing is caught, because inputs end up in
  products.
- Injection covers one deviating party at n = 3 and 7, with one deviation
  each; it shows the checks fire, not that they catch every attack. The
  argument that they catch every deviation, with its assumptions, is
  `docs/cryptography/malicious-committee-security.md`.
- No outside review.

## Round reduction

Two changes, measured by MP-SPDZ per party and per attempt:

1. The HighBits adders were ripple-carry: 45 compile-time rounds. They are now
   carry-lookahead adders (a Sklansky parallel-prefix network): 14 rounds.
   LowBits is no longer computed where only HighBits is read (`after`).
2. Phase b decomposed z, v, v2 and the two counts in four bit decompositions,
   whose loops split their rounds into separate blocks. It now uses one for
   z, v and v2 and one for the counts, with the random masks for both drawn
   in one rejection-sampling step (`phase-b-merged`). Phase b compiles to 60
   rounds instead of 125.

| Program (file) | Phase a rounds / MB | Phase b rounds / MB | Attempt rounds / MB |
|---|---|---|---|
| Before (`before`) | 2,793 / 16.45 | 671 / 15.73 | 3,464 / 32.18 |
| Log-depth adders only (`adders-only`) | 2,763 / 17.35 | 601 / 17.56 | 3,364 / 34.91 |
| Adders, no unused LowBits (`after`) | 2,755 / 16.94 | 593 / 17.15 | 3,348 / 34.08 |
| Merged phase-b decompositions (`phase-b-merged`) | 2,755 / 16.94 | 461 / 17.02 | 3,216 / 33.96 |

Together they save 248 rounds per attempt (7.2%) and send 1.8 MB more per
party (5.5%). SHAKE256 is most of phase a (1,182 of its 1,213 compile-time
rounds), so these changes could not save more there. The runs used
the test seed `11...11` (32 bytes) and `rnd` `22...22`, with message
`checkpoint 1`.

## Runs not in `runs/`

- **An earlier n = 3 audit run.** It used the non-vectorized decomposition
  (74,000 rounds per attempt) and produced the same signature as
  `runs/audit-n3.json`.
- **One n = 15 run failed.** In phase b of the first attempt, one party
  aborted (signal 6) and the others timed out. It did not recur in the n = 15
  debug run or in the n = 15 rerun (`runs/random-n15.json`), and the cause is
  unknown. Treat it as an open reliability issue at about 1 in 14 runs.
- **One n = 63 random run was stopped.** It was stopped by hand after 14
  consecutive natural rejections, which a correct implementation produces with
  probability about 5% (acceptance per attempt is about 0.196). The n = 63
  debug replay then confirmed that random-mode attempts are computed exactly,
  and a fresh run (`runs/random-n63.json`) signed on its first attempt.

## Environment

- MP-SPDZ at commit `6a2256e`, using `atlas-party.x` (semi-honest, honest majority).
- Programs compiled with `compile.py -M -P 8380417`.
- Handover traffic grows with n (0.5 MB per party at n = 3, 1.4 MB at n = 63)
  because MP-SPDZ's input step, which stands in for the dealers' sub-shares,
  sends each input to every member. The check itself is a fixed 31 rounds.
- All parties on one Apple Silicon Mac: 8 cores, 16 GB, loopback TCP with TLS.
- Only the traffic figures carry over to a real deployment. Wall times reflect
  up to 63 processes, with a thread per peer, sharing 8 cores.
