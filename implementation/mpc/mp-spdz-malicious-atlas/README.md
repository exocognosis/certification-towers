# malicious-atlas-party: ATLAS with security with abort over the ML-DSA field

These files extend MP-SPDZ (tested at commit `6a2256e`) with
`malicious-atlas-party.x`. It runs the committee-signing program
`mpc/Programs/Source/mldsa65_sign_attempt.mpc` unchanged. It is secure with
abort against a malicious minority (t < n/2), honest majority.

MP-SPDZ's own malicious honest-majority protocols refuse the 23-bit ML-DSA
field at 40-bit statistical security, because their checks draw randomness
from the field itself. This protocol draws the check's randomness from
E = F_q[X]/(X^6 - 7) instead.

## How it works

- **Multiplication.** It is the semi-honest ATLAS multiplication. Against a
  malicious minority it returns x y + e, with an error e that does not depend
  on the honest inputs.
- **Recording.** Every product and inner product is recorded, including the
  squarings that make random bits. Random bits always come from squares
  (`bit_generation_threshold = 0`), because bits made from parties' inputs
  would not be checked.
- **Check before openings.** MP-SPDZ calls the protocol's `check()` before
  every opening (`SubProcessor::POpen`). The check verifies all products
  recorded since the last check:
  - a random padding product and all products, each with a random
    coefficient in E, are combined into one inner-product claim;
  - the claim is compressed level by level, with fan-in 8 and a public random
    point in E per level; the first level streams over the record and draws
    the coefficients again, so it never stores the combined vector;
  - the last product is opened and compared.
  - A false claim survives with probability at most
    (1 + 14 levels) / (q^6 - 8), about 2^-131 for 1.6 million products. The
    padding keeps the opened values uniform.
- **Openings.** Values are opened through a king, as in semi-honest ATLAS:
  t + 1 parties send their share to party 0, which sends the value to all.
  Every opened (share, value) pair is recorded (`CheckedShamirMC`). The same
  check opens one random combination of all of them, with coefficients in E,
  with full error detection (`MaliciousShamirMC`: all n shares must lie on one
  degree-t polynomial), and each party compares it with the same combination
  of the values it received. A wrong value, an inconsistent sharing, or a king
  that sends different values to different parties is caught except with
  probability about 1/q^6. MP-SPDZ runs the check right after every opening
  instruction, before the values are used. Openings inside preprocessing
  (the squares behind random bits) are verified at the next check, before
  anything that depends on them is opened.

In the signing program, the checks before the openings that matter are:
- V0: before the validity bits of the bit-decomposition masks;
- V1: before c~;
- V2: before the accept bit.

`scripts/committee_signing/dzk_model.py` is the reference model of the check,
with its own tests (`script_tests/test_committee_malicious_model.py`). The
security argument, with its assumptions and limits, is
`docs/cryptography/malicious-committee-security.md`.

## Files

| File | Content |
|---|---|
| `Protocols/MaliciousAtlas.h`, `.hpp` | The extension field, sharings over it, the product record, the protocol and the check |
| `Protocols/MaliciousAtlasShare.h` | The share type: Shamir, checked king-based openings, ATLAS preprocessing |
| `Protocols/CheckedShamirMC.h` | King-based opening that records what it opens, for the check |
| `Machines/malicious-atlas-party.cpp` | The party binary |
| `Machines/malicious-atlas-party-test.cpp` | Test build: `DZK_INJECT=party:index:amount` adds an error to one product, and `DZK_INJECT_OPEN=party:index` sends a wrong share in one opening |

## Build

Copy the files into the same paths in an MP-SPDZ checkout that builds
`atlas-party.x`, then:

```bash
make -j8 malicious-atlas-party.x malicious-atlas-party-test.x
```

Run the orchestrator with `--protocol malicious-atlas-party.x`. With
`DZK_VERBOSE=1`, party 0 logs each check.

## Limits

- **Security with abort only.** A corrupt party can stop the computation; it
  cannot change the result or learn more than the program opens.
- **Input values are not checked.** An inconsistent input sharing is caught,
  because inputs end up in products, but a party can enter a wrong value.
  The signing phases take no inputs in random mode, and dealerless key
  generation takes none. Phase `key` takes members' shares, and audit mode
  takes y from party 0; both are trusted. In the handover, the in-MPC key
  check rejects wrong dealer values.
- **Tested on one host:** signing at n = 3 to 63; dealerless key generation
  and the handover at n = 3 and 15; error injection at n = 3 and 7.
- **Prime fields only.** The machine also instantiates the protocol over
  GF(2^n); there the check refuses to run.
- **No independent review.** This code has had no outside review.
