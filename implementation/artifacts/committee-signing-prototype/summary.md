# Committee signing prototype: run summary

Each run is one ML-DSA-65 signature. It was computed inside an MP-SPDZ ATLAS
committee (semi-honest, honest majority), with all parties on one host (an
8-core Apple Silicon Mac with 16 GB). Traffic is MP-SPDZ's global data count
divided by the number of parties; wall times are not network figures.

| Run | Parties | Key setup | Mode | Attempts | Rejected | MB/party per attempt | MB/party per signature | Rounds per attempt | Peak RSS per party (MB) | Verified |
| --- | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `audit-handover-n3` | 3 | handover | audit | 1 | 0 | 32.2 | 32.7 | 3,468 | 39 | Python reference, RustCrypto `ml-dsa`, byte-identical to the FIPS 204 reference |
| `audit-n3` | 3 | dealer | audit | 9 | 8 | 32.2 | 289.6 | 3,464 | 39 | Python reference, RustCrypto `ml-dsa`, byte-identical to the FIPS 204 reference |
| `dealerless-n3` | 3 | dealerless | random | 6 | 5 | 32.6 | 196.1 | 3,479 | 39 | Python reference, RustCrypto `ml-dsa` |
| `random-n3` | 3 | dealer | random | 2 | 1 | 32.6 | 65.2 | 3,480 | 39 | Python reference, RustCrypto `ml-dsa` |
| `random-n7` | 7 | dealer | random | 7 | 6 | 43.5 | 304.7 | 3,515 | 44 | Python reference, RustCrypto `ml-dsa` |
| `dealerless-n15` | 15 | dealerless | random | 12 | 11 | 47.4 | 570.4 | 3,512 | 50 | Python reference, RustCrypto `ml-dsa` |
| `random-handover-n15` | 15 | handover | random | 2 | 1 | 47.5 | 95.7 | 3,514 | 50 | Python reference, RustCrypto `ml-dsa` |
| `random-n15` | 15 | dealer | random | 2 | 1 | 47.5 | 95.1 | 3,514 | 51 | Python reference, RustCrypto `ml-dsa` |
| `random-n31` | 31 | dealer | random | 4 | 3 | 49.2 | 197.2 | 3,511 | 62 | Python reference, RustCrypto `ml-dsa` |
| `audit-n63` | 63 | dealer | audit | 1 | 0 | 49.2 | 49.9 | 3,494 | 61 | Python reference, RustCrypto `ml-dsa`, byte-identical to the FIPS 204 reference |
| `random-n63` | 63 | dealer | random | 1 | 0 | 50.1 | 50.8 | 3,514 | 67 | Python reference, RustCrypto `ml-dsa` |

Totals: 11 signatures, 47 attempts, 36 natural rejections.

- **Audit mode.** Party 0 supplies the FIPS 204 `ExpandMask` output, and the
  orchestrator asserts that every `c~`, every accept bit and the signature equal
  the reference.
- **Random mode.** The mask is sampled inside the MPC, and no process outside
  the MPC holds it.
- **Per attempt, only `c~` and the accept bit left the MPC.** `z` and `h` left
  it only for the accepted attempt.

- **Key setup.** `dealerless`: the committee generates the key inside the MPC
  and opens only rho and t = A s1 + s2; no party ever holds s1 or s2.
  `dealer`: a trusted dealer hands additive shares of (s1, s2)
  to the members. `handover`: the dealer Shamir-shares the key to 5 dealers,
  3 of them reshare it to the committee, and the committee checks it inside
  the MPC against t = t1 * 2^d + t0 before adopting it. MB per signature
  includes the key setup.

`script_tests/test_committee_signing_prototype.py` re-verifies every committed
signature against its public key and message.

## Handover key check

Each row is one handover into the committee MPC. In a corrupt scenario one
dealer deviates, and the run ends after the check. The residual
A s1' + s2' - t is opened in full; the six range sums are opened only if it
is zero.

| Run | Parties | Scenario | Residual nonzero | Range sums opened (nonzero) | Accepted | As predicted | MB/party | Rounds |
| --- | ---: | --- | ---: | ---: | --- | --- | ---: | ---: |
| `audit-handover-n3` | 3 | honest | 0 | 6 (0) | yes | yes | 0.5 | 31 |
| `random-handover-n15` | 15 | honest | 0 | 6 (0) | yes | yes | 0.8 | 31 |
| `honest-n63` | 63 | honest | 0 | 6 (0) | yes | yes | 1.4 | 31 |
| `consistent-n15` | 15 | consistent | 0 | 6 (6) | no | yes | 0.8 | 31 |
| `offset-n15` | 15 | offset | 1,536 | 0 (0) | no | yes | 0.8 | 29 |
| `shift-n15-key1` | 15 | shift | 1 | 0 (0) | no | yes | 0.8 | 29 |
| `shift-n15-key2` | 15 | shift | 1 | 0 (0) | no | yes | 0.8 | 29 |

- **offset:** the dealer adds a uniform vector; every residual coefficient is
  nonzero, and equals the value predicted from the deviation alone.
- **shift:** the dealer moves coefficient 0 of s2 by +1, which a check with
  a secret t0 could not detect. The residual is that unit vector for both
  keys. A check with a secret t0 would have accepted the shift for one key
  and rejected it for the other, which reveals whether that coefficient of s2
  equals eta.
- **consistent:** the dealer shifts s1 and compensates in s2, so the residual
  is zero; the range sums are nonzero and the key is rejected.
