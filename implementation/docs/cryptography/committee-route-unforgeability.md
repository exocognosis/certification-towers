# Threshold Unforgeability of the Committee Route

Status: internal proof note. Date: 2026-10-17; revised 2026-12-09 (scope
under the coordinator binding and the member daemons, Section 3.1; G4d and
the reactive composition proved; a QROM statement, Section 4.1). Review class: internal
automated analysis (see [`../reviews/README.md`](../reviews/README.md)). It has
not had independent external cryptographic review. It changes no criterion,
blocker or register entry.

Scope: the **committee route** of the whitepaper (`sec:committee`).

**Scope (revised 2026-12-09).** The 2026-10-17 text covered only corruption
sets with party 0 ∉ C. At that time the orchestrator read every opened value
from party 0, and nothing bound phase b's public inputs or limited a mask to
one phase b. The coordinator binding, integrated at `6eb3a26`, makes P10(a)
to (c) consequences of the MPC theorem, so the restriction is lifted
(Section 3.1). Theorem CR now covers every C with |C| ≤ t, under P1 to P15
with P10 reduced to P10′.
- **The prototype orchestrator** remains trusted for P10′: it runs the honest
  members' code, derives every member's μ (P11), compiles `a_hat` from the
  opened ρ (P9), and assembles σ. Since `58c8dfd` it no longer has to order
  phase b after a completed phase a (Section 3.1).
- **The member daemons of `core/v1`** take each of those duties
  member-side (Section 3.1).

"ε_classify closed" below means closed under P1 to P15. The whole
FIPS 204 signing algorithm runs inside the honest-majority MPC
`mldsa65_sign_attempt.mpc` under `malicious-atlas-party.x`, with dealerless key
generation (`coin`, then `keygen`). This note does **not** cover Profile P1;
see [Not covered](#8-not-covered).

The note closes the residual `ε_classify` of the whitepaper's Epsilon
Residual Ledger (`eq:ledger`, `tab:ledger`) for this route. It does so by
stating the route's own ledger (Theorem CR below), proving it by hybrids, and
giving a classifier that is total and disjoint by construction. The ledger's
first term changes: the base assumption is **not** FIPS 204 EUF-CMA as a
black box (Section 2).

Labels:
- **[proved]** has a complete argument here, or in the cited note; still
  internal and unreviewed;
- **[argued]** has an argument that adapts a proved result or follows a
  standard pattern, but is not written out at the level of a full proof;
- **[assumed]** is a premise or a hardness assumption;
- **[tested]** rests on runs and tests only;
- **[open]** is not established.

## 1. Notation and conventions

- **Committee.** There are n = 2t + 1 members. The adversary corrupts a set C
  with |C| ≤ t, statically, before `coin` runs. Here `t` is the integer
  corruption bound of `malicious-committee-security.md`. The public vector is
  written **t** = A·s1 + s2, and (t1, t0) = Power2Round(**t**).
- **ML-DSA-65.** q = 8380417, (k, ℓ) = (6, 5), η = 4, τ = 49, β = 196,
  γ1 = 2^19, γ2 = (q − 1)/32 = 261888, ω = 55, d = 13, |c~| = 48 bytes.
  B = (−γ1, γ1]^{256ℓ} is the mask box, B′ = (−(γ1 − β), γ1 − β)^{256ℓ} is
  the accepted box, and H is SHAKE256.
- **Messages.** The route signs pure ML-DSA with an empty context (the
  orchestrator's `message_representative`): μ = H(tr ‖ 0x00 ‖ 0x00 ‖ M, 64),
  with tr = H(pkEncode(ρ, t1), 64). A "message" below is M, which fixes
  M′ = 0x00 ‖ 0x00 ‖ M.
- **Program configuration.** The note fixes `S = 1` (sequential attempts),
  `mode = random`, `debug = 0`, and the parity θ or the XOR θ. Phases are
  compiled with `-P 8380417`.
- **Counts.**
  - q_H: the adversary's queries to H.
  - q_S: signing sessions, every retry counted as its own oracle query.
  - A_tot: phase-a runs (attempts) over the whole game.
  - A_all: A_tot plus the attempts that the base signer runs internally
    (Section 5, G5). If the counts are random, read each bound as its
    expectation.
  - R_set: the number of (`coin`, `keygen`) runs whose outcome could become
    the final key.
- **H∞.** H∞ = 256·log2(2γ1/(2γ2 + 1)) ≈ 256.4 is the commitment min-entropy
  of custody-trees `lem:minent`.

## 2. The base assumption, and why it is not FIPS 204 EUF-CMA

### 2.1 Why t0 is public on this route

1. **Signing.** Phase b computes the hint as
   h = MakeHint(−c·t0, w − c·s2 + c·t0). The orchestrator computes c·t0 in the
   clear and feeds it to phase b as a public input
   (`run_committee_signing.py`, `sign_message`; program phase `b`,
   `ct0 = read_public_vector`).
2. **Key generation.** `keygen` opens all of **t** = A·s1 + s2, and the
   orchestrator computes (t1, t0) from it (`public_key_from_t`). So t0 is
   public from the moment the key exists.
3. **Handover.** The in-MPC key check needs all of **t**. With t0 secret, the
   dealers could shift s2 and t0 together, and each failed handover would open
   a predicate on s2 (custody-trees, "Why t0 is public", and the footnote
   recording the corrected 29 September draft). The handover is not covered
   here, but it fixes the design choice.
4. **The proof.** The simulator for rejected attempts needs t0. The accept bit
   depends on c·t0 through the hint weight. For ML-DSA-65,
   ‖c·t0‖∞ ≤ τ·2^{d−1} = 49·4096 = 200704 < γ2, so the check ‖c·t0‖∞ < γ2
   always passes, and t0 enters the accept bit **only** through wt(h) ≤ ω
   (custody-trees, "Why the simulator needs t0").

Point 4 holds whether or not t0 is published, so keeping t0 secret-shared
(c·t0 is linear and could be computed on shares) would not remove the
problem. A rejected attempt's accept bit is a randomized function of
(A, **t**, c) (custody-trees `lem:shift`). Simulating it from (ρ, t1) alone
is **[open]** (custody-trees `rem:boundary`).

### 2.2 The base game EUF-CMA^{+t0}

**Definition (EUF-CMA^{+t0} for hedged ML-DSA-65, classical ROM).** The game
runs as follows.
- The challenger runs FIPS 204 `ML-DSA.KeyGen`. It gives the adversary
  pk = (ρ, t1) **and t0**.
- On query M it returns `ML-DSA.Sign(sk, M, ctx = ε)` in the **hedged**
  variant, with fresh rnd ← {0,1}^256 per query.
- H (SHAKE256) and the ExpandS/ExpandMask uses of H are modelled as one random
  oracle, shared by the challenger and the adversary.
- The adversary wins with (M*, σ*) if `ML-DSA.Verify(pk, M*, σ*) = 1` for the
  standard pk = (ρ, t1) and M* was never queried.

Write Adv^{EUF-CMA+t0}_{ML-DSA-65}(B) for B's winning probability.

The deterministic variant (rnd = 0) is excluded. The ideal committee gives
fresh signatures on repeated queries, and a deterministic oracle would not
(Section 5, G5).

### 2.3 What is known about EUF-CMA^{+t0}

- **It implies standard EUF-CMA.** An EUF-CMA^{+t0} adversary may ignore t0,
  so EUF-CMA^{+t0} is at least as strong an assumption as FIPS 204 EUF-CMA.
  **[proved]** (trivial)
- **The converse is not known.** No black-box reduction from EUF-CMA^{+t0} to
  FIPS 204 EUF-CMA is known to us. **[open]**
- **The ML-DSA proofs give the adversary all of t.** The custody-trees paper
  (`rem:boundary`, `thm:comp`, `H6`) reads ML-DSA's security proofs
  [KLS18, Barbosa et al. 2023, Devevey et al. 2023] as follows. They simulate
  signing without the key, replace (A, **t**) by uniform under MLWE, and bound
  forgeries by SelfTargetMSIS. Their MLWE step already hands the adversary all
  of **t**. If so, their bounds apply to EUF-CMA^{+t0} unchanged.
  **[proved]** (cited): Barbosa et al.'s Lemma 6 moves Dilithium to a
  variant whose public key is (A, t), checked against ePrint 2023/246
  (2026-12-10). An EUF-CMA^{+t0} adversary is an adversary against that
  variant.

  **O1, checked against primary sources (2026-12-09).**
  - **Barbosa et al., CRYPTO 2023** (open copy, CWI repository 33405). This is
    the fixed proof for compressed Dilithium. Section 6 proves EF-CMA of the
    specification's template scheme with public-key compression (their Fig. 5:
    pk = (A, t1), sk holds t0). The text says the proofs assume the adversary
    knows all of t, which the HVZK simulator in the CMA-to-NMA step needs. The
    proof's first step moves to "Simplified Dilithium" with pk = (A, t) (their
    Lemma 6). The bound is their Theorem 4: classical adversaries, ROM, from
    MLWE and SelfTargetMSIS, machine-checked in EasyCrypt. They also state a
    QROM loss from their Theorem 2.
  - **CRYSTALS-Dilithium round-3 specification (2021-02-08).** Appendix B
    says security does not rely on t0 being secret, and takes the public key
    to be t. Its Section 6.2 bound is KLS18's. Both 2023 papers found a gap in
    KLS18's CMA-to-NMA step, so that bound is **pre-fix** and this note does
    not rest on it.
  - **Devevey et al., CRYPTO 2023** (local copy,
    `lit/qrom-check-2026-11-22/devevey23/`). Their relation is
    R = {((A, A·S), S)}, so the instance is the full product. But they treat
    Lyubashevsky's scheme without compression, so they do not give the fixed
    bound for compressed ML-DSA.
  - **KLS18, re-read (2026-12-10)** (EUROCRYPT 2018, the UvA repository copy
    of the published version, extracted locally). In its Section 4 the
    identification scheme's public key is (ρ, t1, t0), and the text says the
    security proofs assume the adversary knows t0, although the verifier does
    not need it. A footnote adds that the ‖c·t0‖∞ < γ2 check does not affect
    security for the same reason. Its UF-NMA ⇒ UF-CMA step (Theorem 3.2)
    simulates only the accepted transcript (no-abort HVZK) and patches H only
    at the accepted commitment. That is the step both 2023 papers found
    incomplete, so a bound obtained through it, including the round-3
    specification's §6.2 bound, is **pre-fix**. KLS18 confirms the t0 reading
    directly. It does not supply the fixed bound.

  **O1, the step from the template to FIPS 204 (2026-12-10).** Barbosa et
  al.'s Fig. 5 template differs from hedged pure ML-DSA-65 (FIPS 204,
  Algorithms 1, 2, 7, 8) in the ways below. Each hop is in the classical ROM,
  with SHAKE128 and SHAKE256 modelled as random oracles. The uses of SHAKE256
  are told apart by input length or by a secret 64-byte prefix, so any
  cross-use collision costs at most (q_H + A_all)²·2^-512.

  | Hop | Template (Fig. 5) | FIPS 204 | Argument | Loss | Status |
  |---|---|---|---|---|---|
  | F1 key | A uniform, (s1, s2) uniform in S_η, pk = (A, t1) | A = ExpandA(ρ) in the NTT domain, (s1, s2) = ExpandS(ρ′), pk = pkEncode(ρ, t1) | ExpandA's rejection sampling gives each entry of Â uniform mod q, and the NTT is a bijection, so A is uniform. ExpandS's rejection gives coefficients uniform on [−η, η]. ρ and ρ′ come from H(ξ ‖ k ‖ l) with ξ fresh. The same hop is G2→G3 above. | q_H·2^-512 (ρ′ guessed) | [proved] (classical ROM) |
  | F2 message | c = H(w1, m) | μ = H(tr ‖ M′, 64), tr = H(pk, 64), M′ = 0 ‖ \|ctx\| ‖ ctx ‖ M | Take the template's message m := M′. M′ is injective in (ctx, M), so a fresh (ctx, M) is a fresh m. μ is a function of m unless two μ collide. | (q_H + q_S)²·2^-513 | [proved] |
  | F3 challenge | H outputs c ∈ B_τ | c~ = H(μ ‖ w1Encode(w1), 48 bytes), c = SampleInBall(c~) | Define G(w1, m) := SampleInBall(c~). SampleInBall turns a uniform stream into a uniform element of B_τ (an inside-out Fisher–Yates with uniform signs), and its stream is SHAKE256 on the 48-byte c~. So G is a random oracle into B_τ unless two queries share a c~. SelfTargetMSIS is then read for this G, as the specification does. | (q_H + A_all)²·2^-385 | [proved] (ROM) |
  | F4 masks | y fresh and uniform per attempt | y = ExpandMask(ρ″, κ), ρ″ = H(K ‖ rnd ‖ μ), κ += ℓ | ExpandMask unpacks 20 bits per coefficient as γ1 − b, which is uniform on (−γ1, γ1]. Its inputs are distinct within a call until the 16-bit counter wraps after 13107 attempts (A-wrap), and fresh across calls unless rnd repeats under one μ or K is queried (G5). | ε_hedge (incl. p_wrap) | [proved], given A-wrap |
  | F5 mask range | y ∈ S_{γ1−1} = [−(γ1−1), γ1−1] | y ∈ S̃_{γ1} = (−γ1, γ1] | See below | p′ in place of p; ε and its Appendix A bound unchanged | [proved, internal] |
  | F6 verification | ‖z‖∞ < γ1 − β and c = H(UseHint(h, Az − c·t1·2^d), m); any h | the same with c~ in place of c. sigDecode refuses malformed hints (more than ω ones, unsorted, nonzero padding). | A FIPS-valid (c~, z, h) gives a template-valid (SampleInBall(c~), z, h) under G, so the FIPS accepting set is a subset of the template's. A fresh FIPS forgery is a fresh template forgery (F2). | 0 | [proved] |
  | F8 extra rejections | signing checks z and r0 only | also ‖c·t0‖∞ < γ2 and hint weight ≤ ω | The c·t0 check never fails for ML-DSA-65 (49·2^12 < γ2; G5, A-wrap). The ω check is a public function of (A, t, c, z), because w − c·s2 = Az − c·t, so the simulator applies it itself. It only turns some accepted attempts into rejected ones; the simulator applies it too, and the abort probability p″ counts it (below). | absorbed in p″ | ct0: [proved]; ω: [proved, internal], given A-hint |
  | F7 t0 | pk = (A, t1) | pk = (ρ, t1); the +t0 game also gives t0 | Lemma 6: the proof runs on pk = (A, t); KLS18 Section 4 does the same | 0 | [proved] (cited) |

  **F5 and the ω part of F8, from Barbosa et al.'s generic theorem**
  (re-derived 2026-12-10 against the ePrint full version, 2023/246).
  - **What the generic theorem uses.** Their Lemma 1 and Theorem 3 hold for
    the FSwA transform of *any* identification scheme. The commitment
    distribution enters only through three quantities: the per-key abort
    probability p(pk, sk) ≤ p, the commitment guessing probability
    ε(pk, sk) ≤ ε (both outside an event Γ of probability δ), and an
    acHVZK simulator with error ζ_zk. Their Remark 1: the EasyCrypt
    version is restricted to ζ_zk = 0 and to a simulator that loops a
    single-run simulator. Theorem 4 is Lemma 6, Lemma 7 (EF-NMA, which has
    no signing and so no mask) and this theorem, instantiated with the
    template IDS (Fig. 5) and the single-run simulator of Fig. 7.
  - **The FIPS 204 IDS.** Com draws y uniform on S̃ = (−γ1, γ1]^{nl}; Resp
    aborts unless ‖z‖∞ < γ1 − β, ‖lowBits(w − c·s2)‖∞ < γ2 − β,
    ‖c·t0‖∞ < γ2 and the hint weight is at most ω. We instantiate the same
    theorem with it.
  - **Abort probability.** For every c and every z0 with ‖z0‖∞ < γ1 − β,
    the only y giving z0 is z0 − c·s1, which lies in [−(γ1 − 1), γ1 − 1]
    ⊂ S̃ because ‖c·s1‖∞ ≤ β. So the z check passes with probability
    exactly |S_{γ1−β−1}|/(2γ1)^{nl}, and then z is uniform on S_{γ1−β−1},
    independent of c. The remaining checks are functions of (A, t, c, z),
    since w − c·s2 = Az − c·t and h = MakeHint(−c·t0, Az − c·t + c·t0).
    Hence
    1 − p″ = |S_{γ1−β−1}|/(2γ1)^{nl} · Pr_{c,z}[r0 and ω checks pass]
           ≥ |S_{γ1−β−1}|/(2γ1)^{nl} · (1 − p0)(1 − p_ω),
    with p0 Theorem 4's hypothesis and p_ω premise A-hint (outside an event Γ_ω over the key pair (A, s1, s2) of probability δ_ω, Pr_{c,z}[weight > ω | the z and r0 checks pass] ≤ p_ω). The c·t0 check never fails here.
  - **Guessing probability.** Their Appendix A bounds ε through eq. (21),
    H_min(highBits(Ay)) ≥ H_min(y) − nl·lg(2γ2 + 1) − (nl − rank(A°))·lg q.
    That chain holds for any distribution of y and uses y only through
    H_min(y). For S̃, H_min(y) = nl·lg(2γ1) > nl·lg(2γ1 − 1), so their
    (Γ, δ, ε) values hold unchanged. Their NIST3 parameters (Fig. 10:
    n = 256, l = 5, γ1 = 2^19, γ2 = (q − 1)/32) are ML-DSA-65's, and this
    applies to both NIST3 rows of their Fig. 8, (δ, ε) = (2^-867, 2^-1108)
    and (2^-362, 2^-1180). (This replaces the earlier
    max(ε, ε_γ1) argument.)
  - **Simulator.** Fig. 7 with Dz's probability |S_{γ1−β−1}|/(2γ1)^{nl},
    and with the ω and c·t0 checks added before it returns, since both are
    public functions of (A, t, c, z). By the abort-probability argument,
    a single run's acceptance probability and its law of (c, z) on
    acceptance equal the honest ones.
    On acceptance, Recover returns highBits(Ay): by (17) with
    ‖c·t0‖∞ ≤ γ2 it returns highBits(w − c·s2), which equals highBits(w)
    because the r0 check passed and ‖c·s2‖∞ ≤ β. So ζ_zk = 0 and the
    simulator has the form of Remark 1.
  - **Result.** Theorem 4's bound holds for the FIPS 204 IDS with p″ in
    place of p and Γ ∩ Γ_ω, δ + δ_ω in place of Γ, δ.
  - **Status.** **[proved, internal]**, on paper, not reviewed. Only the
    generic CMA-to-NMA theorem, in its Remark 1 form, is machine-checked;
    Lemma 6, Lemma 7 and this instantiation with the FIPS 204 IDS carry over
    on paper. It needs A-hint, which stays **[assumed]**.
  - **The two hypotheses' support.** Their concrete p (Section 7) uses
    KLS18's heuristic that lowBits(Az − ct) is uniform, which the NIST
    analysis also uses. A-hint is new to this note, and its only support is
    sampling over random keys (Section 5).

  **Consequence for P13.** Hedged pure ML-DSA-65 is EUF-CMA^{+t0} in the
  classical ROM. The bound is Theorem 4's with p″ (above), plus ε_hedge and the
  collision terms of F1 to F3:
  - **F1–F4, F6 and F7:** [proved];
  - **F5 and the ω part of F8:** [proved, internal], instantiating their generic theorem;
  - **premises:** Theorem 4's hypotheses and A-hint.

  HashML-DSA (pre-hash) is out of scope.
- **Quorus makes the same assumption.** Its reduction runs its simulator on
  (ρ, t1, t0) (custody-trees `thm:compq`). **[argued]**, as reported there.
- **Concrete estimates.** We have not checked whether any published
  concrete-security estimate for ML-DSA-65 counts t0's secrecy as part of its
  margin. **[open]**, item O2. We make no claim about how hard it is to
  recover t0 from (ρ, t1) and signatures, and we do not rely on it.
- **Quantum ROM.** Everything here is in the classical ROM. A QROM version
  is **[open]**, item O3, and inherits custody-trees' R2 gap. The FIPS 204
  setting (FST-A1) is the QROM, so this note does not discharge FST-A1 as
  written.

**Route M (the alternative, [argued]).** Stop the hybrid chain below at G4.
There the adversary's view is computed from (A, **t**) and its own coins,
except for one signing oracle. Replace that oracle by custody-trees'
`Sim(A, t)`, which programs H at accepted attempts (`thm:rej`, G3). Then
continue with ML-DSA's proof, from the point where it simulates signing from
(A, **t**): MLWE, then SelfTargetMSIS. This is custody-trees `thm:comp`, H5
and H6. The base term becomes Adv_{ML-DSA}(B2) in that sense, and it carries
open items O1 and O3.

## 3. Premises

Every premise is a hypothesis of Theorem CR. A run that violates one falls
into classifier case K0 (Section 6), and the bound says nothing about it.

**MPC layer.** These are the theorem of `malicious-committee-security.md`
and its assumptions.
- **P1 (corruption).** n = 2t + 1, n odd and at least 3. The adversary
  corrupts at most t members, statically, before `coin`.
- **P2 (network).** Synchronous, private and authenticated point-to-point
  channels (TLS in MP-SPDZ). Privacy is needed as well as authentication:
  honest dealers send shares and pairwise PRNG seeds to honest recipients
  over them (corrected 2026-12-10; the MPC note's Setting said
  "authenticated" only). **Authentication was not fully met before
  2026-12-10, classically too:** MP-SPDZ set `verify_peer` without
  `verify_fail_if_no_peer_cert`, and with those flags an OpenSSL server
  accepts a client that sends no certificate, so the peer-name check never
  runs (shown with `openssl s_server -verify`; not run against the old
  binary). `pq-tls.patch` adds the flag; a party without an acceptable
  certificate is now refused live ("peer did not return a certificate"). This is the MPC note's setting. Scheduling control beyond it,
  as in the whitepaper's `def:theufcma`, is not covered.
- **P3 (MPC implementation).**
  - A3: the θ-expansion PRG is pseudorandom (ε_PRG).
  - A3′: MP-SPDZ's `secure_prng`, the double-sharing PRNG and the pairwise
    PRNGs are pseudorandom (ε′_PRG).
  - A4: the implementation matches the note at MP-SPDZ `6a2256e`, re-checked
    by `check_mpspdz_invariants.py`.
- **P4 (schedules).** Every compiled schedule is single-threaded
  (`nthreads ≥ 1` and no multi-threaded tapes).
- **P5 (sequential phases).** Phases run one at a time, in program order,
  over one persistent state. There are no concurrent sessions, and no
  interleaving of two signing sessions.
- **P6 (abort handling).** An abort, including a non-unanimous abort that
  stops any honest member, ends the current phase for all members. The next
  action is a fresh phase a (signing), or a fresh `coin` or `keygen` (setup).

**Program configuration.**
- **P7.**
  - `debug = 0` and `mode = random`, so no test reveal and no party-0 mask
    input;
  - `S = 1`;
  - the compile-time mask-disjointness assertion holds (custody-trees
    `lem:otheropen`);
  - the key comes from `coin` then `keygen`, not from `key` or `handover`.
- **P8 (circuit correctness).** The program computes exactly the FIPS 204
  functions it names:
  - in-MPC SHAKE256 on μ ‖ w1Encode(w1), giving 48 bytes;
  - HighBits, the w1 encoding, LowBits, MakeHint;
  - the three acceptance checks, and ‖z‖∞ < γ1 − β;
  - the nibble rejection of ExpandS for η = 4.

  Evidence, by piece (2026-12-10):
  - **Checked exhaustively, on the program's own code.** These run the
    program's source in the clear, over a stand-in for sint whose arithmetic
    is mod q, as the field's is:
    - HighBits, LowBits and the r0 check, for all q inputs
      (`check_decompose_formula.py`);
    - the ‖z‖∞ check, for all q inputs;
    - the nibble rejection and η − nibble;
    - the mask map onto (−γ1, γ1];
    - MakeHint, on all 256 pairs of r1 values; this is exhaustive, given
      HighBits;
    - also MakeHint on 2^22 random (v, c·t0) pairs.

    These are in `check_circuit_pieces.py`. Phase lines that are not functions
    are pinned verbatim, so an edit to any of them fails the check. Run as a
    unit test, with mutation tests.
  - **Checked against hashlib on every padding case.** The program's own
    Keccak-f and SHAKE256 code, both θ variants, at 0 to 300 bytes and at its
    own input shape.
  - **Tested only by byte-identical audit runs (n = 3 to 63).** The w1
    encoding, the NTT and the matrix products. In the ROM these are fixed
    linear maps, and an audit run would catch any error in them, but no
    exhaustive check exists.
  - **Status.** **[checked]** for the scalar pieces and SHAKE256: exhaustive,
    or exhaustive given HighBits. **[tested]** for the w1 encoding and the
    linear algebra. This is not a machine-checked proof of the compiled
    circuit: the MP-SPDZ compiler and its bit decomposition and comparison
    (BITLT) are trusted.
- **P9 (public parameters).** The compile-time `a_hat` equals NTT(ExpandA(ρ))
  for the ρ opened by the `coin` run that precedes the `keygen` run.
- **P15 (unit check).** Some entry of `a_hat` has no zero NTT coefficient, so
  it is a unit of R_q. `lem:minent` needs this. The check is deterministic
  and public, and a setup run whose ρ fails it is discarded before `keygen`
  (it then counts toward R_set). ExpandA (SHAKE128) is not modelled as a
  random oracle here, so the check replaces the probabilistic 2^-450 bound
  of custody-trees. Without the check, ExpandA must be added to P14, and
  each candidate costs about 2^-449.96.

**Orchestrator and members.** These are trust premises. In the prototype,
one process plays every member.
- **P10 (orchestrator honest).** The orchestrator runs the honest members'
  code, writes their inputs and the public inputs, and assembles σ. It is
  trusted. **On this route the "untrusted aggregator" of the whitepaper's
  `def:theufcma` and FST-D4 does not hold** (Section 9, issue I8).
  Specifically:
  - **(a)** Phase b's public inputs are (NTT(c), c·t0, 1[‖c·t0‖∞ < γ2]), with
    c = SampleInBall(c~), where c~ is the value opened by the immediately
    preceding phase a.
  - **(b)** Phase b runs at most once per phase a. Persisted y is never
    combined with a second challenge. If both runs accepted,
    z − z′ = (c − c′)·s1 would reveal s1.
  - **(c)** Every opened value the orchestrator uses (ρ, **t**, c~, the
    accept bit, z, h) is read from an honest member's output, or taken by
    majority over all members' outputs. The prototype reads party 0's stdout
    only (Section 9, issue I8).
  - **(d)** σ = sigEncode(c~, z, h) and pk = pkEncode(ρ, t1) follow FIPS 204.
    **[tested]** with an independent verifier.
**3.1 P10(a) to (c) by mechanism, and P10′ [proved, given the MPC theorem
and P8′; added 2026-12-09].** The code at `6eb3a26` (`mldsa65_sign_attempt.mpc`,
`run_committee_signing.py`) does three things:
- **(i)** Phase a stores a shared one-shot flag with the mask. Phase b opens it,
  aborts unless it is 1, and stores 0 before it uses y.
- **(ii)** Phase b opens differences that are zero when the public inputs are
  honest: the stored c~ minus the given one; NTT(SampleInBall(c~)) minus the
  given ĉ; the stored t minus t0, which must be a multiple of 2^13 with t0 in
  (−2^12, 2^12]; and c·t0 from shares minus the given c·t0. It aborts on any
  nonzero difference, and computes the bit 1[‖c·t0‖∞ < γ2] itself.
- **(iii)** Every member prints the values the program opens, and the
  orchestrator uses an opened value only when all n members print the same one.

P8′ is the premise that (i) and (ii) are implemented as described. It is
**[tested]**:
- **At S = 1** (n = 3), each of the four tampered inputs is refused, and a
  second phase b on a used mask is refused.
- **At S = 2** (n = 3, 2026-12-10), each of the four tampered inputs is
  refused with its own check's message. The tamper is in the last attempt of
  the batch, or in the shared t0. An honest S = 2 audit run is byte-identical
  to the reference.
- **A second phase b on a used batch, at S = 2** (n = 3, 2026-12-10,
  `--test-replay-phase-b`): all three parties abort the second phase b with
  "the stored mask was already used by a phase b", after the first phase b
  completed, and the driver collects no output from it.

Given the MPC theorem with the reactive composition (Lemma 10 of the MPC note),
the three points hold as follows.
- **P10(c).** Every value F releases is the same for every honest member. A
  value printed by all n members is printed by at least t + 1 honest ones, so
  it is F's value.
- **P10(a).** The four differences are openings of F, so they equal the true
  differences of the stored and given values. Phase b therefore proceeds only
  if ĉ = NTT(SampleInBall(c~_stored)) and c·t0 is the product of that c with
  the stored t0. Power2Round's decomposition t = t1·2^13 + t0, with t0 in
  (−2^12, 2^12], is unique, so the multiple-of-2^13 and range test fixes t0.
  The norm bit is computed inside the MPC.
- **P10(b).** Phase b opens the flag, then writes a sharing of 0 to it
  (`sint.write_to_file(sint(0), position=POS_FRESH)`), and only then reads y.
  The write happens during the program, so it stays even if the run aborts
  later. Every honest party then holds a zero share in its own file, which the
  adversary cannot touch.
  - **A second phase b on the same y** (that is, before a new phase a writes a
    new y and a new flag) opens a sharing whose honest shares are all 0. Its
    value is therefore 0. Any corrupt deviation is a wrong delivered value,
    caught by the opening check (Lemma 3, inside ε_MPC). So the run aborts
    before it reads y.
  - **This needs no assumption on the scheduler.** It holds even if a
    dishonest orchestrator runs phases out of order: it does not use P6′.
  - **Each phase a writes a fresh y with a fresh flag.** So no y is used by
    two phase b runs.
- **The cost.** These openings are among the 19 per attempt that ε_MPC already
  counts (MPC note, "The numbers"). No new term arises.
- **What a dishonest orchestrator can do.** It can only cause aborts, which
  P6 and the retry accounting cover.
- **P6′ is no longer needed for phase b (since `58c8dfd`).** Phase a now writes y,
  w, c~ and the flag only after its last opening. That opening's check covers
  every product of the phase, and the compiled schedule has no secret
  multiplication between it and the writes.
  - **An aborted phase a stores nothing.** It either aborts before the writes,
    or after them with only an opening error outstanding, and an opening error
    is not stored. Any stored mask is therefore checked, whatever order the
    orchestrator runs the phases in.
  - **Before `58c8dfd`,** phase a wrote first. A phase b run after a phase a that
    aborted at its check was then covered only if the orchestrator refused to
    run it.
  - **The flag argument for P10(b)** never needed P6′.

**P10′ (what stays trusted) and the member daemons.** These are read against
`core/v1` (`scripts/committee_signing/member.py`); they are **[argued]** from
the code, not proved.
- **The honest members' code.** In `core/v1` each member runs its own daemon,
  on its own host, from its own node. There is no orchestrator process.
- **μ (P11).** Each member derives μ from the message its own node finalised.
  The program opens all members' μ and aborts unless they agree.
- **a_hat (P9).** Each member compiles from the ρ that its own parties opened.
  The development-only precompiled path runs another host's program only on
  roster-signed attestations of its hash from more than half of the seats
  (since 2026-12-10; it was more than 1/3). With up to t of 2t + 1 seats
  corrupt, more than t seats include an honest attester, whose program is
  compiled from the honest ρ. So the path is inside P9, given that the
  attester's compiler is the honest one.
- **σ (P10(d)).** Each member assembles σ itself and verifies it under the
  epoch key before submitting it through its own node.
- **P6 and P12.** These are enforced member-side:
  - an aborted run drops `pending` or discards the key run;
  - the key-setup ledger caps runs per index at R_key;
  - a lifetime cap a_max (default 2^40) bounds the phase-a attempts under one
    epoch key across all μ, so the A_tot at which ε_MPC is quoted is enforced,
    not only assumed (since 2026-12-10; κ_max alone bounds attempts per μ);
  - a ρ with d > 0 is discarded as a bad seed, which counts towards R_key.

**Crosswalk: each member-side duty, its code and its test (2026-12-09).**
Each row is **[tested]**: a unit test fails if the code takes the value from
the request instead of deriving it. This is evidence, not a proof that the
code meets the premise.

| Duty | Code (`member.py` unless named) | Test |
|---|---|---|
| μ from own message and tr | `store_check`: `R.message_representative(key["tr"], message)` | `DytallixFinalityTest.test_mu_is_derived_here_whatever_the_request_carries` (request carries another μ and tr) |
| members' μ agree | `mldsa65_sign_attempt.mpc`: all μ opened, `runtime_error_if(mismatches != 0)` | `acceptance.py` `t1_members_equivocation` (live: a member derives another message, every try aborts, nothing opened) |
| A from own ρ | `prepare`: `R.expand_a(state["rho"])`; ρ is stored from the coin run's opening | `AttestedProgramsTest.test_prepare_compiles_a_from_its_own_rho_whatever_the_request_carries` |
| σ assembled and verified | `take_signature`: `sig_encode` from own parties' z, h; `R.verify` before storing | `MemberSignatureTest.test_member_assembles_a_signature_that_verifies`; `test_a_member_holding_another_sigma_fails_the_check` |
| attempt cap per μ | phase a: `budget[mu]["attempts_used"] + attempts > kappa_max` refuses, saved before parties start | `DytallixRotationTest.test_the_attempt_cap_per_mu_refuses_before_any_party_starts` (no launch; count kept across a re-check) |
| lifetime attempts A_tot ≤ a_max | phase a: `state["attempts_total"] + attempts > a_max` refuses, charged with the per-μ cap | `test_the_lifetime_attempt_cap_per_key_refuses_across_mus` (per-μ counts reset, total still refuses) |
| precompiled program attested by > t seats | `verify_attested`: `2 * signed > n` | `AttestedProgramsTest.test_half_or_less_refuses`, `test_t_of_2t_plus_1_refuses_and_t_plus_1_accepts` |
| setup budget R_key | key-setup ledger; a lost ledger fails closed | `test_key_admission.py`, incl. `test_a_lost_ledger_fails_closed` |

- **P11 (message agreement).** Each honest member enters into phase a the μ
  that it derived itself from a message M it accepted. In the game, M is a
  message the adversary submitted to the signing oracle. The members' own
  finality checks are simulated in one process in the prototype
  (`member_checked_messages`).
- **P12 (setup budget).** At most R_set (`coin`, `keygen`) runs can become
  final. The prototype runs each once (R_set = 1). An abort raises an error
  and needs an operator to restart.

**Hardness and model.**
- **P13.** EUF-CMA^{+t0} of hedged ML-DSA-65 in the classical ROM
  (Section 2.2). **[assumed]**
- **P14.** H is a random oracle. The in-MPC SHAKE256 evaluation is a query to
  the same oracle, as in custody-trees Section `sec:rej`.

## 4. Theorem

**Game ThEUF-CMA^{com}(A).** The game runs in four steps.
1. **Corruption.** A chooses C, with |C| ≤ t.
2. **Setup.** The orchestrator runs `coin`, then `keygen`, restarting under
   P6 and P12. A plays the corrupt members, and may abort any phase after
   seeing its openings. The last successful run fixes pk = (ρ, t1) and the
   public t0. A sees all public outputs and the corrupt members' views.
3. **Signing.** A may query O_Sign(M) adaptively. The challenger gives M to
   every honest member, and sets Q := Q ∪ {M}. The orchestrator runs
   attempts (phase a, then phase b) until one is accepted, or until A aborts.
   A sees every opening of every attempt, including (z, h) before it decides
   to abort. A retry is a new query.
4. **Output.** A outputs (M*, σ*). It wins if
   `ML-DSA-65.Verify((ρ, t1), M*, σ*) = 1` and M* ∉ Q.

So Q is exactly the set of messages that the honest members accepted. The
whole committee takes part in every session, so the quorum argument S_w of
`def:theufcma` is not needed.

**Theorem CR (committee-route unforgeability).** Assume premises P1 to P15,
with P10(a) to (c) discharged by Section 3.1 at `6eb3a26` or later. Every
corruption set with |C| ≤ t is then covered.
For every adversary A in ThEUF-CMA^{com} there is an adversary B against
EUF-CMA^{+t0} of hedged ML-DSA-65 with these properties:
- **Signing queries.** B makes at most q_S of them, each on a message in Q.
- **Oracle queries.** B makes q_H queries to H.
- **Running time.** B runs in the time of A, plus the MPC simulator of
  `malicious-committee-security.md`, plus O(A_tot) ML-DSA-65 attempt
  evaluations.

B satisfies

    Adv^{ThEUF-CMA,com}(A)  ≤  R_set · Adv^{EUF-CMA+t0}_{ML-DSA-65}(B)
                              + ε_MPC + ε_key + ε_sim + ε_hedge,

where the terms are:

    ε_MPC   = Σ_{phase runs} ( C_prod·ε_prod + C_open·2^-138 ) + ε_PRG^tot
    ε_key   = R_set · q_H · 2^-255
    ε_sim   = 10 · A_all · (q_H + A_all) · 2^-H∞,  H∞ ≈ 256.4
    ε_hedge = q_H·2^-255 + q_S²·2^-256 + p_wrap

- **ε_MPC.** ε_prod = (1 + 14L)/(|E| − 8), with L = ⌈log_8(N + 1)⌉, as in
  Lemma 2 of the MPC note. ε_PRG^tot is the total advantage against the
  PRG/PRNG instances of A3 and A3′ over all phase runs.
- **ε_key.** No unit term appears, because P15 makes the unit condition a
  checked premise. Without P15, and with ExpandA as a random oracle, add
  R_set·2^-449.96.
- **ε_hedge.** p_wrap is the probability that a base signing call needs more
  than 2^16/ℓ = 13107 attempts, at which point ExpandMask's 2-byte counter
  wraps. It is heuristically about 0.81^13107, which is negligible. This is
  premise A-wrap (Section 5, G5), which is narrowed to premise A-hint plus Theorem 4's own hypothesis; the rest of ε_hedge is proved.

**Numbers.**
- **ε_MPC.** The MPC note's per-attempt figure is about 2^-127.6 (with ε_8, the
  factor 2 on opening checks and the coordinator-binding openings), and setup adds
  about 2^-130 per phase. For A_tot = 2^40, ε_MPC ≈ 2^-87.6 + ε_PRG^tot. For
  A_tot = 2^64 it is about 2^-63.6. This term dominates. (Earlier text: 2^-129, 2^-89
  and 2^-65, before the Lemma 8 repair.)
- **ε_sim.** For q_H, A_all ≤ 2^64, ε_sim ≤ 2^-124.
- **The other terms** are below 2^-190 for q_H, q_S ≤ 2^64 and R_set ≤ 2^8.

**4.1 Theorem CR-Q (QROM) [proved, internal, unreviewed, relative to its
premises (2026-12-10); P2-Q and A3′-Q are met by the patched build only as
far as single-host runs test them (TLS 1.3 with X25519MLKEM768, ML-DSA-65
certificates, 256-bit traffic keys; ChaCha20 PRNGs with 256-bit seeds),
with multi-host runs untested; added 2026-12-09].** Let H be a quantum-accessible random oracle. Replace P13 by
**P13-Q**, EUF-CMA^{+t0} of hedged ML-DSA-65 in the QROM **[assumed]**. Add
two premises:
- **P16.** The attempts are capped deterministically. The member daemons
  enforce A_tot ≤ κ_max·Q_S per μ (default κ_max = 512). G4c truncates the
  hidden loop at 13107 attempts per call. Together, A_all ≤ κ_max·Q_S +
  13107·q_S (corrected 2026-12-09; see below).
- **P15′.** d = 0 for the final key.

Then Theorem CR holds with ε_sim replaced by `thm:qrej`'s bound, where
p_0 = 0.381:

    ε_sim^Q = A_all·( √((q_H + A_all)·2^-H∞) + ½(q_H + A_all)·2^-H∞ ) + 2·q_H·√(A_all·2^-H∞/p_0)

The bound holds for batched attempts as well (`cor:qbatch`). At H∞ = 1281.8 and
A_all, q_H ≤ 2^64 it is at most 2^-542 (Lean, `qrom_rej_mldsa65`). The
attempt count needs Q_S, q_S ≤ 2^50 to stay in that range (below).
- **Forward (G4 to G4b): [proved].** This is the custody proof.
- **Backward (G4c to G4d): [proved, internal, as an application of
  `thm:qrej`; written out 2026-12-09].** No new bound is needed: the step is
  the same indistinguishability statement, used through a reduction.
  - **Which points are reprogrammed.** Only the hidden loop's attempts. In
    both G4c and G4d the opened committee attempts stay programmed.
  - **The reduction B.** B plays G4c or G4d with A. It takes the hidden
    attempts from `thm:qrej`'s challenger, in either its real view (honest H)
    or its simulated view (programmed H), and passes on only what the game
    shows: the accepted attempt's σ. Dropping the rest is post-processing.
    B programs the opened committee attempts itself: it answers A's quantum
    queries with H patched at a finite classical table, one H query per A
    query. The table's points come from fresh masks that B samples, so they
    do not depend on H.
  - **The distinguisher's query count.** A's q_H, plus the game's own
    evaluations of μ and c~. This is the q_H that Section 1 already counts.
  - **The min-entropy condition.** It holds given A's whole view, including
    the opened committee c~. The hidden attempts' masks are fresh and never
    opened; only the accepted attempt's w1 can be recomputed from σ, as in
    the forward step.
  - **The O2H term.** It is kept. In the forward step it pays for queries
    at the points of rejected attempts. Hidden rejected points are never
    opened, so it may not be needed here, but we have not argued that, and
    keeping it is the conservative choice.
  - **Bound.** At most ε_sim^Q again, over the hidden attempts. With the
    forward step this gives 2·ε_sim^Q.
  - **Condition, checked (2026-12-10).** `thm:qrej` must hold for
    distinguishers that choose μ adaptively and patch the oracle classically
    as above. Its proof (`sec-minent.tex`) was re-read for this use:
    - **G0→G1** is GHHM21 Theorem 1 with adaptive instructions. Messages are
      ones "the adversary picks", and the number of instructions is padded to
      the deterministic bound. B's hidden-loop attempts arrive adaptively,
      under the cap 13107·q_S of G4c, so they fit.
    - **G1→G2** is the fixed-permutation O2H with an unbounded D that holds all
      of H. B's patching is part of D, so it is allowed.
    - **Two costs not counted before.**
      - **Queries.** B answers a query on X with T(X) if X is in its table and
        with H(X) otherwise. As a unitary, that may take two oracle queries
        per A query: one, and one more to uncompute the controlled branch. So
        the distinguisher's count is 2q_H + A_all, not q_H + A_all.
      - **Collisions.** A point of B's table can coincide with a hidden
        attempt's point. That has probability at most A_all²·2^-H∞, and a
        collision is the only way the two programmings interact.
    - **Bound.** Each direction is at most ε_sim^Q with q_H replaced by 2q_H,
      plus A_all²·2^-H∞. At H∞ = 1281.8 and A_all, q_H ≤ 2^63.8, that is at
      most 2^-541 per direction and 2^-540 together (the factor 2 adds at
      most one bit to each term).
    - **Status.** **[proved, internal]**: an application of `thm:qrej` whose
      hypotheses were checked against its proof.
- **Counting the hidden attempts (corrected 2026-12-09).** P16 as first
  stated ("A_all ≤ κ_max·Q_S, enforced by the daemons") was wrong. The daemons
  cap only the committee's attempts A_tot. The hidden loop is geometric with
  the key's acceptance probability, for which no lower bound is proved (see
  A-wrap).
  - **The fix.** G4c truncates the hidden loop at 13107 attempts per call.
    G4c's loop has the real acceptance law, so the truncation changes the
    game with probability at most p_wrap. G4d's truncated loop matches FIPS
    204 `Sign` before its counter wraps. G5 then charges p_wrap once more, for
    the untruncated real signer. The total is 2·p_wrap, under A-wrap.
  - **The count.** A_all ≤ κ_max·Q_S + 13107·q_S.
  - **Numbers.** For Q_S, q_S ≤ 2^50, A_all ≤ 2^63.8. This is inside the range
    of `qrom_rej_mldsa65` (A_all, q_H ≤ 2^64), so each direction is at most
    2^-542 and both together at most 2^-541. For Q_S, q_S ≤ 2^64, A_all
    ≤ 2^77.7. That is outside the Lean range; by hand, at A_all = 2^78 and
    q_H = 2^64, each direction is at most 2^-523.9 and both together at most
    2^-522.9.

**Status of the rest.**
- **[proved]** The forward part of ε_sim^Q, at d = 0.
- **[proved, internal]** Its backward part, as an application of `thm:qrej`
  (condition above).
- **[proved, internal, 2026-12-10]** QROM versions of ε_key and ε_hedge.
  - **The tool.** Each bad event that needs an adversary query is a query at
    a point with a secret uniform prefix:
    - Bad_3: ξ ‖ k ‖ ℓ or ρ′ ‖ ·;
    - E1: K ‖ ·;
    - E3: ρ″ ‖ n.

    Use the O2H theorem of Ambainis, Hamburg and Unruh (CRYPTO 2019,
    Theorem 3): |P_left − P_right| ≤ 2q·√P_guess, for oracles that differ
    only on a set S. P_guess is measured in the game where the secret is not
    used.
  - **ε_key^Q.** The right game is G3 with (ρ, ρ′, K) sampled uniformly and
    (s1, s2) from ExpandS's output law directly. There A's view is
    independent of ξ and ρ′, so P_guess ≤ R_set·(2^-256 + 2^-512), and
    ε_key^Q = 2q_H·√(R_set·(2^-256 + 2^-512)) ≈ 2q_H·√R_set·2^-128.
  - **ε_hedge^Q.** The right game is G4d's idealized signer. There K is never
    used, and the masks come from an oracle independent of H, so ρ″ is a
    secret uniform 512-bit value per call. E1 and E3 together give
    P_guess ≤ 2^-256 + q_S·2^-512. E2 (rnd repeats) and E4 (the counter
    wraps) involve no adversary query and are unchanged:
    ε_hedge^Q = 2q_H·√(2^-256 + q_S·2^-512) + q_S²·2^-257 + p_wrap.
  - **Numbers.** At q_H = 2^64 and R_set = 2^8: ε_key^Q ≈ 2^-59 and the
    E1/E3 part of ε_hedge^Q ≤ 2^-63. These are the generic square-root losses
    of O2H. A tighter bound would need a semi-classical O2H argument, which we
    do not attempt.
- **[assumed]** P13-Q itself.
- **The theorem as a whole, in the QROM (2026-12-10).** Each hop of Theorem
  CR, against a quantum adversary that queries H in superposition and talks
  to the parties classically:
  - **G0→G1 (the MPC theorem and its reactive composition): [proved,
    internal].** The simulator is straight-line: it extracts corrupt inputs
    from the honest parties' shares and never rewinds. Every lemma the
    hybrids use (Lemmas 1–8 and 10) is a statement about the honest side's
    classical replies given the classical transcript so far, or a bound
    over honest randomness drawn after the adversary's errors are fixed
    (coins, θ). Neither depends on how the adversary computes its
    messages, so H2 to H5 hold as stated. The distance is then the trace
    distance of the adversary's final state. Unruh's lifting result for
    statistically secure classical protocols (EUROCRYPT 2010) points the
    same way; it is cited as corroboration only, since this note proves
    stand-alone security with abort, not UC security. H1 needs the
    quantum premises below.
  - **G1→G2, G3, G4's rewriting and uniformity steps, μ agreement, aborts,
    G6: [proved].** They are exact identities of laws, code inspection, or
    a classical guess, and do not involve H.
  - **G2→G3, G4→G4b, G4c→G4d, G4d→G5:** ε_key^Q, ε_sim^Q (forward and
    backward) and ε_hedge^Q above **[proved, internal]**.
  - **G4b→G4c: [proved, internal].** It reorders classical sampling. The
    joint law of the released values and of the classical table at which H
    is programmed is the same in both games at every round, so any
    adversary's view is the same. The abort events it relies on are inside
    ε_sim^Q, which counts all A_all attempts.
  - **The final reduction** to EUF-CMA^{+t0} runs the straight-line MPC
    simulator and forwards the adversary's quantum H queries; P13-Q.
- **Quantum premises the classical theorem does not need.**
  - **P2-Q.** The channels of P2 are private and authenticated against a
    quantum adversary: private against one that records traffic and
    decrypts later, and authenticated against one that forges handshakes
    during a run (and so could impersonate an honest party and exceed t).
    **Met in the build since 2026-12-10 (`mpc/mp-spdz-patches/pq-tls.patch`),
    tested on one host only.** Before, MP-SPDZ fixed TLS to version 1.2 with
    classical key exchange and RSA certificates. Now `ssl_ctx` allows only
    TLS 1.3, the hybrid group X25519MLKEM768, the signature algorithm
    ML-DSA-65 for both server and client certificates, and the cipher suites
    TLS_AES_256_GCM_SHA384 and TLS_CHACHA20_POLY1305_SHA256. Each
    restriction is checked and a failure is fatal, so nothing falls back.
    Party certificates are self-signed ML-DSA-65 with CA:FALSE and exactly
    one subjectAltName DNS:P<i>; OpenSSL 4 matches peer names only against
    subjectAltName. Members refuse any other certificate at enrolment.
    Tested: a standalone handshake reports X25519MLKEM768, ML-DSA-65 and
    AES-256-GCM; RSA client certificates, TLS 1.2 clients and certificate-less
    clients are refused; in the binary, an RSA certificate for one party is
    refused; an n = 3 signing run gives a signature byte-identical to the
    reference. Its premises, all **[assumed]**: ML-KEM-768 is IND-CCA
    against quantum adversaries (the hybrid holds if either component does),
    ML-DSA-65 is EUF-CMA for the certificates, the 256-bit AEADs are secure,
    and TLS 1.3's key schedule and handshake are a secure authenticated key
    exchange against quantum adversaries with these primitives. That last
    one has classical proofs only, so it is a premise, not a reduction.
    Untested: multi-host runs, which need every host rebuilt (seed sizes
    change the wire format) and OpenSSL 3.5 or newer.
  - **A3′-Q.** MP-SPDZ's secret-seeded PRNGs (each party's `secure_prng`,
    the double-sharing `SeededPRNG`, the pairwise `ShamirInput` PRNGs) are
    indistinguishable from uniform for quantum distinguishers **[assumed]**.
    Before 2026-12-10 they were AES-128 with 128-bit seeds, so generic key
    search gave advantage about T²·2^-128 at quantum time T: about 1 at
    T = 2^64, where the bound said nothing. Since then
    (`mpc/mp-spdz-patches/prng-256.patch`) they are MP-SPDZ's libsodium path,
    ChaCha20 with 32-byte seeds (`randombytes_buf_deterministic`), so generic
    key search gives about T²·2^-256 per instance, about 2^-128 at T = 2^64.
    `octetStream::hash()` now returns 32 bytes, because PRNG seeds are taken
    from hashes, with a compile-time check that the hash covers a seed; this
    also makes MP-SPDZ's hash commitments 256-bit. OT-based protocols in
    this build would read 32-byte seeds from 16-byte base-OT outputs; the
    committee uses none, and they are unsupported in it. Phase timings at
    n = 3 were not slowed measurably: phase a 17.4 s (mean of 7 attempts)
    against 15.2 s (one attempt) with AES, phase b 12.6 s against 11.8 s;
    one sample each way, so this is not a benchmark.
  - **A3, the θ expansion,** is seeded from an opened coin, so its seed is
    public and key search does not apply. It is a heuristic about the
    PRNG's expansion (ChaCha20 since 2026-12-10), as in the classical
    theorem.
  - **The roster signatures** (`authorise`, `authorise-rekey`,
    `verify_attested`) are ML-DSA-65. No premise of Theorem CR rests on
    them; they are outside its scope.
- **Status.** **[proved, internal, unreviewed]** relative to P13-Q, A-hint,
  P2-Q and A3′-Q. The build meets P2-Q's and A3′-Q's settings on one host
  (2026-12-10); multi-host runs are untested.

**P15′ is needed.** With only P15 (H∞ = 256.4), the formula gives about 2^-30 at
A_all, q_H = 2^64. That is too weak to be useful.

**Restated ledger for the committee route.** The whitepaper's `eq:ledger`
becomes

    Adv^{ThEUF-CMA}  ≤  R_set · Adv^{EUF-CMA+t0}_{ML-DSA-65}(B)  +  ε_MPC + ε_key + ε_sim + ε_hedge

The table maps each whitepaper term to this route.

| Whitepaper term | On the committee route | Where |
|---|---|---|
| first term, "Adv^{EUF-CMA}_{ML-DSA-65}" | **R_set · Adv^{EUF-CMA+t0}** (t0 published, hedged, classical ROM) | Section 2, G6 |
| ε_vss | key-share isolation: inside ε_MPC. Key distribution: ε_key | G1, G3 |
| ε_mask | 0 | G4, step (i) |
| ε_rej | 0 for "same rejection decisions". **Rejected-attempt leakage is ε_sim, which is not zero** | G4, G5 |
| ε_withhold | 0 for signing. Setup selection costs the multiplicative R_set | G6 |
| ε_contrib | inside ε_MPC: the members' only private input is μ, which is opened and compared | G1, G4 |
| ε_commit | not applicable: there are no commitments, and c~ is computed inside the MPC | – |
| ε_ro | ε_hedge plus the random-oracle parts of ε_key and ε_sim | G3, G4, G5 |
| ε_verify | premises P8 and P10(d) | – |
| ε_classify | **0 under P1 to P15**: the classifier of Section 6 is total and disjoint | Section 6 |

## 5. Proof by hybrids

The proof uses hybrids G0 to G6. Win_i is the event that A wins in G_i. All
hybrids run on one probability space. Each step is either "identical until
Bad_i" or a computational step, and the computational steps are only the PRG
terms in G1.

**G0: the real game.** It runs under premises P1 to P15.

**G1: the ideal reactive functionality.** Each phase run is replaced by its
ideal functionality F_P with (non-unanimous) abort, and A's interaction by
the MPC simulator S.
- **Cited results.**
  - **Per phase:** the theorem "security with abort" of
    `malicious-committee-security.md`. **[proved, internal, unreviewed]**,
    given A3, A3′ and A4 (P3).
  - **Its stated premises:** n = 2t + 1 and static corruption (P1); no mixed
    circuits and no private outputs; preprocessing of random sharings and
    random bits only, which holds for `coin`, `keygen`, `a` and `b` in P7's
    configuration; single-threaded schedules (P4).
  - **Composition into one reactive F:** the note's "Composition over phases
    (reactive version)". Persisted sharings have degree t, and edits of
    corrupt files become errors in the next phase. **[proved, internal]**
    since 2026-12-09: the MPC note's reactive composition theorem (with
    Lemma 10; O4). It needs P5 (sequential phases) and its stated premises.
- **Adaptive messages.** The environment chooses messages adaptively between
  phases. Sequential composition of stand-alone secure-with-abort
  protocols, with the environment's inputs chosen between phases, is the
  standard sequential-composition setting. **[proved, internal]**: the
  reactive composition theorem allows phase runs "chosen adaptively from the
  outputs released so far".
- **Loss.** |Pr[Win_0] − Pr[Win_1]| ≤ ε_MPC. The statistical part comes from
  the MPC note's H3 ("a check passes despite an error"); that event is
  Bad_1. The PRG part comes from its H1 and is computational.
- **Corrupt members' inputs.** In P7's configuration, the only private inputs
  any member enters are its μ in phase a. `coin`, `keygen` and `b` have none,
  and phase b's inputs are public. So substituted corrupt inputs (`F_P` lets
  corrupt parties choose theirs) can only change μ. **[proved]**, by
  inspection of `mldsa65_sign_attempt.mpc`.

**G2: release only the semantic openings.** In G1, F releases every opened
value of the program. These are:
- **Setup:** ρ, the nibble validity bits and **t**.
- **Phase a:** the μ entered by every member; the validity bits of the
  23-bit mask candidates; the masked values a − r_a of each bit
  decomposition; and c~.
- **Phase b:** the accept bit, then (z, h) if the attempt is accepted.

custody-trees `lem:otheropen` shows two things. The validity bits are
functions of fresh randomness only. Each masked value is a one-time pad,
because each mask is used in exactly one decomposition, which the program
asserts at compile time. So G2 replaces those openings by values that S
samples without any secret, and the leakage that remains is:
- **Setup:** ρ and **t**.
- **Per attempt:** (μ_1, …, μ_n), c~ and b, plus (z, h) on accept.

G2 = G1. **[proved, internal]** (custody-trees `lem:otheropen`), given P7.

**G3: the FIPS 204 key distribution.** In G2, each setup candidate is
sampled inside F.
- **ρ:** 256 uniform random bits. Random bits are uniform in F_P.
- **s1 and s2:** the first 2816 valid nibbles among 5800 uniform nibbles,
  where a nibble is valid when it is below 9. Each coefficient is η minus
  its nibble.

This gives the following distribution. **[proved]**
- Given the validity pattern, the selected nibbles are i.i.d. uniform on
  {0, …, 8}. Validity is a function of each nibble alone, and the nibbles are
  independent.
- So the coefficients of s1 and s2 are i.i.d. uniform on [−4, 4], and
  independent of ρ.
- The run aborts with "bad luck in key sampling" when fewer than 2816 nibbles
  are valid. That event depends only on the validity pattern, so the
  conditional distribution is unchanged, and the abort costs liveness only.

FIPS 204 `KeyGen` instead computes (ρ, ρ′, K) = H(ξ ‖ k ‖ ℓ) and
(s1, s2) = ExpandS(ρ′). ExpandS applies RejBoundedPoly to H(ρ′ ‖ r) and, for
η = 4, maps a nibble z < 9 to 4 − z. With H a random oracle, ρ, ρ′ and K are
uniform and independent, and ExpandS's output has exactly the distribution
above, unless A queries H at ξ ‖ k ‖ ℓ, or at ρ′ ‖ ·.
- **Bad_3 (key part).** Such a query happens, with probability at most
  q_H·(2^-256 + 2^-512) per candidate.
- **No unit part.** That some entry of A is a unit is premise P15, a public
  deterministic check, so it is not a probabilistic event here.

G3 replaces each candidate's (ρ, s1, s2) by an independent FIPS 204
`KeyGen` output. It also stores K, tr and t0, which the committee never
uses.
- **Opened t.** **t** = A·s1 + s2 is opened in full, and Power2Round is a
  bijection **t** ↔ (t1, t0). So A's view of the key is exactly
  (pk = (ρ, t1), t0), the public information of the EUF-CMA^{+t0} game.
  **[proved]**
- **Loss.** |Pr[Win_2] − Pr[Win_3]| ≤ ε_key. **[proved]**, in the classical
  ROM, given P8 for the nibble rejection and P9 for `a_hat`.
- **Restarted keygen.** If `keygen` is rerun with the same ρ, the candidates
  share ρ. Each candidate is then (ρ, a fresh s), which is still
  FIPS-distributed. The embedding in G6 guesses the pair (`coin` run,
  `keygen` run), so R_set counts pairs.

**G4: the leakage of F^leak_Sign.** In G3, each attempt of the final key
does the following inside F, with μ the common value of the entered μ_i.
- **(i) Mask.** It draws y with every coefficient equal to 20 uniform random
  bits minus (γ1 − 1).
  - This is uniform on (−γ1, γ1], exactly FIPS 204's mask range. **[proved]**:
    the random bits of F_P are uniform, and `ExactMPC.centre_bijective` is
    checked in Lean.
  - No contribution from any member enters y. So FST-A11 (`joint_coin`) is
    not needed: the adversarial contribution is the point mass at 0.
- **(ii) Commitment.** It computes w = A·y, w1 = HighBits(w) and
  c~ = H(μ ‖ w1Encode(w1)). The in-MPC SHAKE256 counts as an H query (P14)
  computed correctly (P8).
- **(iii) Challenge and response.** The orchestrator derives
  c = SampleInBall(c~) (P10(a)), and phase b computes z = y + c·s1 and the
  FIPS 204 accept bit b (P8).
- **(iv) Leakage.** It leaks (c~, b), and (z, h) if b = 1.

Each y is used exactly once (P10(b)). This is custody-trees'
F^leak_Sign on input μ. **[proved]**: G4 = G3 is a rewriting, given P8 and
P10.

**μ agreement and the query set.** **[proved]**, given P11.
- Phase a opens every member's μ and aborts unless all n agree, coordinate
  by coordinate. The comparison is exact, and it happens before c~ is
  computed or opened.
- The at least t + 1 honest members enter μ(M) only for a message M that the
  challenger gave them (P11). So every attempt that reaches c~ is on μ(M)
  for some M ∈ Q.
- No attempt exists on any other message, so A gets no signing capability
  outside Q.
- A corrupt member that enters μ′ ≠ μ(M) causes only an abort, before
  anything secret is opened.

**Aborts.** In F^leak_Sign, A sees each attempt's openings before it can
stop the honest members.
- Every attempt draws fresh randomness, so an abort only truncates the
  sequence of i.i.d. attempts. A's view of a session that it aborts is a
  prefix of the view of an unaborted session.
- A retry on the same M is a new oracle query, and M was already in Q.
- So selective aborts during signing add nothing to A's forging power:
  ε_withhold = 0 for unforgeability. **[proved]**, given P6.
- `ExactMPC.withhold_bound` (R candidates i.i.d. from p, adversarial
  selection after seeing all of them, Pr[out = x] ≤ R·p(x) on a finite
  output space) bounds the bias of the **released** signature's
  distribution. It is not needed for EUF-CMA, because A sees the candidates
  it withholds as well.

**G5: simulate rejected attempts from (A, t), and take the accepted
signature from a hedged FIPS 204 signer.** This adapts custody-trees
`thm:rej`, whose simulator programs H at accepted points. A black-box
reduction to EUF-CMA^{+t0} cannot program the challenger's oracle, so the
accepted attempt is taken from a signing oracle instead. The step has five
sub-steps.
- **G4a** (`thm:rej`, G1). Each attempt samples c~ uniformly and programs
  H(μ ‖ w1) := c~. It aborts if that point is already defined.
- **G4b** (`thm:rej`, G2). Rejected attempts do not program H. In G4b, c~ is
  uniform and independent of y.
  - By `lem:shift`, which needs ‖c·s1‖∞ ≤ β and ‖c·s2‖∞ ≤ β, true for every
    FIPS 204 key and challenge (‖c·s‖∞ ≤ τη = 196 = β), the following holds.
    Given c, b = 1 with probability
    p(c) = |{z0 ∈ B′ : Acc(z0, c; A, **t**)}| / |B|, a function of (A, **t**, c)
    only.
  - Given b = 1 and c, z is uniform on that set.
  - So each attempt's (c~, b) is i.i.d. with a law that is computable from
    (A, **t**).
- **G4c (new).** The order of events matters, because the program opens c~
  in phase a, before phase b decides b. So the game decides b **at phase-a
  time, before anything is opened**:
  1. Sample c~_s uniformly, set c_s = SampleInBall(c~_s), sample u ← B, and
     set b = 1[u ∈ B′]·Acc(u, c_s; A, **t**).
  2. If b = 0, phase a opens c~_s. Phase b uses c = SampleInBall(c~_s) and
     opens the bit 0. H is not programmed.
  3. If b = 1, discard (c~_s, u). **Immediately** obtain σ = (c~_σ, z, h)
     from a hidden loop of G4b-style attempts with fresh y, stopped at its
     first accept. Phase a then opens c~_σ, phase b uses
     c = SampleInBall(c~_σ), and phase b opens the bit 1 and (z, h).

  So the c~ that phase a opens is always the c~ of the leaked outcome, and on
  acceptance it is the c~ inside σ. If A aborts after phase a opens c~ and
  before phase b, nothing changes: b was fixed before the opening, and A's
  later actions do not affect it. If b = 1, σ was drawn for an M that is
  already in Q.
  - The hidden loop's output is a draw from the conditional law of one G4b
    attempt given b = 1. A geometric loop of i.i.d. trials stopped at the
    first success outputs exactly that law, and its hidden rejected attempts
    leave no trace in A's view.
  - Within G4b, the prefix of rejected attempts is i.i.d. from the law given
    b = 0, followed by one independent draw given b = 1. G4c produces exactly
    that joint law.
  - So G4c = G4b, identical until the abort events of G4a, now counted over
    the hidden attempts as well. **[proved, internal]**
- **G4d.** The hidden loop evaluates H honestly: c~ = H(μ ‖ w1) by lazy
  sampling, with no programming. This undoes G4a and G4b for the hidden
  attempts only. The hidden loop is now the **idealized single signer**: a
  fresh uniform mask per attempt and the real oracle. This is `sign` in
  `ExactMPC.lean`, and `fst_t4_exact`'s loop with a zero adversarial seed.
- **Loss over G4 → G4a → G4b → G4c → G4d.** Apply `thm:rej`'s accounting
  once forwards (G0 to G2 there) and once backwards, over all A_all attempts:
  - each attempt hits a point that is already defined with probability at
    most (q_H + A_all)·2^-H∞, by `lem:minent`;
  - a later query or attempt hits a rejected point with probability at most
    3·2^-H∞, using Pr[b = 0] ≥ 0.38 (the z-check alone rejects with
    probability 0.381, independently of c).

  This gives at most 2·5·A_all·(q_H + A_all)·2^-H∞ = ε_sim. Bad_5 is the
  union of these hit and collision events. **[proved, internal; written out
  2026-12-09]**
  - **Forward (G4 to G4b).** This is `thm:rej`, G0 to G2, verbatim. Aborted
    attempts are counted there. Its bound is
    A_all(4q_H + (5/2)A_all)·2^-H∞ ≤ 5·A_all(q_H + A_all)·2^-H∞.
  - **Backward (G4c to G4d), for the hidden attempts only.** In G4c a hidden
    attempt samples c~ uniformly and programs H(μ‖w1) if it accepts. In G4d it
    evaluates H lazily, which also defines the points of hidden rejected
    attempts. The two games are identical unless one of these happens:
    - **(i)** A hidden attempt's point is already defined. Its y is fresh, so by
      `lem:minent` this has probability at most (q_H + A_all)·2^-H∞ per
      attempt. Otherwise lazy sampling and fresh programming give the same
      uniform c~.
    - **(ii)** A later query or attempt hits the point of a hidden rejected
      attempt. That attempt's y affects A's view only through the condition
      b = 0, because nothing of a hidden attempt is opened. Since
      Pr[b = 0 | c] ≥ p_0 > 1/3, the condition raises any point's
      probability to at most 3·2^-H∞. This is the argument of `thm:rej`'s G2,
      with nothing opened.

    The total is at most 4·A_all(q_H + A_all)·2^-H∞.
  - **Together,** the two directions give at most 9·A_all(q_H + A_all)·2^-H∞.
    The displayed ε_sim, with constant 10, is therefore an upper bound.
  - **H∞.** It is 256.4 when only P15 (a unit entry) holds, and 1281.8 when the
    key also has d = 0 (custody-trees `lem:minent` (b), checked per key).
    `core/v1` discards any ρ with d > 0.
- **G5.** The idealized signer is replaced by FIPS 204 hedged
  `Sign(sk, M, ε)` with fresh rnd. **[proved, internal, given A-wrap;
  written out 2026-12-09]**
  - **The hedged signer (FIPS 204 Algorithms 7 and 34).** It computes
    ρ″ = H(K ‖ rnd ‖ μ, 64) once per call. Attempt j uses
    κ = j·ℓ, and polynomial r of its mask is BitUnpack(H(ρ″ ‖ IntegerToBytes(κ + r, 2), 640)).
    Each coefficient is γ1 − v for a 20-bit chunk v; since γ1 = 2^19, the map
    v ↦ γ1 − v is a bijection from [0, 2^20) onto (−γ1, γ1]. So a fresh oracle
    output gives a y uniform on B, and c~ = H(μ ‖ w1Encode(w1)) in both games.
  - **Bad events.** H is one random oracle on byte strings (P14). The game's
    own evaluations of μ = H(tr ‖ M′) and of c~ count among the q_H queries.
    - **E1.** A queries H on an input that starts with K. G3 makes K uniform,
      and nothing before G5 uses it, so the probability is at most q_H·2^-256.
    - **E2.** Two calls share (rnd, μ). rnd is a fresh 256-bit value per call,
      so the probability is at most (q_S choose 2)·2^-256 ≤ q_S²·2^-257.
    - **E3.** Some ExpandMask input ρ″ ‖ n is evaluated outside its own
      attempt. That happens if two calls get the same ρ″ (at most
      q_S²·2^-513), or if any other query of A or of the game hits it (at most
      q_H·q_S·2^-512 ≤ q_H·2^-256 for q_S ≤ 2^256). Inputs of other lengths
      cannot be equal to a 66-byte input. A 66-byte tr ‖ M′ can equal one only
      if tr = ρ″, which is within the same count.
    - **E4.** A call needs more than 2^16/ℓ = 13107 attempts, so that κ + r
      wraps and a mask input repeats within the call.
  - **Identical until bad.** Outside E1 to E4, every ExpandMask input of every
    attempt is evaluated exactly once in the whole game, and nowhere else. So
    each attempt's y is a fresh uniform element of B, independent of the rest
    of the view, which is exactly G4d's idealized signer. Both signers
    evaluate c~ and decide acceptance identically. So
    |Pr[Win_4] − Pr[Win_5]| ≤ ε_sim + Pr[E1 ∪ E2 ∪ E3 ∪ E4] ≤ ε_sim + ε_hedge,
    with **ε_hedge = q_H·2^-255 + q_S²·2^-256 + p_wrap** (q_S ≤ 2^256). The
    first term is corrected from 2^-256 (2026-12-09) to absorb E3's query term.
  - **A-wrap, narrowed (2026-12-10).** p_wrap bounds Pr[E4], summed over the
    q_S base signing calls on the challenge key. Each FIPS 204 attempt passes
    four checks, which are taken one at a time below.
    - **The z check: [proved], whatever the key.** ‖c·s1‖∞ ≤ τη = β always.
      So for each coefficient, exactly 2(γ1 − β) − 1 of the 2γ1 mask values
      pass, whatever c is. The check passes with probability exactly
      1 − p_z, where p_z = 0.381 (`thm:qrej`'s p_0). Given that it passes, z is
      uniform on S_{γ1−β−1}.
    - **The c·t0 check: [proved] vacuous for ML-DSA-65.** |t0| ≤ 2^12 per
      coefficient and c has τ = 49 nonzero ±1 entries, so ‖c·t0‖∞ ≤ 49·2^12 =
      200704 < γ2 = 261888. It never rejects. (KLS18's footnote: the check is
      a public function of t0.)
    - **The r0 check: Barbosa et al.'s own hypothesis.** We have
      w − c·s2 = A·z − c·t. Theorem 4 assumes (Γ, δ, p0): outside an event of
      probability δ over A, Pr_z[‖lowBits(Az − ct)‖∞ ≥ γ2 − β] ≤ p0 for z
      uniform on S_{γ1−β−1}, for every c and t. P13 already rests on this
      hypothesis, so using it adds no assumption. In the ROM, a fresh point's
      c is uniform and independent of y, except with probability at most
      (q_H + A_all)·2^-H∞ per attempt.
    - **The hint weight ≤ ω: [assumed], premise A-hint.** Stated as:
      outside an event Γ_ω over the key pair (A, s1, s2) of probability δ_ω, Pr_{c,z}[weight > ω | the z and r0 checks pass] ≤ p_ω < 1 (ω = 55), with c uniform and z uniform on S_{γ1−β−1}.
      This is the per-key quantity Barbosa et al.'s Lemma 1 needs (its bad
      event ranges over key pairs). The weight depends on the key, and no
      worst-case bound is known. This is the one remaining heuristic.
      Barbosa et al.'s template has no ω check, so their theorem does not
      supply it.
      - **Measured, not proved** (`measure_hint_weight.py 1000 300`,
        2026-12-10): 1000 honest random keys, 300 attempts each; 58,350
        attempts passed the z and r0 checks, and the ω check rejected 203 of
        them (0.35%). The largest per-key rate was 5.6% (each key had at
        least 39 passing attempts), the mean weight was 38.8 and the largest
        69. This is evidence that p_ω is far from 1 for typical keys; it says
        nothing about worst-case or adversarially chosen keys.
      - **Predicted under the p0 heuristic** (`predict_hint_weight.py 1000
        50`): treat lowBits(w − c·s2) as uniform on its accepted range (KLS18's
        heuristic, which Barbosa et al. use for p) and the hint bits as
        independent; hint bit i is then 1 with probability
        max(0, |(c·t0)_i| − β)/(2(γ2 − β) − 1). Over 1000 fresh keys and 50
        challenges each, using their actual c·t0: predicted rate 0.38%
        (measured 0.35%), mean weight 38.2 (measured 38.8), largest per-key
        rate 0.8%. The measured 5.6% maximum comes from about 58 passing
        attempts per key, where a few keys at that level are expected by
        chance. So A-hint holds for typical keys under the same heuristic
        that supplies p0's value. Corroboration only; still **[assumed]**.
      - **Same form as Theorem 4's hypothesis.** A-hint can be stated as:
        outside an event Γ_ω over the key pair (A, s1, s2) of probability δ_ω, Pr_{c,z}[weight > ω | the z and r0 checks pass] ≤ p_ω, the same per-key form (an
        average over c and z, not a bound for every c or t).
    - **The result.** For keys with A in Γ, each attempt accepts with
      probability at least p_acc = 0.619·(1 − p0)·(1 − p_ω) − (q_H + A_all)·2^-H∞,
      and the attempts within a call are independent apart from that
      collision term. So p_wrap ≤ δ + q_S·(1 − p_acc)^13107.
      - **Example.** Even p0, p_ω ≤ 0.9 give p_acc ≥ 0.0062, and so
        p_wrap ≤ δ + q_S·2^-117.
      - **FIPS 204's average** acceptance, about 0.2, would give about
        2^-4200 per call.
    - **What remains assumed.** A-wrap is now [proved] given Theorem 4's
      hypothesis (Γ, δ, p0) and premise A-hint (p_ω bounded away from 1).
      Before 2026-12-10, it assumed a per-key lower bound on the whole
      acceptance probability. A base signer that stops before the counter
      wraps would remove p_wrap altogether, but FIPS 204 `Sign` does not stop.

In G5, the final key's signing sessions need (A, **t**) and one call to
hedged FIPS 204 `Sign` per accepted attempt. They also need the MPC simulator
S, which needs no secret.

**G6: embed the challenge.** B receives (ρ*, t1*, t0*) and access to H and
to a hedged signing oracle. It proceeds as follows.
- **Guess.** B guesses j* ∈ [R_set] uniformly. In setup candidate j*, it
  makes `coin` open ρ* and `keygen` open **t*** = t1*·2^d + t0*. For every
  other candidate, B runs FIPS `KeyGen` itself, with the challenge ρ* where
  that candidate shares j*'s `coin` run.
- **Openings.** B simulates every other opening as in G2.
- **Signing.** If the final key is candidate j*, B answers each signing
  session as in G5, in G4c's order. At phase-a time it samples (c~_s, u) and
  decides b from (A*, **t***). If b = 0, it opens c~_s. If b = 1, it queries
  its own signing oracle on M at once, and opens that signature's c~ in phase
  a and (z, h) in phase b. If the final key is another candidate, B has that
  key and signs by itself.
- **Forwarding.** B forwards A's H queries. B never programs H.

A's view is independent of j*. G3 makes every candidate an independent
FIPS 204 key, so the challenge has the same distribution as B's own keys.
Hence Pr[B wins] ≥ Pr[Win_5 ∧ final = j*] = Pr[Win_5]/R_set.
- **B's queries are a subset of Q.** B queries its oracle only on messages M
  of signing sessions, and those are in Q by the μ-agreement argument in G4.
- **B wins the base game.** If A wins with final = j*, then M* ∉ Q, so M* was
  never queried by B. And `Verify((ρ*, t1*), M*, σ*) = 1`. So (M*, σ*) wins
  EUF-CMA^{+t0} for B.
- **Status.** **[proved]**: the standard guessing argument. It is applied to
  the R_set candidates, which in G3 are drawn independently from the same
  distribution.

**Summing.** The bound is

    Pr[Win_0] ≤ ε_MPC + ε_key + ε_sim + ε_hedge + R_set · Adv^{EUF-CMA+t0}(B).   ∎

## 6. The classifier (ε_classify)

Take a run of G0 that A wins: σ* is accepted for M* with M* ∉ Q. Couple it
with G1 to G6 on the common probability space of Section 5. The classifier
assigns the run to the **first** case below that holds. The cases are
therefore ordered and disjoint, and K4 is the complement of the others, so
the classifier is total. **[proved]**: it is total and disjoint by
construction.

| Case | Condition | Charged to | Probability |
|---|---|---|---|
| **K0: named premise violation** | Some runtime premise fails in this run. Examples: P1 (more than t corruptions), P4 (multi-threaded tape), P5 (concurrent phases), P6 (continuation after an honest abort), P7 (`debug`, `audit`, `key` or `handover`, or S > 1), P9 (wrong `a_hat`), P10(a) to (d) (wrong c or c·t0, a second b on the same y, outputs from a corrupt member, a wrong encoding), P11 (μ not derived by the honest member), P12 (more than R_set setup runs), P15 (no unit entry in `a_hat`) | the named premise | 0 under the theorem's hypotheses; unbounded otherwise |
| **K1: MPC-distance event** | Bad_1: some product or opening check passes despite a nonzero error, a wrong delivered value or an inconsistent sharing (MPC note, Lemmas 2, 3 and 8) | ε_MPC (statistical part) | ≤ Σ (C_prod·ε_prod + C_open·2^-138) |
| **K2: key-distribution event** | Bad_3: A queried H at the KeyGen seed ξ ‖ k ‖ ℓ or at ρ′ ‖ · of a candidate. (A failed unit check is premise P15, so it falls under K0.) | ε_key | ≤ R_set·q_H·2^-255 |
| **K3: hash/ROM event** | Bad_5: an attempt's commitment point μ ‖ w1 was already defined; a later query or attempt hit a rejected attempt's point; such events in the base signer's hidden attempts; a query with prefix K; a repeated (rnd, μ) or ρ″; a counter wrap | ε_sim + ε_hedge | ≤ ε_sim + ε_hedge |
| **K4: base forgery** | none of K0 to K3 | Adv^{EUF-CMA+t0}_{ML-DSA-65}(B), via G6 | Pr[Win ∧ K4] ≤ R_set·Adv(B) + ε_PRG^tot |

Notes on the classifier.
- **Coupling.** On ¬(K0 ∨ K1 ∨ K2 ∨ K3), the runs of G0 and G5 coincide,
  apart from the computational PRG step. ε_PRG^tot is a distinguishing
  advantage, not an event, so it is carried as a hybrid distance and is not
  a case. With that caveat, the run is a G5 win. With probability 1/R_set
  it is a G6 run in which B wins (G6).
- **No μ-collision case is needed.** B's queries are a subset of Q, and the
  base game is message-level. A pair M* ∉ Q, M ∈ Q with μ(M*) = μ(M) is
  already a valid EUF-CMA^{+t0} forgery, so it belongs to K4 and to the base
  advantage. The same holds for any transcript or hash collision that
  produces a valid σ*.
- **Cases that cannot occur.** The whitepaper's `sec:proofplan` lists
  "subthreshold key reconstruction", "unsound or replayed partial
  contribution" and "abort-biased acceptance". On this route:
  - subthreshold key reconstruction is part of K1, since the MPC hides key
    shares;
  - unsound or replayed partial contributions are part of K1 or K0, since
    there are no partial contributions, only μ inputs, and a second phase b
    is K0;
  - abort-biased acceptance cannot occur: aborts truncate the i.i.d.
    attempts and are not a forging channel (G4).
- **The bound.** Summing the cases gives Theorem CR:

      Adv ≤ 0 (K0) + ε_MPC (K1, plus PRG) + ε_key (K2) + (ε_sim + ε_hedge) (K3) + R_set·Adv^{EUF-CMA+t0}(B) (K4).

## 7. Status summary

| Step | Result used | Its premises | Status |
|---|---|---|---|
| G0→G1, per phase | MPC theorem, security with abort | n = 2t + 1, static, single-threaded, no mixed circuits or private outputs, random sharings and bits only, A3/A3′/A4 | [proved, internal, unreviewed] |
| G0→G1, across phases and sessions | Lemma 10 and the reactive composition theorem of the MPC note | P5, P6′, A4 post-program check | [proved, internal, unreviewed] (2026-12-09) |
| Corrupt inputs are only μ | inspection of the program | P7 | [proved] |
| G1→G2 | custody-trees `lem:otheropen` | compile-time mask disjointness | [proved, internal] |
| G2→G3: key distribution | nibble rejection, ROM model of KeyGen and ExpandS | P8, P9, P14 | [proved] (classical ROM) |
| G3: view of t equals the pk+t0 game | Power2Round bijection | – | [proved] |
| G4, mask uniform | `centre_bijective` (Lean); F_P's random bits uniform | – | [proved] |
| G4, F = F^leak_Sign | rewriting | P8, P10 | [proved], given [tested] P8 |
| G4, μ agreement, Q | program comparison | P10, P11 | [proved] |
| G4, aborts cost 0 for EUF-CMA | i.i.d. attempts; retries are queries | P6 | [proved] |
| G4→G4b | custody-trees `thm:rej` (G1, G2), `lem:shift`, `lem:minent` | A has a unit (P15); ‖c·s‖∞ ≤ β | [proved, internal] (custody) |
| G4b→G4d | conditional-law argument and backward accounting (Section 5, written out) | as above | [proved, internal] (2026-12-09) |
| G4d→G5 | ROM freshness of ρ″ and ExpandMask (Section 5, written out) | hedged signing, P14, A-wrap | [proved, internal], given A-wrap (2026-12-09), which is proved from Theorem 4's hypotheses and A-hint (2026-12-10) |
| G6 | guessing over setup candidates | P12 | [proved] |
| Base assumption | EUF-CMA^{+t0} | P13 | [assumed] |
| EUF-CMA^{+t0} from MLWE + SelfTargetMSIS | Barbosa et al. 2023, Lemma 6 and Theorem 4 (ROM); KLS18 §4 (pk = (ρ, t1, t0)); template → FIPS 204 by hops F1–F8 (Section 2.3) | Theorem 4's hypotheses; A-hint | [proved] (ROM); F5, F8-ω [proved, internal] by instantiating their generic theorem (2026-12-10) |
| Concrete margin of t0 secrecy | – | – | [open] (O2) |
| QROM, ε_sim | custody-trees `thm:qrej`, `cor:qbatch` | P15′ (d = 0), P16 (cap) | forward and backward [proved, internal] (Section 4.1) |
| QROM ε_key, ε_hedge | AHU19 O2H, secret-prefix sets (Section 4.1) | – | [proved, internal] (2026-12-10) |
| QROM, the theorem | Barbosa et al. Theorem 2 instantiated; F1–F8 in the QROM (O3) | P13-Q, A-hint, P2-Q, A3′-Q | [proved, internal, unreviewed] relative to these (2026-12-10); the build meets P2-Q and A3′-Q's settings on one host (pq-tls, prng-256 patches; multi-host untested); P13-Q's reduction to MLWE + SelfTargetMSIS [proved, internal, on paper] |
| P10(a)–(c) | coordinator binding (Section 3.1) | P8′ [tested] | [proved], given P8′ |
| Classifier, total and disjoint | Section 6 | – | [proved] |

**Not formalized.** Theorem CR, its hybrids, thm:rej and the MPC theorem are
proved on paper only. Of the Lean results, the note uses only
`centre_bijective`, with `HyperInvertible` underneath the MPC theorem.
`fst_t4_exact` and `fst_t4_secure` are not used as proofs here. They assume
a Shamir-dealt key in a quorum of t points, members that input their true
shares, guaranteed delivery (FST-A12(a)), and a leak of (σ, κ) only. None
of these matches the dealerless committee program, which also opens c~ for
every rejected attempt.

## 8. Not covered

- **Profile P1** (coordinator or TEE-assisted nonce DKG): none of this note
  applies.
- **Adaptive corruption: covered by guessing, at a cost (2026-12-10).**
  Corruption in the theorem is static, before `coin`. An adversary that
  corrupts adaptively, up to t of one committee's n = 2t + 1 members, reduces
  to a static one as follows.
  - **The reduction.** It guesses a set G of t members up front and corrupts
    exactly G statically. It runs G's members honestly until the adaptive
    adversary corrupts one, then hands over that member's state, which it
    holds. Running a corrupt member honestly is allowed. It stops if the
    adversary corrupts a member outside G.
  - **Why the view is right.** If the final corrupt set is inside G, the
    adaptive adversary's view is exactly as in the real game. That happens
    with probability at least 1/C(n, t), independently of the view, since G
    is never revealed.
  - **The bound.** Adv^adaptive ≤ C(n, t)·Adv^static, for the whole bound
    of Theorem CR. **[proved]** (standard complexity leveraging; it needs
    no erasures).
  - **Numbers.** The factor costs log2 C(n, t) bits: 1.6 at n = 3, 5.1 at
    n = 7, 12.7 at n = 15, 28.2 at n = 31, 59.7 at n = 63, and 250.7 at
    n = 255. It is meaningful up to about n = 31. At n = 63 it eats about
    60 bits, and at the sampled-committee sizes (255, 1,447) it is
    vacuous: adaptive security there needs a different proof (for example,
    erasures with an equivocable sharing), which we do not have.
  - **Scope.** One committee and one key. Corruptions across epochs (a
    mobile adversary) and the custody trees are not covered.
- **Identifiable abort: not reachable without changing the MPC protocol.**
  malicious-atlas-party checks the products before each opening and aborts on
  a failed check without naming a culprit, and Lemma 3 of the MPC note gives
  security with abort only. Attribution would need a protocol with
  identifiable abort, for example with commitments and proofs per message,
  which `core/v1` does not run. What such a protocol must provide:
  - every message bound to its sender (signed or committed on a broadcast
    channel), so a deviation is evidence against one party;
  - a failed check that names a party. The product check here is on values
    every party contributes to, so a failure shows that someone deviated,
    not who;
  - the same for the preprocessing, or an abort there is again anonymous.
  We do not claim that any protocol in MP-SPDZ provides these. What exists instead:
  - an abort costs only liveness (P6, the attempt caps);
  - the per-μ and lifetime caps bound how many attempts an aborting
    minority can force;
  - members log which run aborted, but not who caused it.
- **Multi-threaded schedules and concurrent sessions** (P4, P5).
- **Binary mode** (branch `proto/binary-keccak`) and any binary-circuit or
  mixed-circuit configuration. The MPC theorem refuses them.
- **The `key` phase** (trusted dealer) and the **`handover` phase**.
  - Handover in particular would add custody-trees `prop:keycheck` (+Adv_MSIS)
    and a load lemma. The MPC note says the handover's openings are a
    function of the dealers' deviations, but this note has not checked how
    they compose with Theorem CR.
  - **Custody-tree resharing** and multi-epoch rotation are not covered.
- **S > 1 (parallel attempts).** custody-trees `cor:batch` gives the leakage
  bound, with an extra A_tot(q_H + A_tot)·2^-H∞. The opening sites and check
  counts change. **[argued]** extension, not part of the theorem.
- **Audit or debug mode**, and party-0 mask input.
- **Even n**, or corruption of more than t members.
- **An untrusted orchestrator** (P10), and members on separate machines.
  The prototype separates members by process only.
- **QROM** (O3); **strong unforgeability**; **side channels** (A9).
- **Liveness, fairness and guaranteed output delivery.** Attribution of
  aborts is above.

## 9. Issues found in the existing paper and notes

These are reported, not fixed. The paper is unchanged.

- **I1. `def:theufcma` and the committee route use different parameters.**
  The definition corrupts |C| ≤ t − 1 with a quorum S_w of a t-of-n scheme.
  The committee route has n = 2t + 1, |C| ≤ t, and the whole committee in
  every session. The letter t means three things in the paper: the
  threshold, (n − 1)/2, and the vector **t**.
- **I2. A1 and the first term of `eq:ledger` are wrong for this route.**
  `tab:assumptions` lists A1 as "Imported (FIPS 204)". The committee route
  publishes t0, so it reduces to EUF-CMA^{+t0} (or to ML-DSA's MLWE +
  SelfTargetMSIS proof with **t** public), not to black-box FIPS 204
  EUF-CMA. The custody-trees paper states this (`rem:boundary`); the
  whitepaper's `sec:committee` does not.
- **I3. `sec:committee` "Ledger" omits the rejected-attempt leakage.** It
  says the mask and rejection residuals "vanish by construction", and that
  the output is distributed as the idealized signer's.
  - That exactness concerns the released output only.
  - Rejected attempts open c~, which costs ε_sim, the custody-trees
    `thm:rej` term. This is nonzero and appears nowhere in the whitepaper's
    committee section.
  - The whitepaper's ε_rej ("rejection matches centralized") and
    custody-trees' ε_rej (leakage simulation) are different quantities with
    the same name.
- **I4. `tab:lean`'s "Security (sec:committee): corrupt view simulatable
  from (σ, κ)" overstates what applies.** `fst_t4_secure` models an envelope
  that outputs (σ, κ) only, for a Shamir-dealt key that members input. The
  committee program opens c~ per attempt, μ, validity bits and masked
  values, and uses dealerless keygen. The same applies to "Exactness …
  checked", which assumes guaranteed delivery and true input shares.
- **I5. DSB-3.1(ii), DSB-3.2 and DSB-3.3 in
  `design-space-boundary-theorems.md`.**
  - They justify the leak of κ by "signing time reveals it". The EUF-CMA game
    has no timing channel, so the claim needs a simulation argument. Here
    that argument is `lem:shift`, which needs t0.
  - "ε_classify reduces to FST-A1 via FST-T4(ii)" is false for the committee
    program: it opens c~ per attempt and publishes t0.
- **I6. ε_withhold is mis-specified for EUF-CMA.** The ledger's "log2 R bits"
  (`withhold_bound`) is a statement about the distribution of the released
  signature.
  - For unforgeability, signing retries cost nothing (G4).
  - Setup retries cost a **multiplicative** R_set on the base advantage, not
    an additive term (G6).
- **I7. The paper understates what each attempt opens.** "Per attempt the
  computation opens only the challenge seed c~ and the accept bit" omits the
  opened μ values, the validity bits and the masked values. custody-trees
  `lem:otheropen` shows these are harmless, but the sentence is inaccurate.
- **I8. The orchestrator is a trust premise that the paper does not state.**
  `run_committee_signing.py` shows four gaps:
  - **(a) No binding of c to c~.** Phase b's c, c·t0 and `ct0_ok` are public
    inputs that the orchestrator writes. Nothing in the MPC binds them to the
    c~ that phase a opened, and y persists on disk. A second phase b on the
    same y with c′ ≠ c gives z − z′ = (c − c′)·s1, which is key recovery if
    both attempts are accepted.
  - **(b) Outputs come from party 0 alone.** The orchestrator parses every
    opened value from **party 0's stdout only** (`run` returns `out0`): coin
    bits (ρ), keygen **t**, c~, the accept bit, z and h. A corrupt party 0
    could print a false ρ, giving an adversarially chosen A. Or it could
    print a false **t**, which gives a published pk whose key the adversary
    knows, and then forgeries are trivial. Taking each value by majority over
    the members' outputs would remove this, since honest outputs agree under
    F.
  - **(c) One process derives every μ.** μ is derived for every member by
    the one process (`member_checked_messages`, simulated).
  - **(d) a_hat comes from the parsed ρ.** `a_hat` is derived by the
    orchestrator from that parsed ρ.

  The whitepaper's `def:theufcma` and FST-D4 say the aggregator is
  untrusted. On this route the orchestrator is trusted (P10).

  **Resolved 2026-12-09.**
  - (a) and (b) are resolved by the binding at `6eb3a26` (Section 3.1).
  - (c) and (d) remain trusted in the prototype. In `core/v1` they are taken
    member-side (Section 3.1, P10′).
- **I9. The PRG term does not grow with the number of phases.** The MPC
  theorem's bound has one ε_PRG + ε′_PRG per phase. The reactive composition
  sums the per-phase bounds, so over A_tot attempts the PRG terms add up
  over all PRG instances. The whitepaper states one ε_PRG + ε′_PRG. This is
  minor, since the term is computational and depends on the number of
  instances.
- **I10. The network models differ.** The MPC note assumes a synchronous
  network. `def:theufcma` gives the adversary full control of scheduling,
  delivery, omission and duplication. These do not match. On this route,
  omission is covered only as an abort.
- **I11. The ledger's QROM setting is not reached.** The ledger's FST-A1
  is stated in the QROM, while `thm:rej`, and so this note, are classical-ROM
  only. The committee route therefore has no QROM statement at present.

- **I12. Lemma 8's term may be missing from the MPC theorem's bound.**
  Lemma 8 adds up to 1/|E| per check for inconsistent sharings. Its item 3
  says these "add at most 1/|E| per check to the bound of Lemma 2". The
  theorem's displayed bound C_prod·ε_prod + C_open·2^-138 does not show that
  addition for product checks. It is negligible, about 2^-138 per check, but
  the displayed formula should include it or say why it is absorbed. Theorem
  CR's ε_MPC inherits the formula as stated.

## 10. Open items

- **O1.** Done (Section 2.3, 2026-12-10). Barbosa et al.'s fixed proof
  (Theorem 4, ROM) runs on pk = (A, t). KLS18 was re-read and also takes t0
  public. The template-to-FIPS 204 step is hops F1 to F8. F1–F4, F6 and F7
  are proved in the classical ROM. F5 and the ω part of F8 are proved
  (internal) by instantiating Barbosa et al.'s generic, machine-checked
  FSwA theorem with the FIPS 204 IDS, under Theorem 4's hypotheses and
  premise A-hint. The instantiation is on paper, not mechanized.
- **O2.** Find out whether any concrete-security estimate for ML-DSA-65
  relies on t0 being secret.
- **O3.** A QROM version. Done relative to stated premises (2026-12-10,
  Section 4.1): proved (internal, unreviewed) given P13-Q, A-hint, P2-Q
  and A3′-Q. The build meets both settings since the pq-tls and prng-256
  patches (TLS 1.3, X25519MLKEM768, ML-DSA-65 certificates; ChaCha20 with
  32-byte seeds), tested on one host only.
  - **Done for ε_sim** (Section 4.1).
  - **Done for ε_key and ε_hedge** (Section 4.1, 2026-12-10), by the O2H
    theorem of AHU19, with square-root losses.
  - **P13-Q narrowed (2026-12-10), still [assumed].** Barbosa et al.'s
    Lemma 1 holds for quantum adversaries, and their Theorem 2 is the QROM
    form of Theorem 3 (a paper proof; only the ROM form is mechanized).
    Lemma 6 is a change of key format and Lemma 7's reductions run the
    adversary straight-line, so both hold for quantum adversaries on paper.
    Hop by hop in the QROM:
    - F5, F8-ω: the same instantiation with Theorem 2 in place of Theorem 3
      **[proved, internal]**, given A-hint;
    - F1, F4: ε_key^Q and ε_hedge^Q above **[proved, internal]**;
    - F6, F7: syntactic, as in the ROM **[proved]**;
    - **F3, the challenge (2026-12-10).** Take the challenge space of the
      identification scheme to be C = {0,1}^384, the c~ values, rather
      than B_τ. Resp and Verify compute c = SampleInBall(XOF(c~)) with the
      XOF oracle, which is fixed once sampled; for each fixed XOF the
      scheme is an operator IDS of the theorem's kind. Its quantities do
      not change: p0 is a bound for every c ∈ B_τ, so it holds whatever
      law c has; ε does not involve c; and the simulator draws c~ uniform
      and computes c the same way, so ζ_zk = 0 still holds. The signing
      oracle's reprogramming then acts on H(μ ‖ w1Encode(w1)) := c~ ← C,
      which is the theorem's form. No collision step is needed.
      SelfTargetMSIS is read for G = SampleInBall ∘ XOF ∘ H, as in the ROM
      row and the specification. **[proved, internal]**, given that reading.
    - **F2, the message (2026-12-10).** Take the template's message to be
      m := μ ∈ {0,1}^512. A reduction B against the scheme with message
      space {0,1}^512 runs the FIPS adversary A, simulates the μ oracle
      μ(·) = H(tr ‖ ·) itself with a 2q-wise independent function, which q
      quantum queries cannot tell from a random function (Zhandry, CRYPTO
      2012), and signs each M′ by querying its own oracle on μ(M′). A's
      forgery on a fresh M* is B's forgery on μ(M*). It is fresh unless
      μ(M*) = μ(M′_i) for a signed M′_i ≠ M*, a collision in a random
      function found with q_H + q_S + 1 queries. Zhandry's quantum
      collision bound for random functions makes that O((q_H + q_S + 1)³ ·
      2^-512). **[proved, internal]**, up to that cited bound. It treats
      the μ, c~ and mask calls of SHAKE256 as independent oracles, as the
      ROM rows F1 to F4 do.
    So P13-Q reduces, on paper, to quantum MLWE and SelfTargetMSIS (read for
    G as above) under Theorem 2's hypotheses and A-hint, with losses
    ε_key^Q, ε_hedge^Q and the O(q³·2^-512) collision term. No hop is left
    argued. P13-Q stays the named assumption because this reduction is
    internal and unreviewed, and A-hint is assumed.
- **O4.** Done 2026-12-09: Lemma 10 and the reactive composition theorem
  of the MPC note.
- **O5.** Mostly done (2026-12-10). The scalar pieces of P8 are checked
  exhaustively on the program's own code, and SHAKE256 against hashlib on
  every padding case (`check_circuit_pieces.py`). Left: the w1 encoding and
  the NTT and linear algebra, tested only by audit runs; and the MP-SPDZ
  compiler, which is trusted.
- **O6.** Done 2026-12-09 for (a) to (c) (Section 3.1). μ and `a_hat` are
  taken member-side in `core/v1`. The original options for removing P10(a)
  to (c) by mechanism were: Options:
  - bind c to c~ inside the MPC, or have each member compute c from its own
    copy of c~;
  - erase y after phase b;
  - take opened values by majority over members;
  - have each member compute its own μ and `a_hat`.

## References

- `docs/whitepaper/paper-lncs/paper.tex` (branch `paper/v3-formal`):
  `def:theufcma`, `as:all`, `thm:main`, `eq:ledger`, `tab:ledger`,
  `sec:proofplan`, `sec:committee`, `tab:lean`.
- [`malicious-committee-security.md`](malicious-committee-security.md):
  Lemmas 1 to 8, the theorem (security with abort), and the reactive
  composition.
- [`design-space-boundary-theorems.md`](design-space-boundary-theorems.md):
  DSB-3 (FST-T4, FST-A10 to A12).
- [`exact-mpc-mask-equivalence.md`](exact-mpc-mask-equivalence.md): the
  MAMA ExpandMask route, not this route. Its A2 is the model for P8.
- `formal/lean/LatticeAggregator/ExactMPC.lean`: `centre_bijective`,
  `withhold_bound`, `fst_t4_exact`, `fst_t4_secure`.
- `mpc/Programs/Source/mldsa65_sign_attempt.mpc` and
  `scripts/committee_signing/run_committee_signing.py`.
- Custody-trees paper (`docs/research/custody-trees/paper.tex`): `lem:shift`,
  `lem:minent`, `thm:rej`, `lem:otheropen`, `cor:batch`, `rem:boundary`,
  `thm:comp`, `thm:compq`, `prop:keycheck`.
- E. Kiltz, V. Lyubashevsky, C. Schaffner. A Concrete Treatment of
  Fiat-Shamir Signatures in the Quantum Random-Oracle Model. EUROCRYPT 2018.
- M. Barbosa et al. Fixing and Mechanizing the Security Proof of Fiat-Shamir
  with Aborts and Dilithium. CRYPTO 2023.
- J. Devevey, P. Fallahpour, A. Passelègue, D. Stehlé. A Detailed Analysis
  of Fiat-Shamir with Aborts. CRYPTO 2023.
- NIST FIPS 204, Module-Lattice-Based Digital Signature Standard, 2024.
