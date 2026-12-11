# Security of the Committee MPC Against a Malicious Minority

Status: internal proof note for `malicious-atlas-party.x`
(`mpc/mp-spdz-malicious-atlas/`). Date: 2026-10-01; reactive composition proved 2026-12-09. Review class: internal
automated analysis (see [`../reviews/README.md`](../reviews/README.md)). It has
not had independent external cryptographic review. It does not change any
criterion or blocker, and `no_single_secret_signing_path` stays `false`.

Each result carries a label:
- **[proved]** has a complete argument here;
- **[argued]** has an argument that follows a published proof but is not
  written out in full;
- **[assumed]** is taken as given;
- **[tested]** is backed only by runs and tests.

## Scope

The note covers the MPC layer only: what a malicious minority of committee
members can do to a program run with `malicious-atlas-party.x`. Its claim is
that the run reveals only what the program opens, and that every honest party
that finishes gets the program's correct outputs. The program is
[`mpc/Programs/Source/mldsa65_sign_attempt.mpc`](../../mpc/Programs/Source/mldsa65_sign_attempt.mpc),
in every phase: `coin`, `keygen`, `key`, `handover`, `a`, `b`.

It does not argue that the program's openings are safe to reveal, for
example the `c~` and accept bits of rejected attempts. That is a property of
the program, pinned by the static transcript audit in
`script_tests/test_committee_signing_prototype.py`. See
[What this note does not establish](#what-this-note-does-not-establish).

## Setting

- **Parties and corruption.** There are n parties, and the threshold is
  t = (n - 1) / 2, so n = 2t + 1 and n is odd. That covers every run so far
  (n = 3, 7, 15, 31, 63). The adversary corrupts up to t parties before the
  run (static corruption) and makes them deviate arbitrarily. The network is
  synchronous, over private and authenticated point-to-point channels (TLS in
  MP-SPDZ). Privacy is needed: honest dealers send shares and pairwise seeds to
  honest recipients over them (corrected 2026-12-10; "authenticated" only before).
- **Sharing.** Values are degree-t Shamir sharings over F_q, q = 8380417, at
  evaluation points 1 … n. The adversary corrupts a set C with |C| ≤ t, so
  there are at least t + 1 honest parties.
- **The value of a sharing.** Fix the canonical set H₀ of the t + 1
  lowest-indexed honest parties. The *value* of a sharing is the constant
  term of the degree-t polynomial through the shares of H₀. Corrupt parties'
  shares never change it.
- **Consistency.** A sharing is *consistent* if all honest shares, not only
  those of H₀, lie on one degree-t polynomial.
  - When |C| = t, every sharing is consistent, because H₀ is all the honest
    parties.
  - When |C| < t, a corrupt dealer can deal an inconsistent sharing.
    Lemma 8 shows that such a sharing is caught as soon as it is opened,
    multiplied or used in a check.
  - Linear combinations of consistent sharings are consistent.
- **Extension field.** E = F_q[X]/(X^6 - 7). It is a field, because
  6 | q - 1 and 7 is neither a square nor a cube mod q (checked in
  `script_tests/test_committee_malicious_model.py`). |E| = q^6 ≈ 2^138.
- **Target.** F_P is the ideal functionality of program P with
  (non-unanimous) abort:
  - It takes the parties' inputs; corrupt parties choose theirs freely.
  - It evaluates P, and releases the values P opens, in order, first to the
    adversary.
  - The adversary may then stop any honest party from receiving anything
    further. A party that is stopped outputs abort.

## The protocol, as implemented

1. **Multiplication.** It is MP-SPDZ's semi-honest ATLAS. Each party masks its
   degree-2t product share with a double sharing ([r]_t, [r]_2t). A rotating
   king reconstructs the masked value and reshares it at degree t. Inner
   products work the same way with a local sum. Every product (x, y, z) and
   every inner product is recorded in a per-thread store.
2. **Randomness.** Random sharings come from MP-SPDZ's hyper-invertible
   extraction (`Shamir::get_randoms`).
   - Random bits come from squares: open r^2 and set
     b = (r / sqrt(r^2) + 1) / 2.
   - Bits made from parties' inputs are disabled
     (`bit_generation_threshold = 0`), because nothing would check that they
     are bits.
3. **Openings.** Openings go through a king (MP-SPDZ `IndirectShamirMC`):
   t + 1 parties send their share to party 0, which sends the value to all.
   Every opened (share, value) pair is recorded (`CheckedShamirMC`).
4. **Product check** (`MaliciousAtlas::verify`), over the N products recorded
   since the last check (an inner product of length ℓ counts as ℓ entries):
   - Draw a random padding product (r, s, r s) in E.
   - Draw coefficients θ_j in E from a PRNG seeded with the hash of a coin.
   - Form the claim ⟨X, Y⟩ = Z, where X = (r, θ_1 x_1, …), Y = (s, y_1, …)
     and Z = r s + Σ θ_j z_j.
   - Compress it L = ⌈log_8(N + 1)⌉ times with fan-in m = 8. In each level:
     - split X and Y into m parts and interpolate the degree-(m - 1) vector
       polynomials f and g through the parts;
     - compute h(1) … h(m - 1) and h(m + 1) … h(2m - 1) as inner products,
       and set h(m) = Z - Σ_{i<m} h(i);
     - draw a coin ρ ∉ {1, …, m}, and replace the claim by
       (f(ρ), g(ρ), h(ρ)).
   - Open the last X, Y, Z with full error detection and check Z = X Y.
5. **Opening check** (`MaliciousAtlas::verify_openings`), over all values
   opened since the last check:
   - Draw a coin and expand coefficients θ_i ∈ E from it.
   - Open the share combination Σ θ_i [v_i] with full error detection
     (`MaliciousShamirMC`: all n shares must lie on one degree-t polynomial).
   - Each party compares the result with Σ θ_i v_i, computed from the values
     it received.
6. **Coins.** A coin is K = 6 random sharings, opened with full error detection.
   The check's own products and randomness come from a separate ATLAS instance
   with small preprocessing batches.
7. **Placement.** MP-SPDZ calls `protocol.check()` before and after every
   opening instruction (`SubProcessor::POpen`; `nthreads ≥ 1` in every
   schedule), and `check()` runs steps 4 and 5. Openings inside
   preprocessing (the squares behind random bits) are not instructions, so
   they are verified at the next check.

Any failed check, inconsistent opening or failed square root makes that
party abort.

## Results

**Lemma 1 (additive errors) [proved, given A3′ and A4].** Let the adversary
deviate in any way during a multiplication or inner product whose inputs are
sharings with values x and y. Then the recorded output is a sharing of
x y + e. The error e is a function of the adversary's view and its choices,
and the adversary's view of the multiplication is independent of the honest
parties' secrets. (For inner products, read ⟨x, y⟩ for x y.)

*The construction, as implemented* (`Protocols/Atlas.hpp` at MP-SPDZ
`6a2256e`):

- **Double sharings** (`get_double_sharing`). Each party seeds one PRNG and
  copies it, so it deals the same value x_k twice: once at degree t and once
  at degree 2t. Both batches are extracted with `get_randoms(G, 0)`, that is,
  with the **square** n × n matrix A of Lemma 5's construction taken with
  t = 0, so A[i][k] is the Lagrange basis on nodes 0, …, n − 1 evaluated at
  n + i. So each batch of n dealings gives n double sharings
  ([r_i]_t, [r_i]_2t), and the batch size is a multiple of n (asserted).
- **Multiplication** (`prepare`, `exchange`, `finalize_mul`). For product j,
  each party sends its share of x y + r_j at degree 2t to the king
  `next_king`, which increases by one per product, mod n.
  - The king reconstructs e_j from all n shares and reshares it at degree t
    (`ShamirInput`).
  - The output is [e_j]_t − [r_j]_t.
  - Double sharings are taken one per product, so n consecutive products use
    exactly one batch's n masks, and each party is king for exactly one of
    them.
- **Coefficient randomness** (`ShamirInput::add_mine`; seeds from
  `PairwiseKeyInput::maybe_init` in `SemiInput.hpp`).
  - A dealer's degree-d sharing (d = t or 2t) is fixed by its value and the
    shares of d designated recipients.
  - Those d shares come from pairwise PRNGs, freshly seeded per
    `ShamirInput` instance and sent to each recipient over TLS.
  - The passed-in G supplies only the value.
  - So an honest dealer's degree-2t polynomial is uniform among all
    degree-2t polynomials, and its degree-t and degree-2t sharings have
    independent coefficients.

*Claim (hyper-invertibility).* Every square submatrix of A is invertible.

*Proof.* Take k rows R and k columns C, and suppose A_{R,C} v = 0. Extend v by
zeros outside C to v′ ∈ F_q^n, and let p be the polynomial of degree
≤ n − 1 with p(k′) = v′_{k′} on the nodes. Then p vanishes at the n − k nodes
outside C and at the k points n + i for i ∈ R. These n points are distinct,
since q > 2n, so p = 0 and v = 0. ∎

The claim is machine-checked for all n in
`formal/lean/LatticeAggregator/HyperInvertible.lean`
(`mpspdz_hyper_invertible`). It was also checked numerically on the exact
formula, for every square submatrix at n = 3 to 11.

*Proof of the lemma.*

1. **Privacy of the masks, jointly and at the level of polynomials.**
   - Fix a batch, the corrupt set C (|C| ≤ t), n − t honest dealers H, and
     the at most t rows S whose products have corrupt kings.
   - Write G_k for dealer k's degree-2t masking polynomial (its coefficient
     vector). Then the masking polynomials of the rows in S are
     R_S = A_{S,H} G_H + A_{S,C} G_C.
   - **The adversary's knowledge.** It knows G_C (it dealt or chose those
     sharings) and the t corrupt points of each G_h.
   - **Honest dealers' polynomials.** By the coefficient-randomness fact
     above and A3′, each G_h is uniform among degree-2t polynomials and
     independent of the others. So its values at the t + 1 honest points are
     uniform given its t corrupt points.
   - **The masks at honest points.** At the honest points,
     R_S = A_{S,H} G_H + (known). A_{S,H} has full row rank |S| by the claim,
     because |S| ≤ t < n − t = |H|. So the honest-point values of the |S|
     masking polynomials are jointly uniform, given everything the adversary
     knows.
   - **The masks of products with honest kings** are never sent to the
     adversary.
2. **The view is independent of the secrets.**
   - **Corrupt kings.** In a batch, the corrupt kings together receive, for
     each j ∈ S, the honest parties' shares of the degree-2t polynomial
     P_j + R_j, where P_j is the product polynomial of the honest shares.
   - By step 1, the honest-point values of the R_j are jointly uniform and
     independent of the P_j. So the received share vectors are jointly
     uniform and independent of the honest secrets. In particular each
     reconstructed value u_j = x y + r_j^{(2t)} is uniform.
   - **Honest kings.** For a product with an honest king, the adversary
     receives only its shares of a fresh degree-t resharing, which are
     uniform by Shamir privacy.
   - **Across batches.** Batches use independent dealings.
3. **The output is x y plus an error the adversary knows.** Write the
   adversary's deviations as offsets: let ε_c be what corrupt party c sends
   to an honest king minus its correct share.
   - **Honest king.** The king reconstructs
     e_j = x y + r_j^{(2t)} + Σ_{c∈C} λ_c ε_c, where the λ are the public
     reconstruction coefficients. It reshares this honestly.
   - **Corrupt king.** The king reshares any value e′_j of its choice. With
     n = 2t + 1, the honest shares fix a value, so the resharing has a
     well-defined value e′_j.
   - **Double sharings.** For both kinds of product, a corrupt dealer may
     deal different values at degree t and at degree 2t.
     - At degree t, the t + 1 honest shares fix the value x_c^{(t)}.
     - At degree 2t they do not: 2t + 1 points are needed, and the honest
       parties hold t + 1. So we **fix one completion** of each corrupt
       degree-2t dealing, the polynomial through its honest shares and some
       choice of shares at the corrupt points, and let x_c^{(2t)} be its
       value. Then
       r_j^{(2t)} − r_j^{(t)} = Σ_{c∈C} A[j][c] (x_c^{(2t)} − x_c^{(t)}) =: d_j.
     - u_j and d_j below each depend on this convention, but the error e_j''
       does not, because the convention enters u_j and d_j with opposite
       signs. Equivalently, the error is defined directly as
       e_j'' = (king's reconstruction) − r_j^{(t)} − x y for an honest king,
       and e_j'' = e′_j − r_j^{(t)} − x y for a corrupt king.
   - **Result.** Let d_j = r_j^{(2t)} − r_j^{(t)}, which the adversary
     knows. The output [e_j]_t − [r_j]_t has value x y + e_j′′, where:
     - **honest king:** e_j′′ = Σ_{c∈C} λ_c ε_c + d_j;
     - **corrupt king:** e_j′′ = e′_j − u_j + d_j. Here u_j = x y + r_j^{(2t)}
       is the masked value that king reconstructs, and e′_j is what it
       reshares. Indeed e′_j − r_j^{(t)} = (e′_j − u_j) + u_j − r_j^{(t)}
       = x y + (e′_j − u_j + d_j).

     In both cases e_j′′ is a function of the adversary's view and its
     choices (u_j is in the view of the corrupt king). By step 2 that view
     is independent of the honest secrets. A simulator can therefore sample
     the u_j uniformly and read off e_j′′ from the adversary's messages with
     these two formulas. This is the additive-error property that Genkin et
     al. (STOC 2014) and ATLAS (CRYPTO 2021) rely on. ∎

*What the proof depends on in the code* (recorded in A4):

- **The t = 0 extraction is safe only because** each mask is opened to a
  single party, the king, and the king rotates once per product over
  batches of exactly n.
- **A change would need a new proof:** a change to two kings per product,
  batches that are not a multiple of n, or masks reused across products.

**Lemma 2 (product check soundness) [proved].** Suppose some product
recorded since the last check has a nonzero error. Then the product check
passes with probability at most

    ε_prod(N) = (1 + 2 (m - 1) L) / (|E| - m),   L = ⌈log_8(N + 1)⌉,

over the coins. This assumes the coins are uniform and hidden until opened,
and that the θ_j are uniform (assumptions A1, A3).

Proof.
- **Combination.** Let e_0 be the padding's error and e_j the product
  errors. The claim's error is e_0 + Σ θ_j e_j. If some e_j ≠ 0 with
  j ≥ 1, it is zero with probability 1/|E| over θ_j. If only e_0 ≠ 0, it is
  e_0 ≠ 0.
- **One level.** Let H = ⟨f, g⟩ be the true degree-(2m - 2) polynomial; its
  values at 1 … m sum to the true ⟨X, Y⟩. Let h' be the polynomial fixed by
  the parties' values h(1) … h(2m - 1), errors included; these are fixed
  before ρ is opened. If the claim is false, then Σ_{i ≤ m} h'(i) = Z ≠
  Σ_{i ≤ m} H(i), so h' ≠ H. Two distinct polynomials of degree at most
  2m - 2 agree on at most 2m - 2 points. So the new claim, h'(ρ) =
  ⟨f(ρ), g(ρ)⟩, is true with probability at most (2m - 2)/(|E| - m), with ρ
  uniform outside {1, …, m}.
- **Last claim.** It is opened with full error detection (Lemma 4), so the
  check Z = X Y is exact.
- A union bound over the combination and the L levels gives ε_prod. ∎

For N ≤ 2^21 - 1 products, L ≤ 7 and ε_prod ≤ 99 / (|E| - 8) ≈ 2^-131.4.
For N ≤ 2^24 - 1, L ≤ 8 and ε_prod ≤ 113 / (|E| - 8) ≈ 2^-131.2. The largest
check in the program, phase a's before c~, records 2,527,680 products with
the default parity theta (8 levels), and 1,452,480 with the XOR theta
(7 levels).

**Lemma 3 (opening check soundness) [proved].** Suppose an honest party
received, since the last check, a value v_i that differs from the value u_i
of the recorded sharing. Then that party's opening check passes with
probability at most 1/|E| ≈ 2^-138, over θ.

Proof. The combination is opened with full error detection, so the party
gets Σ θ_i u_i (Lemma 4). It compares that with Σ θ_i v_i, and the two
differ unless Σ θ_i (v_i - u_i) = 0. The v_i and u_i are fixed before the
coin is opened. Some v_i - u_i is nonzero, so that sum is zero with
probability 1/|E|. ∎

A corrupt king that sends different values to different honest parties is
caught by every honest party that received a wrong value. The others may
continue. That is the non-unanimous abort in F_P.

**Lemma 4 (openings with full error detection) [proved].** Every opening
with full error detection (`MaliciousShamirMC`) either aborts or returns the
value of the sharing.

Proof. All 2t + 1 = n shares must lie on one degree-t polynomial. The t + 1
honest shares already fix it, so a corrupt share either lies on it, which
changes nothing, or makes the party abort. ∎

**Lemma 5 (coins) [proved, given A3′].** A coin is uniform in E, and the
adversary learns nothing about it before it is opened. It is opened
correctly, or honest parties abort.

*The construction, as implemented* (`Protocols/Shamir.hpp`, `get_hyper` and
`get_randoms`):

- In each batch, every party k ∈ {0, …, n − 1} deals a degree-t Shamir
  sharing [x_k] of a value from its `secure_prng` (`ShamirInput`,
  `add_from_all`).
- The batch outputs the n − t sharings [r_i] = Σ_k M[i][k] · [x_k], for
  i = 0, …, n − t − 1, where M[i][k] = Π_{j≠k} (n + i − j)/(k − j).
  This is the Lagrange basis on the nodes 0, …, n − 1, evaluated at the
  points n + i. So for any vector v, (M v)_i = p_v(n + i), where p_v is the
  unique polynomial of degree ≤ n − 1 with p_v(k) = v_k.
- A coin is K = 6 such sharings, read as one element of
  E = F_q[X]/(X^6 − 7). It is opened with full error detection.

*Claim (column invertibility).* For every set H of n − t columns, the square
submatrix M_H is invertible.

*Proof.* Suppose M_H v = 0. Extend v to a vector in F_q^n by zeros on the t
columns outside H. Then p_v vanishes at those t nodes, and at the n − t
points n, …, 2n − t − 1, because (M v)_i = p_v(n + i) = (M_H v)_i = 0. These
are n distinct points of F_q, since q > 2n. A polynomial of degree ≤ n − 1
with n roots is zero, so v = 0. ∎

This is the property of hyper-invertible matrices (Beerliová-Trubíniová and
Hirt, TCC 2008) that the lemma needs.

*Machine-checked.* `formal/lean/LatticeAggregator/HyperInvertible.lean` proves
the stronger statement that every square submatrix is invertible, with
MP-SPDZ's entry formula and the `Z_q` instance (`mpspdz_hyper_invertible`,
for n + m ≤ q). Its axioms are `propext`, `Classical.choice` and
`Quot.sound` only.

*Proof of the lemma.*

- **Set-up.** Let C be the corrupt set, with |C| ≤ t, and fix any n − t
  honest parties H. Their values x_H are independent and uniform. Here we
  model each `secure_prng` output as uniform; that modelling is
  assumption A3′.
- **The adversary's view is independent of x_H.** Before choosing its own
  inputs x_C, the adversary sees at most t shares of each honest sharing.
  By Shamir privacy (`formal/lean/LatticeAggregator/Shamir.lean`,
  `fiber_card`, machine-checked), those shares are uniform and independent
  of x_H. So its view, and any inputs x_C it then chooses (rushing
  included), is independent of x_H.
- **Each dealt sharing has a value.** With n = 2t + 1, the t + 1 honest
  shares of every dealt sharing, including the corrupt ones, lie on exactly
  one degree-t polynomial. The value x_k of each sharing is its constant term
  (Setting).
- **The outputs are uniform.** By linearity, the output sharings have values
  r = M_H x_H + M_C x_C. M_H is invertible, and x_H is uniform and
  independent of (view, x_C). So r is uniform in F_q^{n−t} and independent
  of the adversary's view.
- **The adversary's shares tell it nothing.** The corrupt parties' shares
  of [r] are fixed linear functions of their shares of the [x_k]. These are
  part of the view, which is independent of r.
- **Hence the coin is uniform.** A coin's K = 6 coordinates are uniform and
  independent, from one batch or across independent batches. So the coin is
  uniform in E, and hidden until it is opened.
- **Correct opening.** By Lemma 4, the opening with full error detection
  returns the value or makes honest parties abort. ∎

*Scope.* This covers random sharings used as coins and as check randomness.
Random bits are made from these sharings by squaring (Section 2), and Lemma
7 (a) covers what their openings reveal.

**Lemma 6 (what a check reveals) [proved].** Assume every check before this
one passed. Then what a passing check reveals can be simulated from the
coins and the values the program has already opened.

Proof.
- **Product check.** The final X and Y are uniform in E and independent of
  everything else. The padding sits at position 0, with coefficient 1 in the
  combination. At every level, position 0 is in part 0 at index 0, so it is
  multiplied by the Lagrange basis value L_1(ρ), which is nonzero because
  ρ ∉ {1, …, m}. So X = c·r + (rest) for a nonzero public c and a uniform r,
  and the same holds for Y with s. A passing check has Z = X Y. The h values
  are never opened.
- **Opening check.** It reveals Σ θ_i u_i. The u_i are values the program
  opens, so this is a public linear function of values already released.
- **Coins.** They are uniform. ∎

**Lemma 7 (nothing leaks before detection) [proved, given Lemma 1].** The
adversary can see only the following values before a deviation is detected,
and each is independent of the honest secrets:
- (a) A value delivered for an opened r^2 behind a random bit. It is r^2
  plus offsets the adversary chose: an error in the squaring (Lemma 1), or a
  wrong value from a corrupt king. So it is a function of r^2 and of data
  the adversary already has. It reveals nothing about the sign of r, and so
  nothing about the bit, because sign(r) is uniform and independent of r^2
  when r is uniform and nonzero. The square root succeeding or failing
  depends on the delivered value only. Garbage bits made from wrong squares
  are never opened before the next check.
- (b) A value opened by an instruction that the check before it passed. By
  Lemmas 2 and 3, all products and openings before it are correct except
  with probability ε, so it is the honest program's value.
- (c) What the checks reveal (Lemma 6).

Proof. Openings in preprocessing are only the squares (a). Every opening
instruction runs `check()` first, which covers (b). The check after it
verifies the values it just opened before the program uses them, so
equivocated or wrong values never reach control flow. Checks reveal only
(c). ∎

**Lemma 8 (inconsistent sharings are caught) [proved].** Let W ⊂ F_q^H be
the code of degree-t share vectors at the honest points (H the honest set),
extended to E coordinate-wise. Suppose a sharing whose honest share vector u
is not in W is opened, multiplied, or recorded in an opening.

1. **A full-error-detection opening of it aborts every honest party.**
   Honest parties send their true shares, so every honest party receives a
   vector that contains u restricted to H, and u is off W. No choice of
   corrupt shares puts it on a degree-t polynomial. (This is Lemma 4's
   check, `MaliciousShamirMC::reconstruct`, which now fails at an honest
   point.)
2. **The opening check catches it,** except with probability at most 1/|E|.
   The check opens Σ θ_i [v_i] with full error detection. Its honest share
   vector is Σ θ_i u_i. Consider the quotient E^H / W.
   - If u_k ∉ W, then for fixed θ_i (i ≠ k) at most one value of θ_k makes
     Σ θ_i u_i ∈ W. If θ and θ′ both did, then (θ − θ′) u_k ∈ W, and θ − θ′
     is invertible in E, so u_k ∈ W.
   - θ_k is uniform in E (A3, Lemma 5), so the opened combination is off W,
     and item 1 applies, except with probability 1/|E| = 2^-138.
3. **The product check catches it,** except with probability at most
   ε_8(L) = (2 + 3 (m - 1) L) / (|E| - m) per check. *(Repaired 2026-10-17. The earlier
   argument covered X only. Y carries no θ, and an inconsistency in Z, or in the check's
   own h values, enters through interpolation values that can vanish at allowed ρ.)*
   Let π : E^H → E^H / W be the quotient map. It is E-linear, and a sharing is consistent
   exactly when π of its honest share vector is 0. The final X, Y, Z are opened with full
   error detection, so by item 1 an inconsistency is caught unless π of the final X, Y and
   Z are all 0.
   - **X.** Final X = Σ_j θ_j a_j(ρ) x_j + a_0(ρ) r. Each a_j(ρ) is a product of Lagrange
     basis values at ρ_ℓ ∉ {1, …, m}, so it is nonzero. If π(x_j) ≠ 0, then for any fixed
     ρ and θ_i (i ≠ j), at most one θ_j makes π(final X) = 0. The x_j are recorded before
     θ is drawn, and X is computed from them locally, so this is at most 1/|E|.
   - **Y.** Final Y = Σ_j b_j(ρ) y_j + b_0(ρ) s, with b_j(ρ) = ∏_ℓ L_{d_ℓ(j)}(ρ_ℓ), where d_ℓ(j)
     is the index of the part that holds position j at level ℓ (the digits of j in the
     zero-padded mixed radix of the compression). Distinct j have distinct digit tuples,
     so the b_j are distinct products of Lagrange basis polynomials: a tensor basis, hence
     linearly independent. So π(final Y) = Σ_j b_j(ρ) π(y_j) is a nonzero polynomial in
     (ρ_1, …, ρ_L) of degree at most m - 1 in each variable whenever some π(y_j) ≠ 0. Its
     coefficients are fixed before the ρ's are drawn. With each ρ_ℓ uniform on
     E \ {1, …, m}, it vanishes with probability at most L (m - 1)/(|E| - m)
     (Schwartz–Zippel, one variable at a time).
   - **Z.** Z_0 = c_0 + Σ_j θ_j z_j, so if some π(z_j) ≠ 0, then π(Z_0) ≠ 0 except for at most
     one θ_j (1/|E|). At level ℓ, Z_ℓ = Σ_{i=1}^{2m-1} L_i(ρ_ℓ) h_ℓ(i), with
     h_ℓ(m) = Z_{ℓ-1} − Σ_{i<m} h_ℓ(i). So π(Z_ℓ) = Σ_i L_i(ρ_ℓ) w_i, with w_i = π(h_ℓ(i)) for
     i ≠ m and w_m = π(Z_{ℓ-1}) − Σ_{i<m} π(h_ℓ(i)). The L_i form a basis, so this
     polynomial in ρ_ℓ is zero only if every w_i = 0. That forces every π(h_ℓ(i)) = 0 for
     i ≠ m and then π(Z_{ℓ-1}) = 0. Hence:
     - an inconsistency carried from level ℓ - 1 survives level ℓ except with probability
       at most (2m - 2)/(|E| - m) over ρ_ℓ;
     - so does one newly put into the h_ℓ(i), even by a corrupt king that has seen θ and
       ρ_1 … ρ_{ℓ-1}, because the w_i are fixed before ρ_ℓ is opened.

     The roots of L_m at allowed ρ are inside this count. Over L levels this is at most
     1/|E| + L (2m - 2)/(|E| - m).
   - **Total.** By a union bound, ε_8(L) ≤ 2/|E| + 3 (m - 1) L/(|E| - m) ≤ (2 + 3 (m - 1) L)/(|E| - m).
     Lemma 2 itself is unchanged, since its argument concerns the values defined by H₀.
     A check is therefore passed despite a value error or an inconsistency with
     probability at most
     ε_prod(N) + ε_8(L) ≤ (3 + 5 (m - 1) L)/(|E| - m). For m = 8 that is 2^-129.85 at
     L = 8 and 2^-130.04 at L = 7 (prime field, |E| = q^6), and about 2^-120 at L = 7 for
     the binary circuit with |E| = 2^128.
   - *Lean.* All three items are machine-checked in `CommitteeChecks.lean`, with only
     the standard axioms: items 1 and 2 and the descent W ⊗ E ∩ F_q^H = W; and this item
     (`item3_X`, `item3_Y`, `item3_Z`, `item3_total`), together with Lemma 2 in
     `check_total_eps` = (3 + 5 (m - 1) L)/(|E| - m). The Y bound is proved level by level
     (`level_count`), which gives the same constant as the tensor-basis argument above. The
     Lean statements also cover inconsistent padding (r with X, s with Y, c_0 with Z). The
     Z argument needs the 2m - 1 interpolation points to be distinct in E.

*Why corrupt shares cannot repair it.* All three detections are decided at
the honest points alone. A vector off W at the honest points is off the
degree-t code whatever the corrupt coordinates are.

*Consequences for Lemmas 1, 4 and 5.*

- **Lemma 5 and Lemma 1, step 1** already use a set H of n − t honest
  dealers, a subset of the honest parties, so they hold for |C| < t.
- **Lemma 1, step 2.** The honest points of a degree-2t masking polynomial
  number n − |C|, which is exactly the polynomial's degrees of freedom left
  after its |C| corrupt points. So its honest-point values are uniform given
  the corrupt points, as before.
- **Lemma 4** holds verbatim for consistent sharings. For inconsistent ones,
  item 1 applies.

**Theorem (security with abort) [proved, given A3, A3′ and A4; not externally reviewed].** Let n = 2t + 1, and let A
corrupt at most t parties, statically and maliciously. Let P be any phase of
`mldsa65_sign_attempt.mpc`, compiled with `-P 8380417`. P uses no mixed
circuits and no private outputs, and its only preprocessing is random
sharings and random bits. Then running P with `malicious-atlas-party.x`
securely computes F_P with abort. Other programs are covered when they meet
the same conditions; programs that use other preprocessing have not been
checked. The
statistical distance between the real run and the ideal one is at most

    C_prod · (ε_prod + ε_8) + C_open · 2 · 2^-138 + ε_PRG + ε_PRG′,

where C_prod and C_open count the product checks and opening checks that
ran (corrected 2026-10-17 to include Lemma 8: ε_8 per product check, items 3, and 2^-138
per opening check, item 2), and ε_PRG is the advantage against the PRNG that expands the θ
coefficients.

*Proof.* We give a simulator S and a sequence of hybrids. Throughout, n = 2t + 1, C is the corrupt set with |C| ≤ t, and every sharing has a well-defined value fixed by the t + 1 honest shares (Setting). "Opening instruction" means a `POpen` of the program; every one is preceded and followed by `check()` (A4: `SubProcessor::POpen`, run because every schedule has `nthreads ≥ 1`).

**The simulator S.** S runs A and plays the honest parties towards it. It never holds the honest parties' inputs. It runs the honest parties' code on **dummy inputs** (zero) with honestly sampled randomness, including the honest dealers' double sharings, which are masks and not secrets. This lets it compute every error e_j from honest shares it holds. It keeps the corrupt parties' shares of every sharing, because it sees every message A sends and chooses every message A receives. It also keeps a flag `bad` and, for each multiplication j, the error e_j defined in Lemma 1.

1. *Random sharings, coins and random bits.*
   - S deals uniform shares to A on behalf of honest dealers and receives A's dealings, as in Lemma 5. It then knows the corrupt shares of every extracted sharing.
   - **Coin.** S does not fix the honest dealers' values in a checker batch in advance. When a coin is opened, S samples its value uniformly in E, which Lemma 5's joint uniformity allows for any set of opened outputs of a batch. For each of its K coordinates, S sends A honest shares on the degree-t polynomial through the corrupt shares and that value.
   - **Random bit.** For the opened square behind a random bit, S samples a uniform nonzero r and delivers r^2 plus the offset that A's messages add, which S computes from Lemma 1's error formulas (Lemma 7 (a)).
2. *Inputs.*
   - **Honest input.** S deals uniform shares to A.
   - **Corrupt input.** S reads the value fixed by the t + 1 honest shares that A sent to the honest parties, and sends it to F_P as that party's input.
3. *Multiplications and inner products.* S plays Lemma 1, with these messages:
   - **Corrupt king.** S sends the corrupt king the dummy run's honest shares of the degree-2t masked product. These are uniform, and jointly so within a batch (Lemma 1, step 2). It receives A's resharing and computes e_j = e′_j − r_j^{(t)} − x y from the dummy run's values, using the fixed completion of Lemma 1, step 3.
   - **Honest king.** S runs the honest king on the received shares and computes e_j = (reconstruction) − r_j^{(t)} − x y from the dummy run. It sends A shares of the dummy resharing, which are uniform.
   - **Why the dummy run is valid.** e_j is the same function of A's view and A's messages in the dummy run as in the real one, because it does not depend on the honest secrets (Lemma 1, step 3). By Lemma 1, step 2, A's view has the same distribution in both.
   - **The flag.** If any e_j ≠ 0, S sets `bad`.
   - **Inconsistent sharings.** S plays every honest party, so it sees when
     a corrupt dealer, or a corrupt king's resharing, gives the honest parties
     shares off one degree-t polynomial. That can happen only when |C| < t.
     Such a sharing has the value fixed by H₀, and by Lemma 8 it causes an
     abort at the next check that touches it. S marks it, and sets `bad`
     when it is first opened, multiplied or recorded. That reproduces the
     real abort except with the probability that Lemma 8 bounds.
4. *Opening instructions.* Openings go through party 0 (`IndirectShamirMC`): parties 0, …, t send their shares, weighted by `rec_factor`, to party 0, which sums them and sends the result to all. Kings rotate only in multiplications. S gets the value v from F_P, which releases opened values to the adversary in program order.
   - **Party 0 honest.** S receives the corrupt shares that parties 1, …, t send to party 0. It computes δ = Σ_{c ∈ C ∩ {1..t}} rec_factor_c · (sent_c − correct_c), where correct_c is the corrupt share S already holds. S sends v + δ to every corrupt party, which is what the honest king delivers in the real run. If δ ≠ 0, S sets `bad`; every honest party received v + δ and fails the next opening check.
   - **Party 0 corrupt.** S sends A the honest shares of parties 1, …, t on the degree-t polynomial through the corrupt shares and v.
   - **Equivocation.** If a corrupt party 0 sends an honest party a value other than v, S records that party and sets `bad`.
5. *Checks.* At each `check()`, S reveals what a passing check reveals, sampled as in Lemma 6: uniform final X and Y with Z = X Y, the opening-check combination computed from the opened values, and the coins.
   - **If `bad` is set:** S instead makes the check fail. It tells F_P to stop every honest party that the real check would stop, namely all of them for a product check (they see an inconsistent sharing or Z ≠ X Y), and for an opening check the parties it recorded in step 4, plus any whose received check shares are inconsistent.
   - **If a corrupt share in a full-error-detection opening is off its polynomial,** S stops the honest parties that received it, as Lemma 4's code does.
6. *Outputs.* Honest parties that F_P has not stopped output the values F_P released.

**Hybrids.**
- **H0.** The real execution.
- **H1.** Honest PRNG outputs (A3′), and the θ expansion (A3), are replaced by uniform values. This costs ε_PRG′ + ε_PRG.
- **H2.** Every coin is replaced by an independent uniform element of E, revealed only when it is opened. By Lemma 5, H2 = H1.
- **H3.** Honest parties abort at the first check after any nonzero product error or any wrong delivered value, whether or not the real check would catch it.
  - Inconsistent sharings (Lemma 8) count as such an event.
  - By Lemmas 2, 3 and 8, H3 differs from H2 only if some check passes despite such an event. Each product check passes with probability at most ε_prod and each opening check with probability at most 2^-138 (Lemma 3; Lemma 4 for its own opening). A union bound gives at most C_prod · ε_prod + C_open · 2^-138.
  - In H3 a check passes exactly when no error has occurred since the last check, and the set of aborting honest parties is a function of A's messages.
- **H4.** Honest parties' shares inside multiplications, king openings and check openings are replaced by S's samples (steps 1–5), and honest inputs by dummy values. This is identical to H3:
  - **Multiplications.** By Lemma 1, step 2, the messages to A are jointly uniform and independent of the honest secrets, and S samples exactly that distribution. The errors e_j, and so every later check outcome in H3, are the same functions of A's messages in both hybrids (Lemma 1, step 3).
  - **Openings.** By Lemma 7 (b), the shared value being opened is the honest program's value v whenever every earlier check passed, which in H3 means no earlier error.
    - The real honest shares sent are uniform on the polynomial through the corrupt shares and v, which is what S samples when party 0 is corrupt.
    - When party 0 is honest, A sees v + δ, with δ a function of A's own messages, as S delivers.
    - "Every completed opening returns v" holds only after the post-open check passes. With δ ≠ 0, H3 aborts at that check, as S does.
  - **Checks and coins.** By Lemma 6, their transcripts are simulatable from the coins and the already-opened values, and S samples that distribution.
  - **Masked squares.** By Lemma 7 (a).
  - **Inputs.** Honest input dealings give A uniform shares (Shamir privacy). Corrupt inputs are the values S extracts, which are the values H3's honest parties use.
- **H5.** The ideal execution with S. It equals H4:
  - In H4, every honest party that is not stopped outputs F_P's values computed on the honest inputs and the extracted corrupt inputs.
  - A stopped party outputs abort, and the set of stopped parties is the one S gives F_P.

**Summing up.** The distance between H0 and H5 is at most ε_PRG + ε_PRG′ + C_prod · ε_prod + C_open · 2^-138. Composition over a program's checks is sequential, and every term above is already summed over all checks. ∎

**Composition over phases (reactive version) [proved, given the theorem's
premises for every phase, A4 with the post-program check, and P6′; added
2026-12-09; not externally reviewed].** Revision 4 of the whitepaper called this
step "argued, not proved". It is proved here.

- **The phases.** Signing runs separate programs: `coin` and `keygen` (or
  `key`, `handover`), then `a` and `b` for each attempt. Secret state passes
  between them in persistence files: a phase writes a sharing with
  `sint.write_to_file` (`WRITEFILESHARE`) and a later phase reads it with
  `read_from_file` (`READFILESHARE`). Neither instruction sends a message or
  runs a check.
- **The reactive functionality F.** F keeps a store of named values. On each
  phase call it runs that phase's F_P on the honest inputs, the extracted
  corrupt inputs and the stored values the phase reads. It then writes the
  phase's stored outputs and releases its openings, with abort.
- **A4, post-program check.** `Proc.check()` runs right after every program
  execution, before the party reports that the program finished
  (`Processor/Online-Thread.hpp`, `Sub_Main_Func`). It is checked by
  `check_mpspdz_invariants.py`, which names this lemma. Writes happen during
  the program, so before that check: a file can hold the output of a run
  that then aborts.
- **P6′ (completed writers).** A phase reads a persisted sharing only if
  every honest party completed (exit status 0) the run of the phase that last
  wrote it.
  - In the prototype the orchestrator enforces this (P6 of
    `committee-route-unforgeability.md`).
  - In the member daemons of `core/v1`, each member gates on its own state:
    an aborted phase a or b drops `pending`, and an aborted `keygen` discards
    the run (`member.py`, `run_phase`).
  - A phase needs every member's parties, so any honest member that refuses
    stops it.
  - **Phase a no longer needs P6′ (since `58c8dfd`).** Phase a writes its
    sharings (y, w, c~, the flag) only after its last opening, behind a
    `break_point`. That opening's `check()` covers every product before it,
    and no secret multiplication follows it. Lemma 10 (c) therefore holds for
    phase a's files even when the run aborts later.

**Lemma 10 (persisted-state invariant) [proved].** Let H3* be hybrid H3 of the
theorem, applied phase by phase, with the simulator state below carried from one
phase to the next. S* is the theorem's S with that carried state. After every
completed phase, every persisted sharing [x] satisfies:

- **(a)** S* holds the corrupt parties' shares of [x] as the honest code would
  have written them (the *reference corrupt shares*);
- **(b)** either the honest share vector u of [x] lies in W and its value
  equals the value F stores, or u lies outside W and S* has marked [x]
  inconsistent;
- **(c)** no product error e_j ≠ 0 and no wrong delivered value δ ≠ 0 from
  the phase is outstanding.

*Proof.*

- **(c)** By the post-program check, the phase's last instruction is followed
  by a check. That check covers every product recorded since the previous
  product check (Lemma 2) and every opening since the previous opening check
  (Lemma 3); each opening is also checked right after it (A4, `POpen`). In
  H3*, honest parties abort at the first check after any error. A phase that
  completed therefore has no error outstanding.
- **(a)** S* computes the corrupt shares of every sharing the program writes
  from shares it already holds:
  - a linear combination: the same combination of corrupt shares;
  - a product: the king's resharing, which S* delivered (honest king) or
    received (corrupt king; any deviation is the error e_j that S* records
    at that point);
  - an input or random sharing: the shares S* dealt or received (steps 1
    and 2).

  A corrupt party may write anything to its own file. That is a deviation
  by A; it does not change the reference shares.
- **(b)** By induction over phases. Honest shares change only in three ways:
  - **Local linear operations.** They keep u in W, and the value follows
    F's arithmetic.
  - **Multiplications.** The result is the king's degree-t resharing. Its
    honest vector lies off W only if the resharing does, which S* sees and
    marks (step 3, "Inconsistent sharings").
  - **Dealings by corrupt dealers.** These are likewise seen and marked.

  When u lies in W, its value is F's value plus the errors accumulated on
  the way. Those errors are zero, by (c). Persisting changes no honest
  share: honest parties write and read only their own files, and the
  adversary touches only corrupt parties' state (static corruption). ∎

**Theorem (reactive composition) [proved, given the theorem's premises for
every phase, A4 with the post-program check, and P6′; not externally
reviewed].** Consider any sequence of phase runs, chosen adaptively from the
outputs released so far. Its real execution, and F with S*, differ by at most

    Σ_{phase runs} ( C_prod · (ε_prod + ε_8) + C_open · 2 · 2^-138 ) + ε_PRG^tot + ε′_PRG^tot,

where ε_PRG^tot and ε′_PRG^tot are summed over every PRG and PRNG instance of
every run.

*Proof.* Let H^(k) run the first k phase runs ideally (F with S*) and the
rest for real.

- **The PRG and coin hybrids.** H1 and H2 of the theorem are applied once, to
  every instance of every run. They cost ε_PRG^tot + ε′_PRG^tot, and nothing
  for the coins (Lemma 5).
- **H^(k) to H^(k+1).** Run k + 1 starts from the state of Lemma 10. Apply
  hybrids H3 to H5 of the theorem to it, with three changes:
  1. **Reads.** `READFILESHARE` sends no message. In the real run each honest
     party loads its own share. S* uses the reference corrupt shares (Lemma
     10 (a)) and dummy honest shares. A corrupt party that loads a different
     share has deviated: the difference enters its next multiplication or
     opening as an error. Lemma 1, step 3 computes that error from A's
     messages relative to the reference corrupt shares, as for any deviation
     within a phase. That step needs the reference corrupt shares only, not
     the honest values.
  2. **Opened values.** Lemma 7 (b) needs the value being opened to equal
     the honest program's value whenever every earlier check passed. Earlier
     checks now include those of earlier runs. By Lemma 10 (b) and (c), every
     persisted sharing that is not marked holds F's stored value.
  3. **Marked sharings.** S* treats a sharing marked under Lemma 10 (b) as
     in step 3 of S: it sets `bad` when the sharing is first opened,
     multiplied or recorded, in whichever run that happens.
     - By Lemma 8, the real run aborts at the next check of that run that
       touches it, except with the probability Lemma 8 bounds.
     - That check is one of that run's checks, so its cost is already in
       that run's C_prod · ε_8 and C_open · 2 · 2^-138.
     - A marked sharing that is never touched is never opened, and affects
       no output.

  Each hop's terms concern only run k + 1's own messages and checks. So H^(k)
  and H^(k+1) differ by at most that run's bound, without its PRG terms.
- **Adaptivity.** The environment chooses which phase runs next, and on what
  inputs, from the outputs released so far. In the unforgeability game this is
  the orchestrator or the member daemons, acting on the adversary's signing
  queries. The hybrids follow the order that actually occurred, which is the
  usual sequential composition of a reactive functionality.

Summing over k gives the bound. ∎

- **What this discharges.** The signing functionality `F^leak_Sign` of the
  custody-trees paper's Theorem 3 (assumption A-Sign in `r1-assumptions.md`)
  is this reactive F. Its leakage per attempt is the program's openings: `c~`
  and the accept bit. The ε_MPC of `committee-route-unforgeability.md` is the
  bound above, summed over all phase runs.
- **Not covered.**
  - Concurrent phases or sessions (P5 of the unforgeability note).
  - Adaptive corruption.
  - Tampering with an honest party's files. That would be a corruption of
    that party.

**What the proof does not cover.**
- **The premises.** It covers the conditions stated in the theorem: n = 2t + 1, static corruption, single-threaded schedules, no private outputs or binary circuits, and preprocessing of random sharings and random bits only.
- **A4.** It relies on A4 for the code paths listed there.
- **Review.** It has not been externally reviewed.

### The numbers for the signing program

Measured with `DZK_VERBOSE=1` on the coordinator-bound program (integration commit
48964a5, one attempt, n = 3, `malicious-atlas-party.x`, accepted attempt, audit mode,
2026-10-18). Each product check costs ε_prod + ε_8 ≤ (3 + 35 L)/(|E| − 8) (Lemma 2 and the
repaired Lemma 8); each opening check costs 2 · 2^-138.

Per attempt the program runs:
- **6 product checks:** 3 in phase a and 3 in phase b. The largest records
  2,155,968 products, so 8 levels; the others take at most 7.
- **19 opening checks:** 6 in phase a and 13 in phase b. Phase b's first five are the
  coordinator-binding openings (fresh flag, c~, ĉ, t0, c·t0); z and h add four
  when the attempt is accepted.

So one attempt fails to detect a deviation with probability at most
2^-129.85 + 3 · 2^-130.04 + 2^-130.26 + 2^-131.24 + 19 · 2 · 2^-138 ≈ **2^-127.6**.
Over 2^40 attempts the total is about 2^-87.6, and over 2^64 about 2^-63.6, plus the
PRNG term. Key generation and the handover add one product check each (40,602 and
30,976 products: 2^-130.26 and 2^-130.52) and a few opening checks. (Before the
Lemma 8 repair and the binding this section gave 2^-129 per attempt and 2^-89 over
2^40 attempts; those figures omitted ε_8 and the factor 2 on the opening checks.)

| Check | Products or values | Levels | Error (ε_prod + ε_8) |
|---|---|---|---|
| Phase a, check 1 (before the mask validity bits) | 113,600 | 6 | 2^-130.26 |
| Phase a, check 2 | 371,712 | 7 | 2^-130.04 |
| Phase a, check 3 (before c~, parity theta) | 2,155,968 | 8 | 2^-129.85 |
| Phase b, check 1 (before the mask validity bits) | 313,678 | 7 | 2^-130.04 |
| Phase b, check 2 (before the second decomposition's masked opening) | 1,209,344 | 7 | 2^-130.04 |
| Phase b, check 3 (before the accept bit) | 381 | 3 | 2^-131.24 |
| Any opening check | any | – | 2 · 2^-138 = 2^-137.0 |

The batched program (S > 1) runs the binding openings once per attempt and its checks
over all S attempts together; its counts were not logged here.

The counts depend slightly on MP-SPDZ's preprocessing batch size (phase b's first
check is 322,064 at the earlier default and 313,678 at `-b 100000`). The bounds do not, as long as no check
crosses a power of 8. `script_tests/test_committee_malicious_model.py`
recomputes these bounds from `dzk_model.cost_model`.

## Extension: binary circuits under `malicious-atlas-party-binchk.x`

Status: **proved, given A3, A3′, A4 and the premises below; internal, not externally reviewed.**
It covers the binary-SHAKE256 mode (`--theta binary`) run with `malicious-atlas-party-binchk.x`
(branch `proof/binary-overlay`). It does **not** cover `malicious-atlas-party-gf128.x` or
`-party.x` in binary mode. Those use MP-SPDZ's own Beaver and sacrifice path, which this note
does not analyse. Code facts and measurements are in `binary-overlay-status.md`. This section
uses Lemma 8 as repaired on 2026-10-17 (item 3: ε_8; branch `proof/lean-committee-lemmas`).

**Setting.**
- A second share field F₂ = GF(2^128), with modulus x^128 + x^7 + x^2 + x + 1, holds degree-t
  Shamir sharings of the binary circuit. Its challenge field is E₂ = F₂ itself (K = 1).
  X^6 − α cannot be used, because it equals (X^3 − √α)^2 in characteristic 2.
- The value (defined by H₀) and consistency (the code W) carry over verbatim.
- The check refuses any binary field smaller than 2^128.

**Protocol, binary side.**
- Binary ANDs use the same ATLAS multiplication over F₂ and are recorded.
- Binary openings go through the king and are recorded.
- `check()` runs before and after every binary reveal, and the binary protocol forwards
  `check()` (MP-SPDZ's `VectorProtocol` inherits an empty one).
- There are no random binary bits. The only binary randomness is the binary halves of daBits.
- Each daBit's binary half r′ is recorded as a product claim r′·r′ = r′.

**Lemmas, transferred.** Each argument uses only that the share and challenge fields are
fields, with distinct points. In characteristic 2 that needs the extraction matrix and the
reconstruction factors computed from field differences: the patched `get_hyper`, and Shamir's
reconstruction factors. `labelled_hyper_invertible` covers the matrix over any field.
- *Lemma 1 (additive errors):* holds over F₂.
- *Lemma 2 (product check):* ε_prod,2(N) = (1 + 14 L)/(2^128 − 8). The r′·r′ = r′ claims are
  product claims like any other.
- *Lemma 3 and Lemma 8:* 1/|E₂| = 2^-128 per opening check. Lemma 8's ε_8 holds with
  |E| = 2^128, so a binary product check fails to catch a value error or an inconsistency with
  probability at most (3 + 35 L)/(2^128 − 8): 2^-120.0 at L = 7 and 2^-120.5 at L = 5.
- *Lemma 4:* full error detection holds verbatim.
- *Lemma 5 (coins):* binary checker randomness comes from `get_randoms` over F₂, with the
  patched matrix.
- *Lemma 6 (what a check reveals):* holds verbatim. The daBit check's openings are added below.
- *Lemma 7:*
  - (a) Square-root bits do not exist in characteristic 2. They are replaced: the binary
    circuit makes no random bits, and the bitness of daBit halves is a recorded claim,
    verified before anything that depends on it is opened.
  - (b) Extends to binary reveals, through the checks before and after each reveal.
  - (d) **New: truncated openings.** MP-SPDZ's binary MC (`TinyMC`) keeps only bit 0 of each
    opened element, after the opening check has verified the full element. That is sound only
    if every opened binary value is a bit. It holds here: binary values are daBit halves
    (claimed bits), public constants, and XORs and ANDs of bits. It needs the premise **no
    binary inputs from parties**, which the signing program meets.

**Lemma 9 (daBit consistency) [proved].** The prep makes N + λ daBits (r_i, r′_i). It then:
1. records r′_i·r′_i = r′_i for each binary half;
2. after all contributions are fixed, draws λ uniform subsets S_k ⊆ [N] from an arithmetic coin
   (Lemma 5, A3);
3. opens P_k = φ(m_k)·∏_{i∈S_k} φ(r_i), with φ(x) = 1 − 2x, from recorded products, and opens
   p′_k = m′_k ⊕ ⊕_{i∈S_k} r′_i;
4. runs `check()` in both domains before and after these openings;
5. requires p′_k ∈ {0,1} and P_k = (−1)^{p′_k};
6. keeps only the first N daBits.

Claim: if the check passes, every kept daBit has two halves that are bits and equal, except
with probability at most 2^-λ, plus the product- and opening-check terms of the checks it runs.

*Proof.*
- **Bitness of r′.** Given the binary product check, every r′_i is a bit. Otherwise ε_prod,2
  + ε_8 applies.
- **The ψ values.** Let ψ_i = φ(r_i)·(−1)^{r′_i} ∈ F_q. Then ψ_i = 1 exactly when r_i = r′_i ∈
  {0, 1}. Equal bits give 1, unequal bits give −1, and a non-bit r_i gives φ(r_i) ∉ {±1}.
- **One test.** Test k passes iff ψ_{m_k}·∏_{i∈S_k} ψ_i = 1. All ψ are fixed before the subsets
  are drawn. Suppose ψ_j ≠ 1 for some j < N. Pair each subset S with S △ {j}: their products
  differ by the factor ψ_j^{±1} ≠ 1, so at most one of each pair passes. Hence test k passes
  with probability at most 1/2.
- **All tests.** The λ subsets are independent, so all pass with probability at most 2^-λ. ∎

*What it reveals.* Per test, the bit p′_k, which is uniform given the honest contribution to
the mask m′_k, and P_k = (−1)^{p′_k}, which is a function of it. Both are simulated by a
uniform bit.

*Consequence.* The two earlier arguments for the conversion are no longer needed:
- the ROM argument for "both halves bits but different" (`binary-keccak.md`);
- the program's own r′^2 + r′ opening. That test is close to vacuous under the truncation of
  Lemma 7(d): for any corrupt offset a′ of degree below 64, the constant coefficient of
  a′^2 + a′ is 0.

**Other-openings lemma, additions.** Per daBit batch: the λ values P_k and the λ bits p′_k.
Per attempt: the 6,144·S openings c = b + r − 2br, each uniform given a consistent daBit
(Lemma 9). The program's r′^2 + r′ openings are all zero for bits.

**c~ back to arithmetic shares (2026-10-18).** Phase a converts the 384·S binary bits of c~ to
arithmetic shares with daBits from the same batch (`binary_to_arith`), so that it can store them
and phase b's binding check can compare the coordinator's c~ against them, as under θ = parity.
- It opens d = x ⊕ r′ in the binary domain. Each d is uniform given a consistent daBit
  (Lemma 9, applied to the binary half), so these are further other-openings that reveal nothing.
- The stored shares are d + r − 2dr. They equal x exactly when the daBit's halves agree. A
  daBit with different halves would store another c~ chosen by the adversary, which is the
  case the daBit check excludes, except with probability 2^-λ for the whole batch (now
  6,528·S daBits at n = 3, S = 1).
- c~ is then opened from the arithmetic shares, which adds one arithmetic opening check.

The bound gains one arithmetic opening term (2 · 2^-138), and the binary product check of the
bitness claims covers 384·S more claims at the same L, so its term is unchanged. The figure
below stays at about 2^-118.7.

Tested at n = 3 with binchk:
- audit signatures byte-identical at S = 1 and S = 2;
- each of the four coordinator tamperings refused, including the substituted c~ (accepted
  before this change);
- every binary injection, plus a flipped daBit among those that convert c~, aborts before c~
  is opened.

Cost: +14 rounds and +1.3 MB per party per attempt.

**Theorem, extended [proved, given A3, A3′, A4; not externally reviewed].** The theorem holds
for phases that use binary circuits over F₂ under `malicious-atlas-party-binchk.x`, provided:
- there are no binary inputs from parties;
- there are no random binary bits;
- daBits are allowed as preprocessing.

The other premises are unchanged. Its distance bound gains three terms:

    C_prod,2 · (3 + 35 L)/(2^128 − 8) + C_open,2 · 2 · 2^-128 + C_dabit · 2^-λ,

where:
- C_prod,2 and C_open,2 count the binary product and opening checks;
- C_dabit counts daBit batches;
- λ = 128 by default (`DZK_DABIT_LAMBDA`).

**Numbers for the signing program.**
- Per attempt, phase a runs three binary product checks, at L = 5, 5 and 7 (bitness claims,
  the program's r′·r′, SHAKE256). Their terms sum to (178 + 178 + 248)/2^128 ≈ 2^-118.8.
- Adding the binary opening checks, one daBit batch (2^-128) and the unchanged arithmetic
  checks gives about **2^-118.7 per attempt**, about 2^-78.7 over 2^40 attempts, plus the PRNG
  terms.
- At λ = 40 the daBit term dominates instead, at 2^-40 per batch, so λ = 128 is the default.

**Tested** (n = 3, binchk, λ = 128).
- Audit signature byte-identical: phase a 688 rounds, 16.49 MB per party.
- Injections that each abort before c~ is opened:
  - dabit-flip: the daBit check fails;
  - dabit-x (non-bit binary half): the product check fails;
  - an AND error in SHAKE256: the product check fails;
  - a wrong share in a binary opening, and a wrong share in c~'s opening: inconsistent
    sharing.

**A4, additions** (read in this branch). `check_mpspdz_invariants.py` checks each of them, and
names the proof step that depends on it, when DIR has the binchk overlay files; otherwise it
reports them as not applicable. `test_mpspdz_invariants.py` breaks each one in a copy:
- the binary AND path into `MaliciousAtlas::prepare_mul`/`finalize_mul`;
- the king openings in `CheckedShamirMC`;
- the `check()` forwarding and the after-reveal check in `GC/MaliciousAtlasBitShare.h`;
- that the part prep refuses random binary bits;
- the daBit prep's order: binary input exchange, then claims and coin (both after all
  contributions are fixed), checks, openings, checks, compare (p′ ∈ {0,1} and P = (−1)^p′),
  only the first N kept;
- the TinyMC bit-0 truncation (`GC/TinyMC.h:77`);
- that the signing program has no `VectorInput` (every party input is a `sint`);
- `check_field()` refusing k < 128, and K = 1 in characteristic 2;
- the field-difference reconstruction factors (`Shamir.hpp`, `get_rec_factor`), the share
  points U(i + 1), and the patched `get_hyper` with its distinct-points throw.

## Assumptions

- **A1.** *(Discharged by Lemma 5, given A3′.)* Hyper-invertible
  extraction gives uniform, hidden random sharings against a malicious
  minority. The matrix and the extraction were checked against
  `Protocols/Shamir.hpp` at MP-SPDZ `6a2256e`.
- **A3′.** MP-SPDZ's PRNG outputs are indistinguishable from uniform:
  - each party's `secure_prng` (the values behind coins and check
    randomness, Lemma 5);
  - the fresh `SeededPRNG` in `Atlas::get_double_sharing` (the double-sharing
    values, Lemma 1);
  - the pairwise PRNGs of each `ShamirInput` instance (sharing coefficients).

  All are seeded from the operating system's randomness. They were
  AES-128-based (16-byte seeds) up to 2026-12-10; with
  `mpc/mp-spdz-patches/prng-256.patch` they are ChaCha20 (libsodium) with
  32-byte seeds. The pairwise seeds travel over TLS (TLS 1.3 with
  X25519MLKEM768 and ML-DSA-65 certificates since `pq-tls.patch`). The theorem's distance bound gains a term
  ε_PRG′ for these PRNGs, alongside ε_PRG for the θ expansion (A3).
- **A2.** *(Discharged by Lemma 1, given A3′ and A4.)* The multiplication
  code (`Protocols/Atlas.hpp`, MP-SPDZ `6a2256e`) was read against the
  argument. This includes its extraction of all n masks per batch
  (`get_randoms(G, 0)`), which is safe only under the one-king-per-mask
  rotation that Lemma 1 records.
- **A3.** The PRNG seeded with the hash of a coin is indistinguishable from
  uniform (ε_PRG). It is MP-SPDZ's PRNG (AES-128 before 2026-12-10, ChaCha20
  since `prng-256.patch`), seeded with the coin's libsodium (BLAKE2b) hash,
  now 32 bytes instead of 16.
- **A4.** The implementation matches the description above.
  - **Read against the proofs** at MP-SPDZ `6a2256e`:
    - `Protocols/Atlas.hpp`: `get_randoms(G, 0)` and `get_randoms(G2, 0)`
      (lines 30–31); the batch-size assert `% P.num_players() == 0`
      (line 33); one `get_double_sharing()` per `prepare` (line 63);
      `next_king` incremented once per `prepare` (line 65);
    - `Protocols/Shamir.hpp`: `get_hyper` (line 205), `get_randoms`
      (line 255), and coins using `threshold` (line 183);
    - `Protocols/ShamirInput.hpp`: `add_mine` (line 64);
    - `Protocols/SemiInput.hpp`: `maybe_init` (line 28).
  - **Also read** for the theorem's proof:
    - `Protocols/MaliciousShamirMC.hpp` (`reconstruct`): the full error
      detection of Lemma 4; by the Newton form, its checks force all n shares
      onto the polynomial through the first t + 1;
    - `Protocols/CheckedShamirMC.h` (overlay): it records every king opening;
    - `Protocols/ShamirMC.hpp` (`IndirectShamirMC::exchange`): king openings
      through party 0;
    - `Protocols/MaliciousAtlas.hpp` (overlay): `check`, `coin`, `open`,
      `verify_openings`;
    - `Processor/Processor.hpp` (`SubProcessor::POpen`): `check()` before and
      after each opening instruction, when `inst.get_n() or nthreads > 0`;
    - `Processor/Online-Thread.hpp` (`Sub_Main_Func`): `Proc.check()` right
      after `progs[program].execute(Proc)`, so every program ends with a check
      (Lemma 10; `WRITEFILESHARE` writes before it).
  - **Remaining premise:** every schedule runs with `nthreads ≥ 1`, the first
    line of each compiled `.sch` file, read by `BaseMachine`.
  - **Mechanized check.** `scripts/committee_signing/check_mpspdz_invariants.py --mpspdz DIR`
    checks each code fact listed above in a built MP-SPDZ directory,
    including the thread count of every compiled schedule, and names the
    proof step that depends on any fact that fails.
    `script_tests/test_mpspdz_invariants.py` breaks each fact in a copy and
    checks that it is caught. Set `LATAGG_MPSPDZ` to run it; otherwise it is
    skipped. Run the checker after any MP-SPDZ upgrade: a failure means a
    proof must be redone. MP-SPDZ calls `check()` before and after every
  opening instruction in single-threaded schedules (`nthreads ≥ 1`).
  Multi-threaded execution is not covered.

## Evidence [tested]

- **Python model.** `scripts/committee_signing/dzk_model.py` models the
  product check, and `script_tests/test_committee_malicious_model.py` tests
  it:
  - honest checks pass;
  - an error in any product, or inside the check, aborts;
  - inconsistent openings abort;
  - over F_97 and F_257, random errors survive at rates under ε_prod;
  - the opened values are uniform whatever the inputs.
- **Error injection.** `scripts/committee_signing/malicious_injection.py`,
  eight scenarios at n = 3 and 7. One party adds an error to a squaring, a
  validity comparison, a HighBits adder, SHAKE256, a phase-b product, a
  key-generation product or a handover range-check product, or sends a wrong
  share in an opening. Every run aborted before the protected value was
  opened.
- **Correctness.** Audit signatures are byte-identical to FIPS 204 at
  n = 3 to 63. Dealerless key generation signs and the handover decides
  correctly at n = 3 and 15. See
  `artifacts/committee-signing-prototype/README.md`.

These show that the checks fire. They do not show that every attack is
caught; that is what the lemmas are for.

## What this note does not establish

- **Even n.** With n = 2t + 2, a corrupt dealer of a random or input sharing
  can give honest parties shares that lie on no degree-t polynomial, and
  "the value of a sharing" needs a different definition. The argument covers
  n = 2t + 1 only.
- **The program's openings.** Whether revealing `c~` and the accept bit of
  rejected attempts, `t` in dealerless key generation, or the handover's
  residual is safe is a property of the program and of ML-DSA. This note only
  shows that nothing beyond those openings leaks.
- **Wrong input values.** F_P lets corrupt parties choose their inputs, as
  any MPC must. Whether a wrong input matters is the application's question:
  - a member's key share in phase `key` changes the key, so signatures would
    not verify;
  - audit-mode `y` comes from party 0 and is a test mode;
  - in the handover, the in-MPC key check rejects wrong dealer values.
- **Fairness and guaranteed output.** The adversary can always abort.
- **Full proof detail.** Lemmas 1 and 5 and the theorem are now proved
  against MP-SPDZ's code at `6a2256e`, given A3, A3′ and A4. None of it has
  been externally reviewed.
- **Private outputs, binary circuits, multi-threaded schedules.** They are
  not analysed. The protocol refuses binary-circuit checks.
- **Independent review.** None.

## References

- I. Damgård, J. B. Nielsen. Scalable and Unconditionally Secure Multiparty
  Computation. CRYPTO 2007.
- Z. Beerliová-Trubíniová, M. Hirt. Perfectly-Secure MPC with Linear
  Communication Complexity. TCC 2008.
- D. Genkin, Y. Ishai, M. Prabhakaran, A. Sahai, E. Tromer. Circuits
  Resilient to Additive Attacks with Applications to Secure Computation.
  STOC 2014.
- D. Boneh, E. Boyle, H. Corrigan-Gibbs, N. Gilboa, Y. Ishai. Zero-Knowledge
  Proofs on Secret-Shared Data via Fully Linear PCPs. CRYPTO 2019.
- V. Goyal, Y. Song, C. Zhu. Guaranteed Output Delivery Comes Free in Honest
  Majority MPC. CRYPTO 2020.
- V. Goyal, H. Li, R. Ostrovsky, A. Polychroniadou, Y. Song. ATLAS: Efficient
  and Scalable MPC in the Honest Majority Setting. CRYPTO 2021.
