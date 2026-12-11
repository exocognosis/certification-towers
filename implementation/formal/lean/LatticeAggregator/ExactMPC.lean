/-
Theorem FST-T4 (existence of exact threshold ML-DSA-65),
`docs/cryptography/design-space-boundary-theorems.md` DSB-3, mechanized modulo the external
MPC theorems it cites.

Modelling. FIPS 204 is abstract: `attempt k m y : Option S` is one signing attempt with key `k`,
message `m` and mask `y` (`none` is a rejection), and masks come from a generator `gen : Seed → Y`
applied to a fresh uniform seed **per attempt**. `sign` is therefore the idealized signer with an
independent mask per attempt. FIPS 204 hedged signing instead fixes one `ρ''` per signature and
calls `ExpandMask(ρ'', κ)` at successive counters; it equals `sign` only if those outputs are
treated as independent uniform draws (the random-oracle view). Byte-level `ExpandMask` inside the
MPC is covered by `docs/cryptography/exact-mpc-mask-equivalence.md`, not here. Both sides below use
the same `gen`, so "identical" means identical for that idealized signer.

What the model leaves out. Corrupt parties influence the run only through their seed
contributions: every quorum member inputs its true share (substituted inputs are the job of VSS or
of the envelope's input checks), and the envelope always delivers its output, which is the
guaranteed-delivery case FST-A12(a). With aborts, `withhold_bound` applies instead.

* `map_uniform_of_fiber_card`, `map_uniform_of_bijective`: a map whose fibres all have the same
  size pushes the uniform distribution to the uniform distribution.
* `joint_coin`: **FST-A11.** An honest uniform contribution plus any adversarial contribution
  that is *independent* of it is uniform. A rushing adversary, who picks its contribution after
  seeing the honest one, is excluded; that is exactly why FST-A11 is an assumption of the
  document and not a consequence of MPC completeness.
* `centre_bijective`: the committee prototype's sampler. A coefficient is 20 random bits minus
  `γ₁ − 1`; if the 20 bits are uniform, however they were produced, the coefficient is uniform on
  `(−γ₁, γ₁]`, the FIPS 204 mask range. (The prototype makes its random bits with MP-SPDZ's
  square-root bit generation, not by summing contributions.)
* `mask_coeff_uniform`: the same sampler fed by a joint coin in `ZMod 2^20`, a group of order
  exactly `2γ₁`. Summing in `Z_q` and then mapping to the interval would be biased, because `2^20`
  does not divide `q`.
-/
import Mathlib
import LatticeAggregator.Aggregation
import LatticeAggregator.Shamir

open Finset

namespace LatticeAggregator.ExactMPC

/-! ### Uniform pushforwards -/

/-- If every fibre of `f` has `N` elements, `f` pushes the uniform distribution on `α` to the
uniform distribution on `β`. -/
theorem map_uniform_of_fiber_card {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [DecidableEq β] (f : α → β) (N : ℕ) (hN : ∀ b, #{a | f a = b} = N) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  have hcard : Fintype.card α = N * Fintype.card β := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp)]
    simp [hN, mul_comm]
  have hN0 : N ≠ 0 := by
    intro h; have := Fintype.card_pos (α := α); rw [hcard, h, zero_mul] at this; omega
  ext b
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hf : #{a | b = f a} = N := by rw [← hN b]; congr 1; ext a; simp [eq_comm]
  rw [hf, hcard, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hN0) (by simp), one_mul]

/-- A bijection pushes the uniform distribution to the uniform distribution. -/
theorem map_uniform_of_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  refine map_uniform_of_fiber_card f 1 fun b => ?_
  obtain ⟨a, rfl⟩ := hf.2 b
  rw [card_eq_one]
  exact ⟨a, by ext a'; simp [hf.1.eq_iff]⟩

/-! ### Joint coins (FST-A11) -/

section Coins

variable {G : Type*} [AddGroup G] [Fintype G] [Nonempty G]

theorem uniform_map_add_right (a : G) :
    (PMF.uniformOfFintype G).map (· + a) = PMF.uniformOfFintype G :=
  map_uniform_of_bijective (Equiv.addRight a).bijective

/-- **FST-A11, joint coin.** An honest uniform contribution `h`, plus an adversarial contribution
`a` drawn from any distribution `D` chosen independently of `h`, is uniform. -/
theorem joint_coin (D : PMF G) :
    ((PMF.uniformOfFintype G).bind fun h => D.bind fun a => PMF.pure (h + a))
      = PMF.uniformOfFintype G := by
  rw [PMF.bind_comm]
  have h : ∀ a : G, ((PMF.uniformOfFintype G).bind fun h => PMF.pure (h + a))
      = PMF.uniformOfFintype G := fun a => by
    rw [show (fun h => PMF.pure (h + a)) = PMF.pure ∘ (· + a) from rfl, PMF.bind_pure_comp,
      uniform_map_add_right]
  simp only [h, PMF.bind_const]

/-- `joint_coin` inside a computation: any continuation `g` of a jointly tossed seed sees the
same distribution as with a uniform seed. -/
theorem joint_coin_bind {β : Type*} (D : PMF G) (g : G → PMF β) :
    ((PMF.uniformOfFintype G).bind fun h => D.bind fun a => g (h + a))
      = (PMF.uniformOfFintype G).bind g := by
  conv_rhs => rw [← joint_coin D]
  simp only [PMF.bind_bind, PMF.pure_bind]

end Coins

/-! ### The committee prototype's mask sampler -/

/-- `γ₁ = 2^19` for ML-DSA-65. -/
def γ₁ : ℤ := 2 ^ 19

/-- The FIPS 204 mask range `(−γ₁, γ₁]`. -/
abbrev MaskRange := {x : ℤ // x ∈ Ioc (-γ₁) γ₁}

/-- 20 bits (an element of `ZMod 2^20`, `2^20 = 1048576`) minus `γ₁ − 1`, as in
`mpc/Programs/Source/mldsa65_sign_attempt.mpc`. -/
def centre (k : ZMod 1048576) : MaskRange :=
  ⟨(k.val : ℤ) - (γ₁ - 1), by
    have := ZMod.val_lt k
    simp only [mem_Ioc, γ₁]; omega⟩

instance : Nonempty MaskRange := ⟨centre 0⟩

theorem centre_bijective : Function.Bijective centre := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ZMod.val_injective _ ?_, ?_⟩
  · have := congrArg Subtype.val h; simp only [centre] at this; omega
  · rw [ZMod.card, Fintype.card_coe, Int.card_Ioc]; rfl

/-- **Mask coefficients from a joint coin.** If the 20 bits are an honest uniform element of
`ZMod 2^20` plus an independent adversarial one, the coefficient is uniform on `(−γ₁, γ₁]`. -/
theorem mask_coeff_uniform (D : PMF (ZMod 1048576)) :
    ((PMF.uniformOfFintype (ZMod 1048576)).bind fun h => D.bind fun a => PMF.pure (centre (h + a)))
      = PMF.uniformOfFintype MaskRange := by
  have : ((PMF.uniformOfFintype (ZMod 1048576)).bind fun h => D.bind fun a =>
      PMF.pure (centre (h + a)))
      = ((PMF.uniformOfFintype (ZMod 1048576)).bind fun h => D.bind fun a =>
          PMF.pure (h + a)).map centre := by
    simp only [PMF.map_bind, PMF.pure_map]
  rw [this, joint_coin, map_uniform_of_bijective centre_bijective]

/-! ### Selective abort (`ε_withhold`, FST-A12(b)) -/

section Withhold

open scoped ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Probability that the released output is `x`, when `R` candidates `c` are drawn independently
from `p` and the adversary, after seeing all of them, releases candidate `i` with probability
`sel c i` (aborting the others). -/
noncomputable def pickProb {R : ℕ} (p : PMF α) (sel : (Fin R → α) → PMF (Fin R)) (x : α) : ℝ≥0∞ :=
  ∑ c : Fin R → α, (∏ j, p (c j)) * ∑ i, sel c i * if c i = x then 1 else 0

/-- **`ε_withhold` under FST-A12(b).** With at most `R` abort-triggered retries per `(epoch, m)`,
every output is at most `R` times as likely as under the single signer, whatever the
adversary's (adaptive, randomized) selection rule: at most `log₂ R` bits of min-entropy are lost.
Under FST-A12(a), guaranteed output delivery, `R = 1` and the output distribution is unchanged.
`α` must be finite: apply it to the released signature (`Option S` for a finite signature space),
not to `sign`'s `(σ, κ)` output, whose counter is unbounded. -/
theorem withhold_bound {R : ℕ} (p : PMF α) (sel : (Fin R → α) → PMF (Fin R)) (x : α) :
    pickProb p sel x ≤ R * p x := by
  have hp : ∑ a, p a = 1 := by simpa [tsum_fintype] using p.tsum_coe
  have key : ∀ i : Fin R,
      ∑ c : Fin R → α, (∏ j, p (c j)) * (if c i = x then (1 : ℝ≥0∞) else 0) = p x := by
    intro i
    have h1 : ∀ c : Fin R → α, (∏ j, p (c j)) * (if c i = x then (1 : ℝ≥0∞) else 0)
        = ∏ j, (p (c j) * if j = i then (if c j = x then 1 else 0) else 1) := by
      intro c; rw [prod_mul_distrib]; simp
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun j a => p a * if j = i then (if a = x then 1 else 0) else 1),
      prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj, hp]
    · simp
  calc pickProb p sel x
      ≤ ∑ c : Fin R → α, (∏ j, p (c j)) * ∑ i, (if c i = x then (1 : ℝ≥0∞) else 0) := by
        unfold pickProb
        gcongr with c _ i _
        exact mul_le_of_le_one_left (by positivity) (PMF.coe_le_one _ _)
    _ = ∑ i, ∑ c : Fin R → α, (∏ j, p (c j)) * (if c i = x then 1 else 0) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ = R * p x := by
        rw [sum_congr rfl fun i _ => key i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Withhold

/-! ### Exactness (FST-T4 (i)) -/

section Exactness

variable {Seed S : Type*} [AddGroup Seed] [Fintype Seed] [Nonempty Seed]

/-- After an attempt with outcome `o`: stop with `(σ, 0)` if it was accepted, otherwise continue
with `rest` and count one more rejection. -/
noncomputable def continueWith (o : Option S) (rest : PMF (Option (S × ℕ))) :
    PMF (Option (S × ℕ)) :=
  match o with
  | some σ => PMF.pure (some (σ, 0))
  | none => rest.map (Option.map fun r => (r.1, r.2 + 1))

/-- **The single signer's rejection loop** with an attempt budget: fresh uniform seeds until an
attempt is accepted. The output is `(σ, κ)`, with `κ` the number of rejected attempts (public for a
lone signer, through its signing time), or `none` if the budget runs out. -/
noncomputable def signLoop (att : Seed → Option S) : ℕ → PMF (Option (S × ℕ))
  | 0 => PMF.pure none
  | n + 1 => (PMF.uniformOfFintype Seed).bind fun s => continueWith (att s) (signLoop att n)

/-- **The rejection loop inside the MPC envelope.** Each attempt's seed is tossed jointly: an
honest uniform contribution plus the adversary's contribution, drawn from `adv n`, which the
adversary may choose per attempt but independently of the honest one (FST-A11). Only `(σ, κ)`
leaves the envelope. -/
noncomputable def mpcLoop (att : Seed → Option S) (adv : ℕ → PMF Seed) :
    ℕ → PMF (Option (S × ℕ))
  | 0 => PMF.pure none
  | n + 1 => (PMF.uniformOfFintype Seed).bind fun h => (adv n).bind fun a =>
      continueWith (att (h + a)) (mpcLoop att adv n)

theorem mpcLoop_eq (att : Seed → Option S) (adv : ℕ → PMF Seed) (n : ℕ) :
    mpcLoop att adv n = signLoop att n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mpcLoop, signLoop, ih]
    exact joint_coin_bind (adv n) fun s => continueWith (att s) (signLoop att n)

variable {F K Msg Y ι : Type*} [Field F] [AddCommGroup K] [Module F K] [DecidableEq ι]

/-- `Sign_R(sk, m)`: the FIPS 204 rejection loop with budget `R`, for an abstract single attempt
`attempt k m y` and mask generator `gen`. -/
noncomputable def sign (attempt : K → Msg → Y → Option S) (gen : Seed → Y) (sk : K) (m : Msg)
    (R : ℕ) : PMF (Option (S × ℕ)) :=
  signLoop (fun s => attempt sk m (gen s)) R

/-- Party `i`'s Shamir share of the key: the sharing polynomial `∑_{j<t} X^j • a_j` (with
`a_0 = sk`) at the party's point `x_i`. -/
def keyShare (x : ι → F) (t : ℕ) (a : ℕ → K) (i : ι) : K :=
  ∑ j ∈ range t, x i ^ j • a j

/-- What the envelope computes from the shares of a quorum `Q`: `∑_{i∈Q} L_i • share_i`. -/
noncomputable def reconstruct (Q : Finset ι) (x : ι → F) (share : ι → K) : K :=
  ∑ i ∈ Q, (Lagrange.basis Q x i).eval 0 • share i

/-- **`Π_MPC`.** The quorum `Q` inputs its shares; inside the envelope (FST-A10: the MPC computes
this circuit on the shared inputs) the key is reconstructed and the rejection loop runs on jointly
tossed seeds. The protocol is defined from the parties' data only; it never calls `sign`. -/
noncomputable def protocol (attempt : K → Msg → Y → Option S) (gen : Seed → Y) (Q : Finset ι)
    (x : ι → F) (share : ι → K) (adv : ℕ → PMF Seed) (m : Msg) (R : ℕ) : PMF (Option (S × ℕ)) :=
  mpcLoop (fun s => attempt (reconstruct Q x share) m (gen s)) adv R

/-- **Theorem FST-T4 (i), exactness.** For every threshold `t`, every quorum `Q` of `t` parties with
distinct points, every sharing polynomial of `sk` of degree `< t`, every adversarial seed strategy
(one distribution per attempt, independent of the honest contributions and across attempts) and
every attempt budget `R`, the protocol's output `(σ, κ)` is distributed **identically** to the
idealized single signer's. The quorum inputs its true shares and the envelope always delivers
(FST-A12(a)). -/
theorem fst_t4_exact (attempt : K → Msg → Y → Option S) (gen : Seed → Y) (Q : Finset ι)
    (x : ι → F) (hinj : Set.InjOn x Q) (hQ : Q.Nonempty) (a : ℕ → K) (sk : K) (ha : a 0 = sk)
    (adv : ℕ → PMF Seed) (m : Msg) (R : ℕ) :
    protocol attempt gen Q x (keyShare x Q.card a) adv m R = sign attempt gen sk m R := by
  have hrec : reconstruct Q x (keyShare x Q.card a) = sk := by
    rw [← ha]; exact Aggregation.lagrange_recon Q x hinj hQ a
  rw [protocol, hrec, mpcLoop_eq, sign]

end Exactness

/-! ### Security (FST-T4 (ii)) -/

section Security

variable {F : Type*} [Field F] {m k r : ℕ}

/-- The sharing polynomial of a key `sk ∈ F^m` (for ML-DSA-65, `m = 256(ℓ + k)` coefficients of
`(s₁, s₂)` over `Z_q`) with random coefficients `P l = (c, d) ∈ F^k × F^r` for coordinate `l`:
`a_0 = sk`, then the `k` coefficients `c`, then the `r` coefficients `d`. Degree `< t = k + r + 1`. -/
def coeffs (sk : Fin m → F) (P : Fin m → (Fin k → F) × (Fin r → F)) : ℕ → Fin m → F
  | 0 => sk
  | j + 1 => fun l => if h : j < k then (P l).1 ⟨j, h⟩
      else if h' : j - k < r then (P l).2 ⟨j - k, h'⟩ else 0

/-- **Bridge to `Shamir.lean`.** Coordinate `l` of party `i`'s key share is the Shamir share of
`sk l` with random coefficients `P l`. -/
theorem keyShare_coeffs {ι : Type*} (x : ι → F) (sk : Fin m → F)
    (P : Fin m → (Fin k → F) × (Fin r → F)) (i : ι) (l : Fin m) :
    keyShare x (k + r + 1) (coeffs sk P) i l = Shamir.share (sk l) (P l).1 (P l).2 (x i) := by
  simp only [keyShare, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Shamir.share]
  rw [sum_range_succ', sum_range_add, sum_range, sum_range]
  simp only [coeffs, Fin.is_lt, ↓reduceDIte, Fin.eta, add_lt_iff_neg_left, not_lt_zero,
    add_tsub_cancel_left, pow_zero, one_mul]
  have hc : ∀ j : Fin k, x i ^ ((j : ℕ) + 1) * (P l).1 j = (P l).1 j * x i ^ ((j : ℕ) + 1) :=
    fun _ => mul_comm _ _
  have hd : ∀ j : Fin r, x i ^ (k + (j : ℕ) + 1) * (P l).2 j
      = (P l).2 j * x i ^ (k + (j : ℕ) + 1) := fun _ => mul_comm _ _
  simp only [hc, hd]
  ring

/-- The corrupt parties' view of the key: coordinate `l` of corrupt party `j`'s share. -/
def corruptView {ι : Type*} (x : ι → F) (cor : Fin k → ι) (sk : Fin m → F)
    (P : Fin m → (Fin k → F) × (Fin r → F)) : Fin m → Fin k → F :=
  fun l j => keyShare x (k + r + 1) (coeffs sk P) (cor j) l

/-- **Lemma `lem:privacy` as a distribution.** For `k ≤ t − 1` corrupt parties with distinct
nonzero points, a uniformly random sharing gives them uniformly distributed shares, whatever the
key. -/
theorem corruptView_uniform [Fintype F] [DecidableEq F] {ι : Type*} (x : ι → F) (cor : Fin k → ι)
    (hinj : Function.Injective (x ∘ cor)) (hnz : ∀ j, x (cor j) ≠ 0) (sk : Fin m → F) :
    (PMF.uniformOfFintype (Fin m → (Fin k → F) × (Fin r → F))).map (corruptView x cor sk)
      = PMF.uniformOfFintype (Fin m → Fin k → F) := by
  refine map_uniform_of_fiber_card _ ((Fintype.card F ^ r) ^ m) fun W => ?_
  rw [← Fintype.card_subtype, ← Shamir.fiber_card_vec sk (x ∘ cor) hinj hnz W]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun P => ?_)
  simp only [corruptView, keyShare_coeffs, funext_iff, Function.comp]

variable {ι Seed S Msg Y V : Type*} [DecidableEq ι] [AddGroup Seed] [Fintype Seed] [Nonempty Seed]

/-- **FST-A10, simulation (named hypothesis).** In the real execution `exec sk P` (key `sk`, sharing
randomness `P`), what the corrupt parties see inside the envelope, `V`, can be simulated from their
own inputs `view sk P` and the envelope's output `o ∼ out sk P`. This is the static-corruption
simulation property of the MPC that FST-A10 cites (GMW / BGW); it is a hypothesis here and is not
formalized. It does not model abort-and-retry (see `withhold_bound`) or adaptive corruption. -/
def EnvelopeSimulatable {P W O : Type*} (exec : (Fin m → F) → P → PMF (V × O))
    (out : (Fin m → F) → P → PMF O) (view : (Fin m → F) → P → W) (sim : W → O → PMF V) : Prop :=
  ∀ sk p, exec sk p = (out sk p).bind fun o => (sim (view sk p) o).map fun v => (v, o)

/-- **Theorem FST-T4 (ii), security, modulo `EnvelopeSimulatable`.** Fix `k ≤ t − 1 = k + r` corrupt
parties with distinct nonzero points, and run `Π_MPC` on a quorum `Q` of `t` parties with a
uniformly random sharing of `sk`. Everything the corrupt parties see (their key shares, their
view inside the envelope, and the output) is distributed exactly as an ideal-world simulator
produces it from the single signer's output `(σ, κ) ∼ Sign_R(sk, m)` alone: sample uniform shares
`w`, then `sim w (σ, κ)`. The view depends on `sk` only through `(σ, κ)`. -/
theorem fst_t4_secure [Fintype F] [DecidableEq F] (attempt : (Fin m → F) → Msg → Y → Option S)
    (gen : Seed → Y) (Q : Finset ι) (x : ι → F) (hinj : Set.InjOn x Q) (hQ : Q.card = k + r + 1)
    (cor : Fin k → ι) (hcor : Function.Injective (x ∘ cor)) (hnz : ∀ j, x (cor j) ≠ 0)
    (adv : ℕ → PMF Seed) (msg : Msg) (R : ℕ)
    (exec : (Fin m → F) → (Fin m → (Fin k → F) × (Fin r → F)) → PMF (V × Option (S × ℕ)))
    (sim : (Fin m → Fin k → F) → Option (S × ℕ) → PMF V)
    (henv : EnvelopeSimulatable exec
      (fun sk P => protocol attempt gen Q x (keyShare x (k + r + 1) (coeffs sk P)) adv msg R)
      (corruptView x cor) sim)
    (sk : Fin m → F) :
    ((PMF.uniformOfFintype (Fin m → (Fin k → F) × (Fin r → F))).bind fun P =>
        (exec sk P).map fun vo => (corruptView x cor sk P, vo.1, vo.2))
      = (sign attempt gen sk msg R).bind fun o =>
          (PMF.uniformOfFintype (Fin m → Fin k → F)).bind fun w =>
            (sim w o).map fun v => (w, v, o) := by
  have hout : ∀ P : Fin m → (Fin k → F) × (Fin r → F),
      protocol attempt gen Q x (keyShare x (k + r + 1) (coeffs sk P)) adv msg R
        = sign attempt gen sk msg R := fun P => by
    rw [← hQ]
    exact fst_t4_exact attempt gen Q x hinj (Finset.card_pos.mp (by omega)) (coeffs sk P) sk rfl
      adv msg R
  simp only [henv sk, hout, PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  congr 1; funext o
  rw [← corruptView_uniform x cor hcor hnz sk, PMF.bind_map]
  rfl

end Security

end LatticeAggregator.ExactMPC
