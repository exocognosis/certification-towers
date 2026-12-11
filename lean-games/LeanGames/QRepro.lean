import LeanGames.QSuperOracle

/-!
# Adaptive reprogramming in the QROM (GHHM21 Theorem 1)

Grilo, Hövelmanns, Hülsing, Majenz, "Tight adaptive reprogramming in the QROM"
(ASIACRYPT 2021), Theorem 1: a distinguisher making quantum queries to a random oracle
`O : X → Y` and issuing reprogramming instructions, where at instruction `r` a point `x` (with
side information) is drawn from an adaptively chosen distribution and `O(x)` is overwritten with
a fresh uniform value, satisfies
`|Pr[Repro₁ ⇒ 1] - Pr[Repro₀ ⇒ 1]| ≤ ∑_r (√(q̂_r p_max^(r)) + ½ q̂_r p_max^(r))`.

Proof route (pure states, no partial trace): the random oracle is purified as a uniform
superposition over tables (`LeanGames.QSuperOracle`); reprogramming is the swap of the table
entry with a fresh uniform register.

* `repro_core`: the single-reprogramming bound with the exact constant `√ε + ε/2`, for every
  projective measurement after arbitrary further computation that does not touch the fresh
  register. Its real-number core `two_mul_add_le_sqrt` is the largest-eigenvalue bound of the
  `2 × 2` block `[[0, √(1-ε)√ε], [√(1-ε)√ε, ε]]`.
* `eps_le` (in `QSuperOracle`) and `ReproAlg.Nexp_run_false`: `ε ≤ p_max · ⟨N⟩ ≤ p_max q̂`.
* `ReproAlg.hyb_step`: one hybrid step, i.e. GHHM Theorem 6 (one adaptively chosen
  reprogramming, with side information, two-stage distinguisher).
* `ReproAlg.ghhm_adaptive`: the theorem for any number of instructions (hybrids of GHHM
  App. A, Lemma 2). `ReproAlg.ghhm_single`: one instruction. `ReproAlg.ghhm_uniform`: the form
  used by the paper, `R (√(Q pmax) + Q pmax / 2)`.

Model (see `QSuperOracle`): finite registers, pure states, a fixed schedule of `T` steps.
-/

set_option linter.unusedSectionVars false

namespace QROM

open scoped InnerProductSpace
open RCLike

theorem two_mul_add_le_sqrt {z u u' w w' ε : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (hs : u + u' + ε = 1) (hε : w + w' = ε)
    (h1 : z ^ 2 ≤ u * w) (h2 : z ^ 2 ≤ u' * w') :
    2 * z + w ≤ Real.sqrt ε + ε / 2 := by
  have hεz : ε * z ^ 2 ≤ w * w' * (1 - ε) := by
    calc ε * z ^ 2 = w' * z ^ 2 + w * z ^ 2 := by rw [← hε]; ring
      _ ≤ w' * (u * w) + w * (u' * w') :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hw') (mul_le_mul_of_nonneg_left h2 hw)
      _ = w * w' * (1 - ε) := by rw [show 1 - ε = u + u' by linarith]; ring
  have hε0 : 0 ≤ ε := by linarith
  have hε1 : ε ≤ 1 := by linarith
  rcases hε0.eq_or_lt with h0 | hpos
  · subst h0
    have : w = 0 := by linarith
    subst this
    have : z = 0 := by nlinarith
    subst this; simp
  set r := Real.sqrt (4 * ε - 3 * ε ^ 2) with hr_def
  have hrr : r ^ 2 = 4 * ε - 3 * ε ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrε : ε ≤ r := by nlinarith
  set l := (ε + r) / 2 with hl
  have hll : l * (l - ε) = (1 - ε) * ε := by rw [hl]; nlinarith
  have hw'e : w' = ε - w := by linarith
  have key : 4 * w * w' * (1 - ε) * ε ≤ (l - w) ^ 2 * ε ^ 2 := by
    have hsq : (l - w) ^ 2 * ε ^ 2 - 4 * w * (ε - w) * (l * (l - ε)) =
        ((2 * l - ε) * w - l * ε) ^ 2 := by ring
    have e2 : 4 * w * (ε - w) * (1 - ε) * ε = 4 * w * (ε - w) * (l * (l - ε)) := by
      rw [hll]; ring
    rw [hw'e]
    linarith [sq_nonneg ((2 * l - ε) * w - l * ε)]
  have h4 : (2 * z) ^ 2 ≤ (l - w) ^ 2 := by
    have : (2 * z) ^ 2 * ε ^ 2 ≤ (l - w) ^ 2 * ε ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hlw : 0 ≤ l - w := by rw [hl]; linarith
  have h5 : 2 * z ≤ l - w := by
    nlinarith [sq_nonneg (2 * z + (l - w))]
  have hr2 : r ≤ 2 * Real.sqrt ε := by
    have : (2 * Real.sqrt ε) ^ 2 = 4 * ε := by rw [mul_pow, Real.sq_sqrt hε0]; ring
    nlinarith [Real.sqrt_nonneg ε]
  rw [hl] at h5
  linarith


section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The two-outcome form of the single-reprogramming bound. -/
theorem pair_bound (c1 g1 h1 c2 g2 h2 : E)
    (hcg : ⟪c1, g1⟫_ℂ + ⟪c2, g2⟫_ℂ = 0) (hch1 : ⟪c1, h1⟫_ℂ = 0) (hch2 : ⟪c2, h2⟫_ℂ = 0)
    (ha : ‖c1 + g1‖ ^ 2 + ‖c2 + g2‖ ^ 2 = 1) (hb : ‖c1 + h1‖ ^ 2 + ‖c2 + h2‖ ^ 2 = 1)
    (hn : ‖c1‖ ^ 2 + ‖c2‖ ^ 2 + (‖g1‖ ^ 2 + ‖g2‖ ^ 2) = 1) :
    |‖c1 + g1‖ ^ 2 - ‖c1 + h1‖ ^ 2| ≤
      Real.sqrt (‖g1‖ ^ 2 + ‖g2‖ ^ 2) + (‖g1‖ ^ 2 + ‖g2‖ ^ 2) / 2 := by
  have e1 := @norm_add_sq ℂ _ _ _ _ c1 g1
  have e2 := @norm_add_sq ℂ _ _ _ _ c2 g2
  have e3 := @norm_add_sq ℂ _ _ _ _ c1 h1
  have e4 := @norm_add_sq ℂ _ _ _ _ c2 h2
  rw [hch1] at e3
  rw [hch2] at e4
  simp only [map_zero, mul_zero, add_zero] at e3 e4
  set z := ‖⟪c1, g1⟫_ℂ‖ with hz
  have hz2 : ‖⟪c2, g2⟫_ℂ‖ = z := by
    rw [eq_neg_of_add_eq_zero_right hcg, norm_neg]
  have r1 : re ⟪c1, g1⟫_ℂ ≤ z := re_le_norm _
  have r2 : re ⟪c2, g2⟫_ℂ ≤ z := hz2 ▸ re_le_norm _
  have cs1 : z ^ 2 ≤ ‖c1‖ ^ 2 * ‖g1‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have cs2 : z ^ 2 ≤ ‖c2‖ ^ 2 * ‖g2‖ ^ 2 := by
    rw [← hz2, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have k1 := two_mul_add_le_sqrt (ε := ‖g1‖ ^ 2 + ‖g2‖ ^ 2) (norm_nonneg _) (sq_nonneg ‖c1‖)
    (sq_nonneg ‖c2‖) (sq_nonneg ‖g1‖) (sq_nonneg ‖g2‖) (by linarith) rfl cs1 cs2
  have k2 := two_mul_add_le_sqrt (ε := ‖g1‖ ^ 2 + ‖g2‖ ^ 2) (norm_nonneg _) (sq_nonneg ‖c2‖)
    (sq_nonneg ‖c1‖) (sq_nonneg ‖g2‖) (sq_nonneg ‖g1‖) (by linarith) (add_comm _ _) cs2 cs1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖h1‖, sq_nonneg ‖h2‖]

/-- **Single-reprogramming bound, operator form.** `a = c + g` is the state before the
reprogramming swap and `c + h` the state after; `Q` is the projector "the fresh register is
still uniform", with `Q c = c`, `Q h = 0`; the rest of the run `V` and the final projector `P`
commute with `Q`. Then `|Pr[accept | a] - Pr[accept | c + h]| ≤ √ε + ε/2` with `ε = ‖g‖²`. -/
theorem repro_core (P Q : E →ₗ[ℂ] E) (hPs : P.IsSymmetric) (hPi : ∀ v, P (P v) = P v)
    (hQs : Q.IsSymmetric) (V : E ≃ₗᵢ[ℂ] E) (hVQ : ∀ v, V (Q v) = Q (V v))
    (hPQ : ∀ v, P (Q v) = Q (P v)) (c g h : E) (hQc : Q c = c) (hQh : Q h = 0)
    (hcg : ⟪c, g⟫_ℂ = 0) (hn : ‖c + g‖ = 1) (hh : ‖h‖ = ‖g‖) :
    |‖P (V (c + g))‖ ^ 2 - ‖P (V (c + h))‖ ^ 2| ≤ Real.sqrt (‖g‖ ^ 2) + ‖g‖ ^ 2 / 2 := by
  have T1Q : ∀ x, P (V (Q x)) = Q (P (V x)) := fun x => by rw [hVQ, hPQ]
  have T2Q : ∀ x, V (Q x) - P (V (Q x)) = Q (V x - P (V x)) := fun x => by
    rw [T1Q, hVQ, map_sub]
  have hch : ⟪c, h⟫_ℂ = 0 := by rw [← hQc, hQs, hQh, inner_zero_right]
  have o1 : ⟪P (V c), P (V h)⟫_ℂ = 0 := by
    rw [← hQc, T1Q, hQs, ← T1Q, hQh, map_zero, map_zero, inner_zero_right]
  have o2 : ⟪V c - P (V c), V h - P (V h)⟫_ℂ = 0 := by
    rw [← hQc, T2Q, hQs, ← T2Q, hQh, map_zero, map_zero, sub_zero, inner_zero_right]
  have sp : ∀ x, ‖P (V x)‖ ^ 2 + ‖V x - P (V x)‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [← norm_sq_split P hPs hPi, LinearIsometryEquiv.norm_map]
  have hcg' : ⟪P (V c), P (V g)⟫_ℂ + ⟪V c - P (V c), V g - P (V g)⟫_ℂ = 0 := by
    rw [← inner_split P hPs hPi, LinearIsometryEquiv.inner_map_map, hcg]
  have hcgn : ‖c‖ ^ 2 + ‖g‖ ^ 2 = 1 := by
    have := @norm_add_sq ℂ _ _ _ _ c g
    rw [hcg, hn] at this; simpa using this.symm
  have hchn : ‖c + h‖ ^ 2 = 1 := by
    have := @norm_add_sq ℂ _ _ _ _ c h
    rw [hch, hh] at this; simp only [map_zero, mul_zero, add_zero] at this
    rw [this, hcgn]
  have add1 : ∀ x y, P (V (x + y)) = P (V x) + P (V y) := fun x y => by simp
  have add2 : ∀ x y, V (x + y) - P (V (x + y)) = (V x - P (V x)) + (V y - P (V y)) :=
    fun x y => by simp only [map_add]; abel
  have key := pair_bound (P (V c)) (P (V g)) (P (V h)) (V c - P (V c)) (V g - P (V g))
    (V h - P (V h)) hcg' o1 o2
    (by rw [← add1, ← add2, sp, hn]; norm_num)
    (by rw [← add1, ← add2, sp, hchn])
    (by linarith [sp c, sp g])
  rw [← add1, ← add1] at key
  have hg : ‖P (V g)‖ ^ 2 + ‖V g - P (V g)‖ ^ 2 = ‖g‖ ^ 2 := sp g
  rw [hg] at key
  exact key

end Core


section Run

variable {X Y Z S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] [Inhabited S]
  {T : ℕ}

variable (X Y Z S T) in
/-- One step of a reprogramming distinguisher. -/
inductive Step where
  /-- A distinguisher unitary on `X × Y × Z`, controlled by the (read-only) sample registers. -/
  | unitary (U : (Fin T → S) → EuclideanSpace ℂ (X × Y × Z) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (X × Y × Z))
  /-- A query to the random oracle. -/
  | query
  /-- A reprogramming instruction: controlled by the distinguisher register `w`, sample
  `t` from `V w |default⟩` into this step's sample register (the distinguisher receives `t`,
  i.e. the point `pt t` and the side information); in the reprogramming world, then overwrite
  `O(pt t)` with this step's fresh uniform value. -/
  | repro (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)

/-- Whether a step is a query. -/
def Step.isQuery : Step X Y Z S T → Bool
  | .query => true
  | _ => false

/-- Whether a step is a reprogramming instruction. -/
def Step.isRepro : Step X Y Z S T → Bool
  | .repro _ => true
  | _ => false

variable (X Y Z S T) in
/-- A reprogramming distinguisher with `T` steps: an initial state and the steps `0, …, T-1`
(steps `≥ T` are ignored). -/
structure ReproAlg where
  /-- The initial state of the whole system (distinguisher, sample, oracle and fresh registers). -/
  init : St X Y Z S T
  /-- The step schedule. -/
  step : ℕ → Step X Y Z S T

namespace ReproAlg

variable (D : ReproAlg X Y Z S T) (pt : S → X)

/-- The unitary of one step; `b` says whether a reprogramming instruction reprograms. -/
noncomputable def stepOp (b : Bool) (n : Fin T) : Step X Y Z S T → (St X Y Z S T ≃ₗᵢ[ℂ] St X Y Z S T)
  | .unitary U => advU U
  | .query => qry X Y Z S T
  | .repro V => if b then (prep n V).trans (swp X Y Z pt n) else prep n V

/-- The unitary of step `n` under the reprogramming flags `b`. -/
noncomputable def op (b : ℕ → Bool) (n : ℕ) : St X Y Z S T ≃ₗᵢ[ℂ] St X Y Z S T :=
  if h : n < T then stepOp pt (b n) ⟨n, h⟩ (D.step n) else LinearIsometryEquiv.refl ℂ _

/-- Steps `j, …, j + k - 1`. -/
noncomputable def evolve (b : ℕ → Bool) (j : ℕ) : ℕ → (St X Y Z S T ≃ₗᵢ[ℂ] St X Y Z S T)
  | 0 => LinearIsometryEquiv.refl ℂ _
  | k + 1 => (evolve b j k).trans (op D pt b (j + k))

/-- The state after the first `n` steps. -/
noncomputable def run (b : ℕ → Bool) (n : ℕ) : St X Y Z S T := evolve D pt b 0 n D.init

/-- The acceptance probability: after all `T` steps, measure the classical registers and the
oracle table in the computational basis and accept on `acc`. -/
noncomputable def accProb (acc : Cl X Y Z S T → (X → Y) → Bool) (b : ℕ → Bool) : ℝ :=
  basisProb (fun m : Lab X Y Z S T => acc m.1 (fun x => m.2 (Sum.inl x)) = true) (D.run pt b T)

/-- `q̂ n`: the number of queries among steps `0, …, n - 1`. -/
def qhat (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, if (D.step i).isQuery then 1 else 0

/-- The number of reprogramming instructions among the `T` steps. -/
def nRepro : ℕ := ∑ i ∈ Finset.range T, if (D.step i).isRepro then 1 else 0

theorem evolve_succ (b : ℕ → Bool) (j k : ℕ) (v : St X Y Z S T) :
    D.evolve pt b j (k + 1) v = D.op pt b (j + k) (D.evolve pt b j k v) := rfl

theorem evolve_add (b : ℕ → Bool) (j k l : ℕ) (v : St X Y Z S T) :
    D.evolve pt b j (k + l) v = D.evolve pt b (j + k) l (D.evolve pt b j k v) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← add_assoc, evolve_succ, ih, evolve_succ, add_assoc]

theorem op_congr (b b' : ℕ → Bool) (n : ℕ)
    (h : b n = b' n ∨ (D.step n).isRepro = false) : D.op pt b n = D.op pt b' n := by
  unfold op
  split_ifs with hn
  · rcases h with h | h
    · rw [h]
    · cases hs : D.step n with
      | unitary U => rfl
      | query => rfl
      | repro V => rw [hs] at h; simp [Step.isRepro] at h
  · rfl

theorem evolve_congr (b b' : ℕ → Bool) (j k : ℕ)
    (h : ∀ i, j ≤ i → i < j + k → b i = b' i ∨ (D.step i).isRepro = false) :
    D.evolve pt b j k = D.evolve pt b' j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [evolve]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), op_congr D pt b b' _ (h _ (by omega) (by omega))]

/-! ### Invariants -/

theorem norm_evolve (b : ℕ → Bool) (j k : ℕ) (v : St X Y Z S T) :
    ‖D.evolve pt b j k v‖ = ‖v‖ := LinearIsometryEquiv.norm_map _ _

theorem fresh_op (b : ℕ → Bool) (n : ℕ) (v : St X Y Z S T) (hv : Fresh X Y Z S T (n + 1) v) :
    Fresh X Y Z S T (n + 1) (D.op pt b n v) := by
  unfold op
  split_ifs with hn
  · cases D.step n with
    | unitary U => exact hv.advU U
    | query => exact hv.qry
    | repro V =>
      simp only [stepOp]
      split_ifs
      · exact (hv.prep ⟨n, hn⟩ V (by simp)).swp pt _
      · exact hv.prep ⟨n, hn⟩ V (by simp)
  · exact hv

theorem fresh_run (b : ℕ → Bool) (h0 : Fresh X Y Z S T 0 D.init) (n : ℕ) :
    Fresh X Y Z S T n (D.run pt b n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have := D.fresh_op pt b n _ (ih.mono (Nat.le_succ n))
    rw [run, evolve_succ, zero_add]
    exact this

/-- Every step that does not reprogram at step `k` commutes with `Q_k`. -/
theorem Panc_op (k : Fin T) (b : ℕ → Bool) (n : ℕ) (h : n ≠ k.val ∨ b n = false)
    (v : St X Y Z S T) : Panc X Y Z S k (D.op pt b n v) = D.op pt b n (Panc X Y Z S k v) := by
  unfold op
  split_ifs with hn
  · cases D.step n with
    | unitary U => exact Panc_advU k U v
    | query => exact Panc_qry k v
    | repro V =>
      simp only [stepOp]
      split_ifs with hb
      · have hnk : (⟨n, hn⟩ : Fin T) ≠ k := by
          rcases h with h | h
          · exact fun e => h (by rw [← e])
          · simp [h] at hb
        simp only [LinearIsometryEquiv.trans_apply]
        rw [Panc_swp pt k _ hnk, Panc_prep]
      · exact Panc_prep k _ V v
  · rfl

theorem Panc_evolve (k : Fin T) (b : ℕ → Bool) (j l : ℕ)
    (h : ∀ i, j ≤ i → i < j + l → i ≠ k.val ∨ b i = false) (v : St X Y Z S T) :
    Panc X Y Z S k (D.evolve pt b j l v) = D.evolve pt b j l (Panc X Y Z S k v) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [evolve_succ, evolve_succ, D.Panc_op pt k b _ (h _ (by omega) (by omega)),
      ih (fun i h1 h2 => h i h1 (by omega))]

theorem Nexp_run_false (hN : ∀ x, Pora X Y Z S T x D.init = D.init) (hn : ‖D.init‖ = 1)
    (n : ℕ) : Nexp X Y Z S T (D.run pt (fun _ => false) n) ≤ D.qhat n := by
  induction n with
  | zero =>
    simp [run, evolve, qhat, Nexp, hN]
  | succ n ih =>
    have hq : (D.qhat (n + 1) : ℝ) = D.qhat n + if (D.step n).isQuery then 1 else 0 := by
      unfold qhat; rw [Finset.sum_range_succ, Nat.cast_add]; congr 1; split_ifs <;> simp
    have hnorm : ‖D.run pt (fun _ => false) n‖ = 1 := by rw [run, norm_evolve, hn]
    have hstep : D.run pt (fun _ => false) (n + 1) =
        D.op pt (fun _ => false) n (D.run pt (fun _ => false) n) := by
      rw [run, evolve_succ, zero_add]; rfl
    rw [hq, hstep]
    unfold op
    by_cases hT : n < T
    · rw [dif_pos hT]
      cases hs : D.step n with
      | unitary U =>
        rw [if_neg (by simp [Step.isQuery]), add_zero]
        exact (Nexp_advU U _).le.trans ih
      | query =>
        rw [if_pos (show (Step.query : Step X Y Z S T).isQuery = true from rfl)]
        have := Nexp_qry_le (D.run pt (fun _ => false) n)
        rw [hnorm, one_pow] at this
        exact le_trans this (by linarith)
      | repro V =>
        rw [if_neg (by simp [Step.isQuery]), add_zero]
        exact (Nexp_prep ⟨n, hT⟩ V _).le.trans ih
    · rw [dif_neg hT]
      have : (0 : ℝ) ≤ if (D.step n).isQuery then 1 else 0 := by split_ifs <;> norm_num
      exact le_trans ih (by linarith)

/-! ### The hybrid step (GHHM Thm. 6) -/

/-- The hybrid flags: reprogram exactly the instructions at steps `≥ k`. -/
def hyb (k : ℕ) : ℕ → Bool := fun n => decide (k ≤ n)

/-- **One hybrid step = GHHM Theorem 6** (adaptive single reprogramming with side
information). The hybrids `hyb k` and `hyb (k+1)` differ only in whether the instruction at step
`k` reprograms; everything before step `k` is the first stage `D₀` (it makes `q̂ k` queries and
chooses the distribution through `V`), everything after is the second stage `D₁`. -/
theorem hyb_succ_ne (k i : ℕ) (h : i ≠ k) : hyb (k + 1) i = hyb k i := by
  unfold hyb
  by_cases h1 : k + 1 ≤ i
  · simp [h1, show k ≤ i by omega]
  · simp [h1, show ¬ k ≤ i by omega]

theorem hyb_step (acc : Cl X Y Z S T → (X → Y) → Bool) (k : ℕ) (hk : k < T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (hstep : D.step k = .repro V)
    (pm : ℝ) (hpm : 0 ≤ pm)
    (hV : ∀ w x, ∑ t ∈ Finset.univ.filter (fun t => pt t = x),
      ‖V w (EuclideanSpace.single default 1) t‖ ^ 2 ≤ pm)
    (hn : ‖D.init‖ = 1) (hunif : ∀ i, avg (fun _ : Cl X Y Z S T => i) D.init = D.init)
    (h0 : Fresh X Y Z S T 0 D.init) :
    |D.accProb pt acc (hyb (k + 1)) - D.accProb pt acc (hyb k)| ≤
      Real.sqrt (D.qhat k * pm) + D.qhat k * pm / 2 := by
  set kk : Fin T := ⟨k, hk⟩ with hkk
  set ψ := D.run pt (fun _ => false) k with hψ
  set a := prep kk V ψ with ha
  set r := T - (k + 1) with hr
  set W := D.evolve pt (hyb k) (k + 1) r with hWdef
  have hsplit : ∀ (b : ℕ → Bool) (v : St X Y Z S T),
      D.evolve pt b 0 T v = D.evolve pt b (k + 1) r (D.evolve pt b 0 (k + 1) v) := by
    intro b v
    have := D.evolve_add pt b 0 (k + 1) r v
    rwa [zero_add, show k + 1 + r = T by omega] at this
  have hpre : ∀ b : ℕ → Bool, (∀ i, i < k → b i = false) →
      D.evolve pt b 0 k D.init = ψ := fun b hb => by
    rw [hψ, run]
    exact congrArg (· D.init) (D.evolve_congr pt b _ 0 k fun i _ hi => Or.inl (hb i (by omega)))
  have hW : D.evolve pt (hyb (k + 1)) (k + 1) r = W :=
    D.evolve_congr pt _ _ _ _ fun i hi _ => Or.inl (hyb_succ_ne k i (by omega))
  have hopk : ∀ b : ℕ → Bool, D.op pt b k = stepOp pt (b k) kk (.repro V) := fun b => by
    unfold op; rw [dif_pos hk, hstep]
  have hrun1 : D.run pt (hyb (k + 1)) T = W a := by
    rw [run, hsplit, hW, evolve_succ, zero_add,
      hpre (hyb (k + 1)) (fun i hi => by simp [hyb]; omega), hopk]
    simp [stepOp, hyb, ha]
  have hrun0 : D.run pt (hyb k) T = W (swp X Y Z pt kk a) := by
    rw [run, hsplit, ← hWdef, evolve_succ, zero_add,
      hpre (hyb k) (fun i hi => by simp [hyb]; omega), hopk]
    simp [stepOp, hyb, ha]
  have hQψ : Panc X Y Z S kk ψ = ψ := by
    rw [hψ, run, D.Panc_evolve pt kk _ 0 k (fun i _ _ => Or.inr rfl)]
    exact congrArg (D.evolve pt (fun _ => false) 0 k) (hunif (Sum.inr kk))
  have hQa : Panc X Y Z S kk a = a := by rw [ha, Panc_prep, hQψ]
  have hPc : Pctl Y Z pt kk (Pctl Y Z pt kk a) = Pctl Y Z pt kk a := avg_idem _ _
  have hQc : Panc X Y Z S kk (Pctl Y Z pt kk a) = Pctl Y Z pt kk a := by
    simp only [Panc, Pctl] at hQa ⊢
    rw [avg_comm, hQa]
  have hca : Pctl Y Z pt kk a + (a - Pctl Y Z pt kk a) = a := by abel
  have hswa : swp X Y Z pt kk a =
      Pctl Y Z pt kk a + swp X Y Z pt kk (a - Pctl Y Z pt kk a) := by
    conv_lhs => rw [← hca]
    rw [map_add, swp_fixed pt kk _ hQc hPc]
  have hQh : Panc X Y Z S kk (swp X Y Z pt kk (a - Pctl Y Z pt kk a)) = 0 := by
    rw [Panc_swp_self, map_sub, hPc, sub_self, map_zero]
  have hcg : ⟪Pctl Y Z pt kk a, a - Pctl Y Z pt kk a⟫_ℂ = 0 := by
    have hs := avg_isSymmetric (Y := Y)
      (fun c : Cl X Y Z S T => (Sum.inl (pt (c.2 kk)) : X ⊕ Fin T))
    simp only [Pctl]
    rw [hs, map_sub, avg_idem, sub_self, inner_zero_right]
  have hna : ‖Pctl Y Z pt kk a + (a - Pctl Y Z pt kk a)‖ = 1 := by
    rw [hca, ha, LinearIsometryEquiv.norm_map, hψ, run, norm_evolve, hn]
  have hWQ : ∀ v, W (Panc X Y Z S kk v) = Panc X Y Z S kk (W v) := fun v =>
    (D.Panc_evolve pt kk (hyb k) (k + 1) r
      (fun i hi _ => Or.inl (by show i ≠ k; omega)) v).symm
  have core := repro_core
    (mask (fun m : Lab X Y Z S T => acc m.1 (fun x => m.2 (Sum.inl x)) = true))
    (Panc X Y Z S kk) (mask_isSymmetric _) (mask_mask _) (avg_isSymmetric _) W hWQ
    (fun v => mask_Panc acc kk v) (Pctl Y Z pt kk a) (a - Pctl Y Z pt kk a)
    (swp X Y Z pt kk (a - Pctl Y Z pt kk a)) hQc hQh hcg hna
    (LinearIsometryEquiv.norm_map _ _)
  rw [hca, ← hswa] at core
  have heps : ‖a - Pctl Y Z pt kk a‖ ^ 2 ≤ D.qhat k * pm := by
    have e1 := eps_le pt kk V pm hpm hV ψ
      (fun c f hc => D.fresh_run pt _ h0 k c f ⟨kk, le_refl _, hc⟩)
    have e2 := D.Nexp_run_false pt (fun x => hunif _) hn k
    calc ‖a - Pctl Y Z pt kk a‖ ^ 2 ≤ pm * Nexp X Y Z S T ψ := e1
      _ ≤ pm * D.qhat k := mul_le_mul_of_nonneg_left e2 hpm
      _ = _ := mul_comm _ _
  unfold accProb
  rw [hrun1, hrun0, ← norm_mask_sq, ← norm_mask_sq]
  refine core.trans ?_
  have := Real.sqrt_le_sqrt heps
  linarith

/-! ### The adaptive reprogramming theorem -/

/-- **GHHM21 Theorem 1 (adaptive reprogramming), formalized.** A distinguisher `D` with `T`
steps (unitaries controlled by the read-only sample registers, queries to the purified random
oracle, reprogramming instructions with adaptively chosen distributions and side information)
starting from a unit state in which the oracle and fresh registers are uniform and the sample
registers are fresh. If the instruction at step `k` puts probability at most `pm k` on each
point `x` (for every value of the controlling register), then
`|Pr[no reprogramming ⇒ 1] - Pr[reprogramming ⇒ 1]| ≤ ∑_{instructions k} (√(q̂ₖ pm k) + q̂ₖ pm k / 2)`
with `q̂ₖ` the number of queries before step `k`. -/
theorem ghhm_adaptive (acc : Cl X Y Z S T → (X → Y) → Bool) (pm : ℕ → ℝ)
    (hpm : ∀ k, 0 ≤ pm k)
    (hV : ∀ k V, k < T → D.step k = .repro V → ∀ w x,
      ∑ t ∈ Finset.univ.filter (fun t => pt t = x),
        ‖V w (EuclideanSpace.single default 1) t‖ ^ 2 ≤ pm k)
    (hn : ‖D.init‖ = 1) (hunif : ∀ i, avg (fun _ : Cl X Y Z S T => i) D.init = D.init)
    (h0 : Fresh X Y Z S T 0 D.init) :
    |D.accProb pt acc (fun _ => false) - D.accProb pt acc (fun _ => true)| ≤
      ∑ k ∈ Finset.range T, if (D.step k).isRepro then
        Real.sqrt (D.qhat k * pm k) + D.qhat k * pm k / 2 else 0 := by
  have hF : D.accProb pt acc (fun _ => false) = D.accProb pt acc (hyb T) := by
    unfold accProb run
    rw [D.evolve_congr pt (fun _ => false) (hyb T) 0 T
      (fun i _ hi => Or.inl (by simp [hyb]; omega))]
  have hT' : D.accProb pt acc (fun _ => true) = D.accProb pt acc (hyb 0) := by
    unfold accProb run
    rw [D.evolve_congr pt (fun _ => true) (hyb 0) 0 T (fun i _ _ => Or.inl (by simp [hyb]))]
  rw [hF, hT', show D.accProb pt acc (hyb T) - D.accProb pt acc (hyb 0) =
      ∑ k ∈ Finset.range T, (D.accProb pt acc (hyb (k + 1)) - D.accProb pt acc (hyb k)) from
    (Finset.sum_range_sub (fun k => D.accProb pt acc (hyb k)) T).symm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk : k < T := Finset.mem_range.1 hk
  by_cases hr : (D.step k).isRepro = true
  · cases hs : D.step k with
    | repro V =>
      rw [if_pos (show (Step.repro V : Step X Y Z S T).isRepro = true from rfl)]
      exact D.hyb_step pt acc k hk V hs (pm k) (hpm k) (hV k V hk hs) hn hunif h0
    | unitary U => rw [hs] at hr; simp [Step.isRepro] at hr
    | query => rw [hs] at hr; simp [Step.isRepro] at hr
  · have hr' : (D.step k).isRepro = false := by simpa using hr
    have : D.accProb pt acc (hyb (k + 1)) = D.accProb pt acc (hyb k) := by
      unfold accProb run
      rw [D.evolve_congr pt (hyb (k + 1)) (hyb k) 0 T (fun i _ _ => by
        by_cases hi : i = k
        · subst hi; exact Or.inr hr'
        · exact Or.inl (hyb_succ_ne k i hi))]
    rw [this, sub_self, abs_zero, if_neg hr]

/-- **GHHM Theorem 6 (a single reprogramming instruction).** If the only instruction is at
step `k`, then `|Pr[no reprogramming ⇒ 1] - Pr[reprogramming ⇒ 1]| ≤ √(q̂ₖ p) + q̂ₖ p / 2`. -/
theorem ghhm_single (acc : Cl X Y Z S T → (X → Y) → Bool) (k : ℕ) (hk : k < T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (hstep : D.step k = .repro V)
    (honly : ∀ i, i < T → (D.step i).isRepro → i = k)
    (pm : ℝ) (hpm : 0 ≤ pm)
    (hV : ∀ w x, ∑ t ∈ Finset.univ.filter (fun t => pt t = x),
      ‖V w (EuclideanSpace.single default 1) t‖ ^ 2 ≤ pm)
    (hn : ‖D.init‖ = 1) (hunif : ∀ i, avg (fun _ : Cl X Y Z S T => i) D.init = D.init)
    (h0 : Fresh X Y Z S T 0 D.init) :
    |D.accProb pt acc (fun _ => false) - D.accProb pt acc (fun _ => true)| ≤
      Real.sqrt (D.qhat k * pm) + D.qhat k * pm / 2 := by
  have h := D.ghhm_adaptive pt acc (fun _ => pm) (fun _ => hpm)
    (fun i W hi hW => by
      have := honly i hi (by simp [hW, Step.isRepro]); subst this
      rw [hstep] at hW; cases hW; exact hV) hn hunif h0
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_eq_single k]
  · simp [hstep, Step.isRepro]
  · intro i hi hik
    have : (D.step i).isRepro = false := by
      by_contra hc
      exact hik (honly i (Finset.mem_range.1 hi) (by simpa using hc))
    simp [this]
  · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'

/-- **The uniform corollary used by the paper** (`thm:qrej`, hop `G0 → G1`). At most `R`
reprogramming instructions, each putting probability at most `pmax` on every point, and at most
`Q` queries before each instruction:
`|Pr[G0 ⇒ 1] - Pr[G1 ⇒ 1]| ≤ R (√(Q pmax) + Q pmax / 2)`. -/
theorem ghhm_uniform (acc : Cl X Y Z S T → (X → Y) → Bool) (pmax Q : ℝ) (R : ℕ)
    (hpm : 0 ≤ pmax) (hQ0 : 0 ≤ Q)
    (hV : ∀ k V, k < T → D.step k = .repro V → ∀ w x,
      ∑ t ∈ Finset.univ.filter (fun t => pt t = x),
        ‖V w (EuclideanSpace.single default 1) t‖ ^ 2 ≤ pmax)
    (hQ : ∀ k, k < T → (D.step k).isRepro → (D.qhat k : ℝ) ≤ Q)
    (hR : D.nRepro ≤ R)
    (hn : ‖D.init‖ = 1) (hunif : ∀ i, avg (fun _ : Cl X Y Z S T => i) D.init = D.init)
    (h0 : Fresh X Y Z S T 0 D.init) :
    |D.accProb pt acc (fun _ => false) - D.accProb pt acc (fun _ => true)| ≤
      R * (Real.sqrt (Q * pmax) + Q * pmax / 2) := by
  have h := D.ghhm_adaptive pt acc (fun _ => pmax) (fun _ => hpm) hV hn hunif h0
  refine h.trans ?_
  have hB : 0 ≤ Real.sqrt (Q * pmax) + Q * pmax / 2 :=
    add_nonneg (Real.sqrt_nonneg _) (by have := mul_nonneg hQ0 hpm; linarith)
  calc _ ≤ ∑ k ∈ Finset.range T, if (D.step k).isRepro then
          (Real.sqrt (Q * pmax) + Q * pmax / 2) else 0 := by
        refine Finset.sum_le_sum fun k hk => ?_
        split_ifs with hr
        · have h1 : (D.qhat k : ℝ) * pmax ≤ Q * pmax :=
            mul_le_mul_of_nonneg_right (hQ k (Finset.mem_range.1 hk) hr) hpm
          have h2 := Real.sqrt_le_sqrt h1
          linarith
        · exact le_refl _
    _ = (D.nRepro : ℝ) * (Real.sqrt (Q * pmax) + Q * pmax / 2) := by
        rw [nRepro, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
    _ ≤ R * (Real.sqrt (Q * pmax) + Q * pmax / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hR) hB

end ReproAlg

end Run

end QROM
