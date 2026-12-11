import Mathlib

/-!
# Conditioning on a likely event, selection among runs, and rejection-sampled candidates

Finite probability spaces given by nonnegative real weights `p : Ω → ℝ` summing to `1`.

* `rem:badseeds`, `prop:keybias`, `cor:depth0`, `thm:minority`(c): conditioning on an event `E`
  with `Pr[Eᶜ] ≤ ε < 1` multiplies the probability of any event by at most `1/(1−ε)`
  (`cond_le_factor`) and moves it by at most `Pr[Eᶜ]` (`cond_sub_le`, `sub_cond_le`), with equality
  at `F = Eᶜ` (`cond_compl_gap`): the statistical distance is exactly `Pr[Eᶜ]`.
* `thm:rej`, game `G₂`: conditioning on rejection, of probability `≥ p₀`, raises the probability
  of any point by at most `1/p₀` (`cond_le_of_ge`).
* `rem:badseeds` / `prop:keybias`: an adopted key chosen among `R` runs satisfies an event with
  probability at most the sum over runs (`select_le_sum`), hence at most `R·π/(1−ε)`
  (`select_le_factor`); the uniform run guess `j` hits the adopted run with
  `Σ_j Pr[a = j ∧ F] = Pr[F]` (`guess_sum`).
* `lem:keydist`, `lem:otheropen`: for uniform candidates, the number of candidate vectors with a
  given validity pattern and given kept values does not depend on the kept values
  (`reject_count`, `reject_count_indep`), so given the opened pattern the kept values are uniform
  on the valid set; a one-time pad `a − r` with `r` uniform is uniform for every `a` (`otp_count`).
-/

open Finset

namespace CertTowers.Conditioning

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `Pr[E]` for weights `p`. -/
def prob (p : Ω → ℝ) (E : Finset Ω) : ℝ := ∑ ω ∈ E, p ω

/-- `Pr[F | E]`. -/
noncomputable def cond (p : Ω → ℝ) (E F : Finset Ω) : ℝ := prob p (F ∩ E) / prob p E

section
variable {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
include hp

theorem prob_nonneg (E : Finset Ω) : 0 ≤ prob p E := sum_nonneg fun ω _ => hp ω

theorem prob_mono {E F : Finset Ω} (h : E ⊆ F) : prob p E ≤ prob p F :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hp ω

include h1

theorem prob_compl (E : Finset Ω) : prob p Eᶜ = 1 - prob p E := by
  unfold prob
  rw [← h1, ← sum_add_sum_compl E p]; ring

theorem prob_le_one (E : Finset Ω) : prob p E ≤ 1 := by
  have := prob_nonneg hp Eᶜ; rw [prob_compl hp h1] at this; linarith

omit h1 in
/-- `Pr[F | E] ≤ Pr[F] / Pr[E]`. -/
theorem cond_le_div (E F : Finset Ω) (hE : 0 < prob p E) : cond p E F ≤ prob p F / prob p E :=
  div_le_div_of_nonneg_right (prob_mono hp inter_subset_left) hE.le

omit h1 in
/-- **`thm:rej`, game `G₂`.** If `Pr[E] ≥ p₀ > 0`, conditioning on `E` raises the probability of
any event by at most `1/p₀`: `Pr[F | E] ≤ Pr[F]/p₀`. -/
theorem cond_le_of_ge (E F : Finset Ω) {p₀ : ℝ} (hp₀ : 0 < p₀) (hE : p₀ ≤ prob p E) :
    cond p E F ≤ prob p F / p₀ :=
  (cond_le_div hp E F (lt_of_lt_of_le hp₀ hE)).trans
    (div_le_div_of_nonneg_left (prob_nonneg hp F) hp₀ hE)

/-- **`rem:badseeds`: the factor `1/(1−ε)`.** If `Pr[Eᶜ] ≤ ε < 1`, then for every event `F`,
`Pr[F | E] ≤ Pr[F]/(1−ε)`. -/
theorem cond_le_factor (E F : Finset Ω) {ε : ℝ} (hε : prob p Eᶜ ≤ ε) (hε1 : ε < 1) :
    cond p E F ≤ prob p F / (1 - ε) := by
  have : 1 - ε ≤ prob p E := by rw [prob_compl hp h1] at hε; linarith
  exact cond_le_of_ge hp E F (by linarith) this

/-- **`rem:badseeds`: statistical distance, upper side.** `Pr[F | E] ≤ Pr[F] + Pr[Eᶜ]`. -/
theorem cond_sub_le (E F : Finset Ω) (hE : 0 < prob p E) :
    cond p E F ≤ prob p F + prob p Eᶜ := by
  unfold cond
  rw [div_le_iff₀ hE, prob_compl hp h1]
  have hFE : prob p (F ∩ E) ≤ prob p F := prob_mono hp inter_subset_left
  have hFE' : prob p (F ∩ E) ≤ prob p E := prob_mono hp inter_subset_right
  have hE1 : prob p E ≤ 1 := prob_le_one hp h1 E
  have h0 : 0 ≤ prob p (F ∩ E) := prob_nonneg hp _
  nlinarith

/-- **`rem:badseeds`: statistical distance, lower side.** `Pr[F] ≤ Pr[F | E] + Pr[Eᶜ]`. -/
theorem sub_cond_le (E F : Finset Ω) (hE : 0 < prob p E) :
    prob p F ≤ cond p E F + prob p Eᶜ := by
  have hsplit : prob p F = prob p (F ∩ E) + prob p (F \ E) := by
    unfold prob; rw [← sum_union (disjoint_sdiff_inter F E).symm]
    congr 1; ext x; simp [mem_inter, mem_sdiff]; tauto
  have hd : prob p (F \ E) ≤ prob p Eᶜ := prob_mono hp (fun x hx => by
    simp only [mem_sdiff] at hx; simpa using hx.2)
  have hc : prob p (F ∩ E) ≤ cond p E F := by
    unfold cond
    rw [le_div_iff₀ hE]
    have := prob_le_one hp h1 E
    have := prob_nonneg hp (F ∩ E)
    nlinarith
  linarith

/-- **`rem:badseeds`: the statistical distance is exactly `Pr[Eᶜ]`.** Every event moves by at
most `Pr[Eᶜ]`, and `F = Eᶜ` moves by exactly that. With `Pr[Eᶜ] ≤ 2^{-37.99}` this is the
paper's "statistical distance at most `2^{-37.99}`". -/
theorem cond_compl_gap (E : Finset Ω) (hE : 0 < prob p E) :
    (∀ F, |cond p E F - prob p F| ≤ prob p Eᶜ) ∧ prob p Eᶜ - cond p E Eᶜ = prob p Eᶜ := by
  refine ⟨fun F => abs_sub_le_iff.2 ⟨by linarith [cond_sub_le hp h1 E F hE],
    by linarith [sub_cond_le hp h1 E F hE]⟩, ?_⟩
  have : Eᶜ ∩ E = ∅ := by ext x; simp
  simp [cond, this, prob]

end

/-! ## Selection among runs (`prop:keybias`) -/

section
variable {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
include hp

/-- **`prop:keybias` / `rem:badseeds`: the adopted key is one of `R` keys.** For any adopted index
`a ω : Fin R` and per-run events `F i`, `Pr[F_{a}] ≤ Σ_i Pr[F_i]`. -/
theorem select_le_sum {R : ℕ} (a : Ω → Fin R) (F : Fin R → Ω → Prop) [∀ i, DecidablePred (F i)] :
    prob p (univ.filter fun ω => F (a ω) ω) ≤ ∑ i, prob p (univ.filter (F i)) := by
  unfold prob
  calc ∑ ω ∈ univ.filter (fun ω => F (a ω) ω), p ω
      = ∑ i, ∑ ω ∈ (univ.filter fun ω => F (a ω) ω).filter (fun ω => a ω = i), p ω := by
        rw [sum_fiberwise]
    _ ≤ ∑ i, ∑ ω ∈ univ.filter (F i), p ω := by
        refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hp ω
        intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω ⊢
        exact hω.2 ▸ hω.1

/-- **`rem:badseeds`: "any event's probability grows by at most `R/(1−2^{-37.99})`".** If each run's
key satisfies the event with probability at most `π/(1−ε)` (the conditioned law, `cond_le_factor`),
the adopted key does with probability at most `R·π/(1−ε)`. -/
theorem select_le_factor {R : ℕ} (a : Ω → Fin R) (F : Fin R → Ω → Prop)
    [∀ i, DecidablePred (F i)] {π ε : ℝ} (h : ∀ i, prob p (univ.filter (F i)) ≤ π / (1 - ε)) :
    prob p (univ.filter fun ω => F (a ω) ω) ≤ R * (π / (1 - ε)) := by
  refine (select_le_sum hp a F).trans ?_
  simpa using sum_le_sum fun i (_ : i ∈ univ) => h i

omit hp in
/-- **`prop:keybias`, the guessing step.** For an adopted run `a` and any event `F`,
`Σ_j Pr[a = j ∧ F] = Pr[F]`; so a guess `j` uniform on `R` runs and independent of `(a, F)` has
`Pr[a = j ∧ F] = Pr[F]/R`. -/
theorem guess_sum {R : ℕ} (a : Ω → Fin R) (F : Finset Ω) :
    ∑ j, prob p (F.filter fun ω => a ω = j) = prob p F := by
  unfold prob; exact sum_fiberwise F a p

end

/-! ## Rejection-sampled candidates (`lem:keydist`, `lem:otheropen`) -/

section
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Candidate vectors `x : ι → α` with validity pattern `π` (`x i ∈ V ↔ π i`) whose values at the
kept positions `T` (all valid) are `s`. -/
def rejSet (V : Finset α) (π : ι → Bool) (T : Finset ι) (s : ι → α) : Finset (ι → α) :=
  univ.filter fun x => (∀ i, (x i ∈ V ↔ π i = true)) ∧ ∀ i ∈ T, x i = s i

/-- **Rejection sampling, the count.** For kept positions `T` that are valid in `π` and kept values
`s` in `V`, the number of candidate vectors with pattern `π` and kept values `s` is
`∏_i (1 if i ∈ T, |V| if i valid, |α| − |V| otherwise)`, which does not depend on `s`. -/
theorem reject_count (V : Finset α) (π : ι → Bool) (T : Finset ι) (s : ι → α)
    (hT : ∀ i ∈ T, π i = true) (hs : ∀ i ∈ T, s i ∈ V) :
    (rejSet V π T s).card =
      ∏ i, (if i ∈ T then 1 else if π i = true then V.card else (univ \ V).card) := by
  have : rejSet V π T s = Fintype.piFinset fun i =>
      if i ∈ T then {s i} else if π i = true then V else univ \ V := by
    ext x
    simp only [rejSet, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ T
      · simp [hi, h2 i hi]
      · by_cases hπ : π i = true
        · simp [hi, hπ, (h1 i).2 hπ]
        · simp only [hi, hπ, Bool.false_eq_true, ite_false, mem_sdiff, mem_univ, true_and]
          exact fun h => hπ ((h1 i).1 h)
    · intro h
      refine ⟨fun i => ?_, fun i hi => by simpa [hi] using h i⟩
      have hi := h i
      by_cases hiT : i ∈ T
      · simp only [hiT, ite_true, mem_singleton] at hi
        rw [hi]; exact ⟨fun _ => hT i hiT, fun _ => hs i hiT⟩
      · by_cases hπ : π i = true
        · simp only [hiT, hπ, ite_false, ite_true] at hi; exact ⟨fun _ => hπ, fun _ => hi⟩
        · simp only [hiT, hπ, Bool.false_eq_true, ite_false, mem_sdiff, mem_univ, true_and] at hi
          exact ⟨fun h => absurd h hi, fun h => absurd h hπ⟩
  rw [this, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **`lem:keydist`, `lem:otheropen`: given the opened validity pattern, the kept values are
uniform on the valid set.** The count is the same for any two admissible kept-value vectors. -/
theorem reject_count_indep (V : Finset α) (π : ι → Bool) (T : Finset ι) (s s' : ι → α)
    (hT : ∀ i ∈ T, π i = true) (hs : ∀ i ∈ T, s i ∈ V) (hs' : ∀ i ∈ T, s' i ∈ V) :
    (rejSet V π T s).card = (rejSet V π T s').card := by
  rw [reject_count V π T s hT hs, reject_count V π T s' hT hs']

/-- `lem:keydist`: a half-byte is valid (`b < 9`) for 9 of 16 values, so each candidate is
valid with probability `9/16`, and `η − b` with `η = 4` maps the 9 valid values bijectively onto
`{−4, …, 4}`. -/
theorem halfbyte_valid :
    ((univ : Finset (Fin 16)).filter fun b : Fin 16 => b.val < 9).card = 9 ∧
      Function.Injective (fun b : Fin 9 => (4 : ℤ) - b) ∧
      ∀ b : Fin 9, -4 ≤ (4 : ℤ) - b ∧ (4 : ℤ) - b ≤ 4 := by
  refine ⟨by decide, fun a b h => by simp at h; exact Fin.ext (by exact_mod_cast h), fun b => ?_⟩
  have := b.isLt; constructor <;> omega

end

/-- **`lem:otheropen`: one-time pad.** For a mask `r` uniform on a finite additive group, each
value `v` of `a − r` has exactly one preimage, for every `a`. -/
theorem otp_count {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a v : G) :
    (univ.filter fun r : G => a - r = v).card = 1 := by
  rw [card_eq_one]
  refine ⟨-v + a, ?_⟩
  ext r
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [h]; abel

end CertTowers.Conditioning
