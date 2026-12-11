import LeanGames.CompH6

/-!
# `thm:comp`, `H₄` and `H₆`: the conditioning on `d = 0` (`rem:badseeds`)

The model's `AD` (ExpandA's output, `CompModel`) is conditioned on `d = 0`. Here it is tied to an
unconditioned distribution `AD₀` (FIPS 204's ExpandA) by `IsCond AD AD₀ good` (`good` is `d = 0`),
and every game that draws `A` first loses at most the factor `1/(1 − Pr[d > 0])`:

* `cond_le_factor`: `Pr_{AD}[E] ≤ Pr_{AD₀}[E] / (1 − δ)` whenever `Pr_{AD₀}[d > 0] ≤ δ`
  (`Pr[E | d = 0] ≤ Pr[E] / Pr[d = 0]`, the step of `H₄` and `H₆`);
* `msis_cond`: the MSIS experiment of `H₄` for the conditioned `A` against the one for `AD₀`.

The value `Pr[d > 0] ≤ 2^{-37.99}` is a named hypothesis where it is used (`H6Main`).
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Comp

section Cond

variable {α β : Type}

/-- **`AD` is `AD₀` conditioned on `good`** (`d = 0`): each value's probability is its
`AD₀`-probability divided by `Pr_{AD₀}[good]` on `good`, and `0` off it. -/
def IsCond (AD AD₀ : ProbComp α) (good : α → Prop) [DecidablePred good] : Prop :=
  ∀ a, Pr{let x ← AD}[x = a] =
    if good a then Pr{let x ← AD₀}[x = a] / Pr{let x ← AD₀}[good x] else 0

/-- **The cost of conditioning on `d = 0` (`thm:comp`, `H₄` and `H₆`; `rem:badseeds`).** For a game
that draws `A` first, `Pr[E | d = 0] ≤ Pr[E] / (1 − δ)` whenever `Pr[d > 0] ≤ δ`:
`Pr_{AD}[E] ≤ (1 − δ)⁻¹ Pr_{AD₀}[E]`.

This is `CertTowers.Conditioning.cond_le_factor` (finite weights, `lean/`) restated on `ProbComp`.
No hypothesis on `δ`: for `δ ≥ 1` the factor is `∞`. -/
theorem cond_le_factor (AD AD₀ : ProbComp α) (good : α → Prop) [DecidablePred good]
    (hc : IsCond AD AD₀ good) (δ : ℝ≥0∞) (hδ : Pr{let x ← AD₀}[¬ good x] ≤ δ)
    (g : α → ProbComp β) (p : β → Prop) :
    Pr{let y ← AD >>= g}[p y] ≤ (1 - δ)⁻¹ * Pr{let y ← AD₀ >>= g}[p y] := by
  have hg : 1 - δ ≤ Pr{let x ← AD₀}[good x] := by
    have h := prEvent_not_eq_one_sub AD₀ fun x => ¬ good x
    simp only [not_not] at h
    rw [h]
    exact tsub_le_tsub_left hδ 1
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  rw [hc a, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  split_ifs
  · rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul' (ENNReal.inv_le_inv.2 hg) le_rfl
  · exact zero_le

end Cond

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-- The system with ExpandA's distribution replaced by `AD₀`. -/
def withAD (AD₀ : ProbComp AM) : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig :=
  { P with AD := AD₀ }

/-- **The MSIS term with `d = 0` (`thm:comp`, `H₄`).** The MSIS experiment for the conditioned `A`
is at most `(1 − δ)⁻¹` times the one for `AD₀` (FIPS 204's unconditioned `A`), whenever
`Pr_{AD₀}[d > 0] ≤ δ`. -/
theorem msis_cond {Sol : Type} (isSol : AM → Sol → Bool) (AD₀ : ProbComp AM) (good : AM → Prop)
    [DecidablePred good] (hc : IsCond P.AD AD₀ good) (δ : ℝ≥0∞)
    (hδ : Pr{let x ← AD₀}[¬ good x] ≤ δ) (B : AM → ProbComp Sol) :
    Pr{let b ← msisExp P isSol B}[b = true] ≤
      (1 - δ)⁻¹ * Pr{let b ← msisExp (withAD P AD₀) isSol B}[b = true] :=
  cond_le_factor P.AD AD₀ good hc δ hδ _ _

end LeanGames.Comp
