import LeanGames.CompH4

/-!
# `prop:keycheck` for the lattice check (restated from `CertTowers.Custody`)

The check of a handover on `A : (Z_q)^n → (Z_q)^m`, true key `(s₁, s₂)` and deviation
`Δ = (Δ₁, Δ₂)`: it opens `r = AΔ₁ + Δ₂` and passes when `r = 0` and the dealt key `s + Δ` is short
(`‖·‖_∞ ≤ η`).

* `keycheck_msis`: a passing `Δ ≠ 0` for a short true key gives `y = (Δ₂, Δ₁)`, a solution of
  `[I | A] y = 0` with `‖y‖_∞ ≤ 2η` that is nonzero mod `q` (when `2η < q`);
* `kcheck_honest`, `kcheck_sound`: the hypotheses `hhon` and `hsound` of `hop_H4` for this check.
-/

set_option linter.unusedSectionVars false

namespace LeanGames.Comp.KeyCheck

variable {q n m : ℕ} [NeZero q]

/-- Integer vectors mod `q`. -/
def cv {k : ℕ} (v : Fin k → ℤ) : Fin k → ZMod q := fun i => (v i : ZMod q)

/-- `‖v‖_∞ ≤ η`. -/
def short {k : ℕ} (η : ℤ) (v : Fin k → ℤ) : Prop := ∀ i, |v i| ≤ η

instance {k : ℕ} (η : ℤ) (v : Fin k → ℤ) : Decidable (short η v) :=
  inferInstanceAs (Decidable (∀ i, |v i| ≤ η))

lemma cv_add {k : ℕ} (a b : Fin k → ℤ) : (cv (a + b) : Fin k → ZMod q) = cv a + cv b := by
  ext i; simp [cv]

lemma short_sub {k : ℕ} {η : ℤ} {a b : Fin k → ℤ} (ha : short η a) (hb : short η b) :
    short (2 * η) (a - b) := fun i => by
  have := ha i; have := hb i
  simp only [Pi.sub_apply]
  rw [abs_le] at *; constructor <;> linarith

lemma cv_eq_zero_iff {k : ℕ} {η : ℤ} (hq : 2 * η < q) {y : Fin k → ℤ} (hy : short (2 * η) y) :
    (cv y : Fin k → ZMod q) = 0 ↔ y = 0 := by
  constructor
  · intro h; ext i
    have h1 : ((y i : ℤ) : ZMod q) = 0 := congrFun h i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact Int.eq_zero_of_abs_lt_dvd h1 (lt_of_le_of_lt (hy i) hq)
  · rintro rfl; ext i; simp [cv]

variable (A : (Fin n → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q))

/-- **`prop:keycheck`, `keycheck_msis`.** If the true key is short, the dealt key `s + Δ` is short,
`r = AΔ₁ + Δ₂ = 0`, `Δ ≠ 0` and `2η < q`, then `y = (Δ₂, Δ₁)` solves `[I | A] y = 0` mod `q` with
`‖y‖_∞ ≤ 2η` and is nonzero mod `q`.

Differences from the paper: vectors over `ℤ` with `A` linear over `ZMod q` (no ring `R_q`), as in
`CertTowers.Custody`; the range test opens `b_key` itself (its six-combination form and
`ε_check` are not modelled). -/
theorem keycheck_msis (η : ℤ) (hq : 2 * η < q) (s₁ Δ₁ : Fin n → ℤ) (s₂ Δ₂ : Fin m → ℤ)
    (h₁ : short η s₁) (h₂ : short η s₂) (h₁' : short η (s₁ + Δ₁)) (h₂' : short η (s₂ + Δ₂))
    (hr : A (cv Δ₁) + cv Δ₂ = 0) (hΔ : (Δ₁, Δ₂) ≠ 0) :
    short (2 * η) Δ₂ ∧ short (2 * η) Δ₁ ∧ cv Δ₂ + A (cv Δ₁) = 0 ∧
      ((cv Δ₂ : Fin m → ZMod q), (cv Δ₁ : Fin n → ZMod q)) ≠ 0 := by
  have hy₂ : short (2 * η) Δ₂ := by simpa using short_sub h₂' h₂
  have hy₁ : short (2 * η) Δ₁ := by simpa using short_sub h₁' h₁
  refine ⟨hy₂, hy₁, by rw [add_comm]; exact hr, ?_⟩
  intro h
  rw [Prod.mk_eq_zero, cv_eq_zero_iff hq hy₂, cv_eq_zero_iff hq hy₁] at h
  exact hΔ (Prod.ext h.2 h.1)

/-- The secrets and deviations: `(s₁, s₂)`. -/
abbrev Sec (n m : ℕ) := (Fin n → ℤ) × (Fin m → ℤ)

/-- The lattice check's bit: `r = 0` and the dealt key short. -/
def kcheck (η : ℤ) (A : (Fin n → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q)) (s Δ : Sec n m) : Bool :=
  decide (A (cv Δ.1) + cv Δ.2 = 0) && decide (short η (s.1 + Δ.1) ∧ short η (s.2 + Δ.2))

/-- An MSIS solution of `[I | A]` at `ℓ_∞` bound `2η`, nonzero mod `q`. -/
def isSol (η : ℤ) (A : (Fin n → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q))
    (y : (Fin m → ℤ) × (Fin n → ℤ)) : Bool :=
  decide (short (2 * η) y.1 ∧ short (2 * η) y.2 ∧ cv y.1 + A (cv y.2) = 0 ∧
    ((cv y.1 : Fin m → ZMod q), (cv y.2 : Fin n → ZMod q)) ≠ 0)

/-- The solution built from a deviation. -/
def sol (Δ : Sec n m) : (Fin m → ℤ) × (Fin n → ℤ) := (Δ.2, Δ.1)

/-- `hhon` of `hop_H4` (`prop:keycheck`, `keycheck_honest`): the true (short) key passes.
Differences from the paper: as `keycheck_msis`. -/
theorem kcheck_honest (η : ℤ) (s : Sec n m) (h₁ : short η s.1) (h₂ : short η s.2) :
    kcheck η A s 0 = true := by
  have h0 : (cv (0 : Fin n → ℤ) : Fin n → ZMod q) = 0 := by ext i; simp [cv]
  have h0' : (cv (0 : Fin m → ℤ) : Fin m → ZMod q) = 0 := by ext i; simp [cv]
  simp [kcheck, h0, h0', h₁, h₂]

/-- `hsound` of `hop_H4` (`prop:keycheck`): a passing nonzero deviation for a short key solves
MSIS. Differences from the paper: as `keycheck_msis`. -/
theorem kcheck_sound (η : ℤ) (hq : 2 * η < q) (s Δ : Sec n m) (h₁ : short η s.1)
    (h₂ : short η s.2) (hc : kcheck η A s Δ = true) (hΔ : Δ ≠ 0) :
    isSol η A (sol Δ) = true := by
  simp only [kcheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hr, h₁', h₂'⟩ := hc
  have := keycheck_msis A η hq s.1 Δ.1 s.2 Δ.2 h₁ h₂ h₁' h₂' hr hΔ
  simp only [isSol, sol]
  exact decide_eq_true this

/-- **The lattice check meets `hop_H4`'s hypotheses.** For a secret law `SD` supported on short
keys and `2η < q`, `hhon` and `hsound` of `hop_H4` hold for `kcheck η`, `isSol η` and `sol`
(`prop:keycheck`). Differences from the paper: as `keycheck_msis`. -/
theorem lattice_hyps (η : ℤ) (hq : 2 * η < q) (SD : ProbComp (Sec n m))
    (hSD : ∀ s ∈ support SD, short η s.1 ∧ short η s.2) :
    (∀ (A : (Fin n → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q)) s, s ∈ support SD →
        kcheck η A s 0 = true) ∧
      (∀ (A : (Fin n → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q)) s Δ, s ∈ support SD →
        kcheck η A s Δ = true → Δ ≠ 0 → isSol η A (sol Δ) = true) :=
  ⟨fun A s hs => kcheck_honest A η s (hSD s hs).1 (hSD s hs).2,
    fun A s Δ hs hc hΔ => kcheck_sound A η hq s Δ (hSD s hs).1 (hSD s hs).2 hc hΔ⟩

end LeanGames.Comp.KeyCheck
