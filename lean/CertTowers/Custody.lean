import Mathlib
import CertTowers.Shamir

/-!
# Custody: key check, leaf replacement, gadget leakage, minority shares

* `prop:keycheck`: `r = AΔ₁ + Δ₂` (`keycheck_r`); the honest handover passes (`keycheck_honest`);
  a deviation that passes yields a nonzero short solution of `[I | A] y = 0` (`keycheck_msis`);
  without such a solution, once `r = 0`, `b_key = 1[Δ = 0]` (`keycheck_iff`).
* `prop:churn` (algebraic steps): the refresh keeps the secret and the degree (`refresh_secret`,
  `refresh_degree`); `θ` masked Lagrange contributions sum to the new share (`churn_interpolate`);
  the refresh map `u ↦ (g(x_e))_{e ∈ E}` on `θ − 1` distinct nonzero points is a bijection
  (`refresh_bijective`).
* `prop:leak` (counting): compromise is monotone and each extra corruption completes at most one
  bottom gadget (`compromised_mono`, `compromised_union_card`).
* `thm:minority`(a) for `s` seats out of `t + 1` needed (`shamir_privacy_minority`): every share
  vector at `s` distinct nonzero points arises from exactly `|F|^{t−s}` coefficient vectors,
  whatever the secret.
-/

open Finset Polynomial

namespace CertTowers.Custody

/-! ## `prop:keycheck` -/

section KeyCheck

variable {q n m : ℕ}

/-- Coefficient-wise reduction mod `q`. -/
def cv {k : ℕ} (v : Fin k → ℤ) : Fin k → ZMod q := fun i => (v i : ZMod q)

/-- `‖v‖_∞ ≤ η`. -/
def short {k : ℕ} (η : ℤ) (v : Fin k → ℤ) : Prop := ∀ i, |v i| ≤ η

theorem cv_sub {k : ℕ} (a b : Fin k → ℤ) : (cv (a - b) : Fin k → ZMod q) = cv a - cv b := by
  ext i; simp [cv]

variable (A : (Fin n → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q))

/-- The opened value `r = A s₁' + s₂' − t` with `t = A s₁ + s₂`. -/
def rval (s₁ s₁' : Fin n → ℤ) (s₂ s₂' : Fin m → ℤ) : Fin m → ZMod q :=
  A (cv s₁') + cv s₂' - (A (cv s₁) + cv s₂)

/-- **`prop:keycheck`: `r = AΔ₁ + Δ₂`**, a function of `Δ` alone. -/
theorem keycheck_r (s₁ s₁' : Fin n → ℤ) (s₂ s₂' : Fin m → ℤ) :
    rval A s₁ s₁' s₂ s₂' = A (cv (s₁' - s₁)) + cv (s₂' - s₂) := by
  simp only [rval, cv_sub, map_sub]; abel

/-- **`prop:keycheck`: if `Δ = 0`, then `r = 0` and `b_key = 1`** (the true key is short). -/
theorem keycheck_honest (η : ℤ) (s₁ : Fin n → ℤ) (s₂ : Fin m → ℤ) (h₁ : short η s₁)
    (h₂ : short η s₂) : rval A s₁ s₁ s₂ s₂ = 0 ∧ (short η s₁ ∧ short η s₂) := by
  exact ⟨by simp [rval], h₁, h₂⟩

theorem short_sub {k : ℕ} {η : ℤ} {a b : Fin k → ℤ} (ha : short η a) (hb : short η b) :
    short (2 * η) (a - b) := fun i => by
  have := ha i; have := hb i
  simp only [Pi.sub_apply]
  rw [abs_le] at *; constructor <;> linarith

/-- An integer vector with `‖y‖_∞ ≤ 2η < q` is zero mod `q` only if it is zero. -/
theorem cv_eq_zero_iff {k : ℕ} {η : ℤ} (hq : 2 * η < q) {y : Fin k → ℤ} (hy : short (2 * η) y) :
    (cv y : Fin k → ZMod q) = 0 ↔ y = 0 := by
  constructor
  · intro h; ext i
    have h1 : ((y i : ℤ) : ZMod q) = 0 := congrFun h i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact Int.eq_zero_of_abs_lt_dvd h1 (lt_of_le_of_lt (hy i) hq)
  · rintro rfl; ext i; simp [cv]

/-- **`prop:keycheck`: a deviation that passes solves MSIS.** If the true and dealt keys are short
(`η`), `r = 0`, `Δ ≠ 0` and `2η < q`, then `y = (Δ₂, Δ₁)` is a solution of `[I | A] y = 0` mod `q`
with `‖y‖_∞ ≤ 2η` that is nonzero mod `q`. -/
theorem keycheck_msis (η : ℤ) (hq : 2 * η < q) (s₁ s₁' : Fin n → ℤ) (s₂ s₂' : Fin m → ℤ)
    (h₁ : short η s₁) (h₂ : short η s₂) (h₁' : short η s₁') (h₂' : short η s₂')
    (hr : rval A s₁ s₁' s₂ s₂' = 0) (hΔ : (s₁' - s₁, s₂' - s₂) ≠ 0) :
    short (2 * η) (s₂' - s₂) ∧ short (2 * η) (s₁' - s₁) ∧
      cv (s₂' - s₂) + A (cv (s₁' - s₁)) = 0 ∧
      ((cv (s₂' - s₂) : Fin m → ZMod q), (cv (s₁' - s₁) : Fin n → ZMod q)) ≠ 0 := by
  have hy₂ := short_sub h₂' h₂
  have hy₁ := short_sub h₁' h₁
  refine ⟨hy₂, hy₁, by rw [keycheck_r] at hr; rw [add_comm]; exact hr, ?_⟩
  intro h
  rw [Prod.mk_eq_zero, cv_eq_zero_iff hq hy₂, cv_eq_zero_iff hq hy₁] at h
  exact hΔ (Prod.ext h.2 h.1)

/-- **`prop:keycheck`: unless the dealers solve MSIS, `b_key = 1[Δ = 0]` once `r = 0`.** If
`[I | A] y = 0` has no short solution that is nonzero mod `q`, a dealt key with `r = 0` is short
exactly when it is the true key. -/
theorem keycheck_iff (η : ℤ) (hq : 2 * η < q) (s₁ s₁' : Fin n → ℤ) (s₂ s₂' : Fin m → ℤ)
    (h₁ : short η s₁) (h₂ : short η s₂)
    (hMSIS : ∀ (y₂ : Fin m → ℤ) (y₁ : Fin n → ℤ), short (2 * η) y₂ → short (2 * η) y₁ →
      cv y₂ + A (cv y₁) = 0 → ((cv y₂ : Fin m → ZMod q), (cv y₁ : Fin n → ZMod q)) = 0)
    (hr : rval A s₁ s₁' s₂ s₂' = 0) :
    (short η s₁' ∧ short η s₂') ↔ (s₁' - s₁, s₂' - s₂) = 0 := by
  constructor
  · rintro ⟨h₁', h₂'⟩
    by_contra hΔ
    obtain ⟨a, b, c, d⟩ := keycheck_msis A η hq s₁ s₁' s₂ s₂' h₁ h₂ h₁' h₂' hr hΔ
    exact d (hMSIS _ _ a b c)
  · intro h
    rw [Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero] at h
    rw [h.1, h.2]; exact ⟨h₁, h₂⟩

end KeyCheck

/-! ## `prop:churn` -/

section Churn

variable {F : Type*} [Field F]

/-- **`prop:churn`: the refresh keeps the secret.** If `g` has no constant term, `f' = f + g` has
`f'(0) = f(0)`, so every ancestor's value is unchanged. -/
theorem refresh_secret (f g : F[X]) (hg : g.coeff 0 = 0) : (f + g).eval 0 = f.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_add, hg, add_zero]

/-- **`prop:churn`: the refresh keeps the degree** below `θ`. -/
theorem refresh_degree {θ : ℕ} (f g : F[X]) (hf : f.degree < θ) (hg : g.degree < θ) :
    (f + g).degree < θ :=
  lt_of_le_of_lt (degree_add_le f g) (max_lt hf hg)

/-- **`prop:churn`: the new holder's share.** If `f'` has degree below `|D|`, the points `x_b`
(`b ∈ D`) are distinct, `λ_b` are the Lagrange coefficients evaluating at `x_a`, and the masks sum
to `0`, then the masked contributions `λ_b f'(x_b) + m_b` sum to `f'(x_a)`. -/
theorem churn_interpolate {ι : Type*} [DecidableEq ι] (D : Finset ι) (x : ι → F)
    (hx : Set.InjOn x D) (f' : F[X]) (hdeg : f'.degree < D.card) (xa : F) (m : ι → F)
    (hm : ∑ b ∈ D, m b = 0) :
    ∑ b ∈ D, ((Lagrange.basis D x b).eval xa * f'.eval (x b) + m b) = f'.eval xa := by
  rw [sum_add_distrib, hm, add_zero]
  conv_rhs => rw [Lagrange.eq_interpolate hx hdeg]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun b _ => ?_
  rw [eval_mul, eval_C, mul_comm]

/-- **`prop:churn`: the refresh is uniform on `θ − 1` other shares.** With `g(x) = Σ_{i=1}^{θ−1} u_i x^i`
and `θ − 1` distinct nonzero points `x_e`, the map `u ↦ (g(x_e))_e` is a bijection (the scaled
Vandermonde step). This is `shamir_bijective` with secret `0`. -/
theorem refresh_bijective [Finite F] {t : ℕ} {x : Fin t → F} (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) : Function.Bijective (CertTowers.Shamir.shares x 0) :=
  CertTowers.Shamir.shamir_bijective hx h0 0

end Churn

/-! ## `prop:leak` -/

section Leak

variable {V G : Type*} [DecidableEq V] [DecidableEq G] (g : V → G) (θ : ℕ)

/-- The bottom gadgets compromised by `S`: those with at least `θ` members in `S`. -/
def compromised (S : Finset V) : Finset G :=
  (S.image g).filter fun G₀ => θ ≤ (S.filter fun v => g v = G₀).card

theorem compromised_mono {S S' : Finset V} (h : S ⊆ S') : compromised g θ S ⊆ compromised g θ S' := by
  intro G₀ hG
  simp only [compromised, mem_filter, mem_image] at hG ⊢
  obtain ⟨⟨v, hv, hvg⟩, hc⟩ := hG
  exact ⟨⟨v, h hv, hvg⟩, hc.trans (card_le_card (filter_subset_filter _ h))⟩

/-- **`prop:leak`: each corruption completes at most one gadget.** For `θ ≥ 1`, the gadgets that
`S ∪ T` compromises are those `S` compromises plus at most `|T|` more; with `|T| = m` adaptive
corruptions, at most `X₁ + m` gadgets end up compromised. -/
theorem compromised_union_card (hθ : 1 ≤ θ) (S T : Finset V) :
    (compromised g θ (S ∪ T)).card ≤ (compromised g θ S).card + T.card := by
  have hsub : compromised g θ (S ∪ T) ⊆ compromised g θ S ∪ T.image g := by
    intro G₀ hG
    by_cases hT : G₀ ∈ T.image g
    · exact mem_union_right _ hT
    · apply mem_union_left
      simp only [compromised, mem_filter] at hG ⊢
      have heq : ((S ∪ T).filter fun v => g v = G₀) = S.filter fun v => g v = G₀ := by
        ext v
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hv | hv, hg⟩
          · exact ⟨hv, hg⟩
          · exact absurd (mem_image.2 ⟨v, hv, hg⟩) hT
        · rintro ⟨hv, hg⟩; exact ⟨Or.inl hv, hg⟩
      rw [heq] at hG
      refine ⟨?_, hG.2⟩
      obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le hθ hG.2)
      simp only [mem_filter] at hv
      exact mem_image.2 ⟨v, hv.1, hv.2⟩
  calc _ ≤ (compromised g θ S ∪ T.image g).card := card_le_card hsub
    _ ≤ _ := (card_union_le _ _).trans (by gcongr; exact card_image_le)

end Leak

/-! ## `thm:minority`(a) for fewer than `t` seats -/

section Minority

variable {F : Type*} [Field F]

open CertTowers.Shamir

theorem share_append {s r : ℕ} (sec : F) (lo : Fin s → F) (hi : Fin r → F) (y : F) :
    share (Fin.cons sec (Fin.append lo hi) : Fin (s + r + 1) → F) y =
      share (Fin.cons sec lo : Fin (s + 1) → F) y + ∑ j : Fin r, hi j * y ^ (s + 1 + (j : ℕ)) := by
  simp only [share, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Fin.val_succ, Fin.coe_castAdd, Fin.coe_natAdd]
  have h : ∀ j : Fin r, s + (j : ℕ) + 1 = s + 1 + j := fun j => by omega
  simp only [h, Fin.val_zero, pow_zero]; ring

/-- **`thm:minority`(a), any coalition below the threshold.** For a degree-`(s + r)` sharing
(`s + r` uniform coefficients), every secret and every share vector at `s` distinct nonzero
points, exactly `|F|^r` coefficient vectors produce it: the coalition's shares are uniform and
independent of the secret. `r = 0` is `shamir_privacy`. -/
theorem shamir_privacy_minority [Fintype F] [DecidableEq F] {s r : ℕ} {x : Fin s → F}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (sec : F) (z : Fin s → F) :
    (univ.filter fun a : Fin (s + r) → F =>
        (fun i => share (Fin.cons sec a : Fin (s + r + 1) → F) (x i)) = z).card =
      Fintype.card F ^ r := by
  classical
  let w : (Fin r → F) → Fin s → F := fun hi i => ∑ j : Fin r, hi j * x i ^ (s + 1 + (j : ℕ))
  have hbij := shamir_bijective hx h0 sec
  let lo : (Fin r → F) → Fin s → F := fun hi => (hbij.2 (z - w hi)).choose
  have hlo : ∀ hi, shares x sec (lo hi) = z - w hi := fun hi => (hbij.2 (z - w hi)).choose_spec
  let Φ : (Fin r → F) → Fin (s + r) → F := fun hi => Fin.append (lo hi) hi
  have hΦ : Function.Injective Φ := by
    intro a b h
    funext j
    have := congrFun h (Fin.natAdd s j)
    simpa [Φ, Fin.append_right] using this
  have heq : (univ.filter fun a : Fin (s + r) → F =>
      (fun i => share (Fin.cons sec a : Fin (s + r + 1) → F) (x i)) = z) = univ.image Φ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro ha
      refine ⟨fun j => a (Fin.natAdd s j), ?_⟩
      set hi := fun j => a (Fin.natAdd s j)
      set l := fun i => a (Fin.castAdd r i)
      have hal : a = Fin.append l hi := (Fin.append_castAdd_natAdd).symm
      have hl : shares x sec l = z - w hi := by
        funext i
        have := congrFun ha i
        rw [hal, share_append] at this
        simp only [shares, Pi.sub_apply, w]
        rw [← this]; ring
      have : l = lo hi := hbij.1 (hl.trans (hlo hi).symm)
      simp only [Φ]; rw [← this, hal]
    · rintro ⟨hi, rfl⟩
      funext i
      simp only [Φ]
      rw [share_append]
      have := congrFun (hlo hi) i
      simp only [shares, Pi.sub_apply] at this
      rw [this]; simp only [w]; ring
  rw [heq, card_image_of_injective _ hΦ, card_univ, Fintype.card_fun, Fintype.card_fin]

/-- **`thm:minority`(a): independence of the secret** for any `s` of the `s + r` seats needed
minus one. -/
theorem shamir_secret_independent_minority [Fintype F] [DecidableEq F] {s r : ℕ} {x : Fin s → F}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (sec sec' : F) (z : Fin s → F) :
    (univ.filter fun a : Fin (s + r) → F =>
        (fun i => share (Fin.cons sec a : Fin (s + r + 1) → F) (x i)) = z).card =
      (univ.filter fun a : Fin (s + r) → F =>
        (fun i => share (Fin.cons sec' a : Fin (s + r + 1) → F) (x i)) = z).card := by
  rw [shamir_privacy_minority hx h0, shamir_privacy_minority hx h0]

end Minority

end CertTowers.Custody
