import LeanGames.H6Alg

/-!
# `thm:comp`, `H₆`: the ML-DSA verification point and the textbook SelfTargetMSIS point

The algebra of the link from SelfTargetMSIS in verification form to the textbook form on
`[A | t₁·2^d | I]` ([KLS18]; Dilithium's reduction), with FIPS 204's `d` general (`t₀` dropped,
hints used). No games here; the link itself is `Comp.stmsis_link_ml` (`H6Link`).

* `MLPar`: `R_q` any commutative ring with a coefficient equivalence `R_q ≃+ (ZMod q)^n`,
  `q = 2γ₂ m + 1`; `SampleInBall`, `t ↦ t₁` (`Power2Round`) abstract public maps; `d`.
* `aztML`: `Az − c·t₁·2^d`; `wfML`: `w₁ = UseHint(h, Az − c·t₁·2^d)` coefficient-wise.
* `eML`: `w₁ ↦ 2γ₂·w₁ ∈ R_q^k`; `eML_injective` (`2γ₂ m < q`).
* `ptTB`: `[A | t₁·2^d | I]·(z, −c, u) = Az − c·t₁·2^d + u`; `okTB`: `z` short (`shortTB`) and
  `‖u‖∞ ≤ ζ`; `clTB`: `c̃`.
* `encML`: `(c̃, z, h) ↦ (c̃, z, u)`, `u = (2γ₂ w₁ − r) mod± q`.
* `ptTB_encML`: `[A | t₁·2^d | I]·(z, −c, u) = 2γ₂ w₁`; `okTB_encML`: `‖u‖∞ ≤ 2γ₂ + 1 ≤ ζ`
  (`Alg.useHint_close`).
-/

namespace LeanGames.Comp

open LeanGames.Alg

/-- **ML-DSA's public algebra.** `R_q` with coefficients in `ZMod q`, `q = 2γ₂ m + 1` (`γ₂ = g`);
`SampleInBall` (`sib`), `t ↦ t₁` (`t1Of`, `Power2Round`'s high part) and `d`. -/
structure MLPar (Rq C : Type) [CommRing Rq] (n g m : ℕ) where
  coef : Rq ≃+ (Fin n → ZMod (2 * g * m + 1))
  sib : C → Rq
  t1Of : Rq → Rq
  d : ℕ

variable {Rq C : Type} [CommRing Rq] {n k l g m : ℕ} (X : MLPar Rq C n g m)

/-- `Az − c·t₁·2^d`, `c = SampleInBall(c̃)`. -/
def aztML (pk : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq)) (c : C) (z : Fin l → Rq) :
    Fin k → Rq :=
  Matrix.mulVec pk.1 z - (X.sib c * 2 ^ X.d) • (fun i => X.t1Of (pk.2 i))

/-- **ML-DSA's verification point** `w₁ = UseHint(h, Az − c·t₁·2^d)`, coefficient-wise, the
coefficients read as integers in `[0, q)`. -/
def wfML (pk : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq)) (c : C) (z : Fin l → Rq)
    (h : Fin k → Fin n → Bool) : Fin k → Fin n → ZMod m :=
  fun i j => ((useHint (2 * (g : ℤ) * m + 1) g (h i j)
    ((X.coef (aztML X pk c z i) j).val : ℤ) : ℤ) : ZMod m)

/-- **The oracle correspondence** `w₁ ↦ 2γ₂·w₁ ∈ R_q^k`. -/
def eML (w : Fin k → Fin n → ZMod m) : Fin k → Rq :=
  fun i => X.coef.symm fun j => ((2 * g * (w i j).val : ℕ) : ZMod (2 * g * m + 1))

/-- **The textbook point** `[A | t₁·2^d | I]·(z, −c, u) = Az − c·t₁·2^d + u` for
`y = (c̃, z, u)`, `u` an integer vector. -/
def ptTB (pk : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq))
    (y : C × (Fin l → Rq) × (Fin k → Fin n → ℤ)) : Fin k → Rq :=
  aztML X pk y.1 y.2.1 + fun i => X.coef.symm fun j => ((y.2.2 i j : ℤ) : ZMod (2 * g * m + 1))

/-- **The textbook shortness test**: `z` short (`shortTB`) and `‖u‖∞ ≤ ζ`. -/
def okTB (shortTB : (Fin l → Rq) → Bool) (ζ : ℤ) (y : C × (Fin l → Rq) × (Fin k → Fin n → ℤ)) :
    Bool :=
  shortTB y.2.1 && decide (∀ i j, |y.2.2 i j| ≤ ζ)

/-- The textbook claimed hash value: `c̃`. -/
def clTB (y : C × (Fin l → Rq) × (Fin k → Fin n → ℤ)) : C := y.1

/-- **The output map** `(c̃, z, h) ↦ (c̃, z, u)`, `u = (2γ₂ w₁ − r) mod± q` coefficient-wise
(`r = Az − c·t₁·2^d`, `w₁ = UseHint(h, r)`). -/
def encML (pk : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq))
    (σ : C × (Fin l → Rq) × (Fin k → Fin n → Bool)) : C × (Fin l → Rq) × (Fin k → Fin n → ℤ) :=
  (σ.1, σ.2.1, fun i j =>
    (((2 * g * (wfML X pk σ.1 σ.2.1 σ.2.2 i j).val : ℕ) : ZMod (2 * g * m + 1)) -
      X.coef (aztML X pk σ.1 σ.2.1 i) j).valMinAbs)

/-- **`e` is injective**: `2γ₂ w₁ < 2γ₂ m < q`. -/
theorem eML_injective (hg : 0 < g) [NeZero m] : Function.Injective (eML (k := k) X) := by
  intro a b hab
  funext i j
  have h1 := congrArg (fun v => X.coef (v i) j) hab
  simp only [eML, AddEquiv.apply_symm_apply] at h1
  have ha := ZMod.val_lt (a i j)
  have hb := ZMod.val_lt (b i j)
  have hq : ∀ x : ZMod m, 2 * g * x.val < 2 * g * m + 1 := fun x => by
    have := ZMod.val_lt x
    have : 2 * g * x.val < 2 * g * m := Nat.mul_lt_mul_of_pos_left this (by omega)
    omega
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (hq _), ZMod.val_natCast_of_lt (hq _)] at h2
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left (by omega) h2)

/-- **The point identity**: `[A | t₁·2^d | I]·(z, −c, u) = 2γ₂ w₁`, for every `(c̃, z, h)`. -/
theorem ptTB_encML (pk : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq))
    (σ : C × (Fin l → Rq) × (Fin k → Fin n → Bool)) :
    ptTB X pk (encML X pk σ) = eML X (wfML X pk σ.1 σ.2.1 σ.2.2) := by
  funext i
  apply X.coef.injective
  funext j
  simp only [ptTB, encML, eML, Pi.add_apply, map_add, AddEquiv.apply_symm_apply,
    ZMod.coe_valMinAbs]
  abel

/-- **The hint lemma, coefficient-wise**: `|(2γ₂·UseHint(b, r) − r) mod± q| ≤ 2γ₂ + 1` for
`r ∈ [0, q)` (`m ≥ 3`, so that `2(2γ₂ + 1) ≤ q`). -/
theorem uML_le (hg : 0 < g) (hm : 3 ≤ m) (b : Bool) (x : ZMod (2 * g * m + 1)) :
    |((((2 * g * (((useHint (2 * (g : ℤ) * m + 1) g b (x.val : ℤ) : ℤ) : ZMod m)).val : ℕ) :
      ZMod (2 * g * m + 1)) - x).valMinAbs)| ≤ 2 * (g : ℤ) + 1 := by
  have : NeZero m := ⟨by omega⟩
  set r : ℤ := (x.val : ℤ) with hr_def
  set w1 := useHint (2 * (g : ℤ) * m + 1) g b r with hw1_def
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hr : 0 ≤ r ∧ r < 2 * (g : ℤ) * m + 1 := by
    refine ⟨by positivity, ?_⟩
    have := ZMod.val_lt x
    rw [hr_def]; exact_mod_cast this
  obtain ⟨hw0, hw1⟩ := useHint_range hg' hm' b r hr
  obtain ⟨u, jj, hu, he⟩ := useHint_close hg' hm' b r hr
  rw [← hw1_def] at hw0 hw1 he
  have hval : ((((w1 : ℤ) : ZMod m)).val : ℤ) = w1 := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hw0 hw1]
  have hx : (((2 * g * (((w1 : ℤ) : ZMod m)).val : ℕ) : ZMod (2 * g * m + 1)) - x) =
      ((u : ℤ) : ZMod (2 * g * m + 1)) := by
    have hq0 : ((2 * (g : ℤ) * m + 1 : ℤ) : ZMod (2 * g * m + 1)) = 0 := by
      have := ZMod.natCast_self (2 * g * m + 1)
      push_cast at this ⊢; exact this
    have hxr : x = ((r : ℤ) : ZMod (2 * g * m + 1)) := by
      rw [hr_def, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hc : ((2 * g * (((w1 : ℤ) : ZMod m)).val : ℕ) : ZMod (2 * g * m + 1)) =
        ((2 * (g : ℤ) * w1 : ℤ) : ZMod (2 * g * m + 1)) := by
      have h' : (2 * (g : ℤ) * w1) = ((2 * g * (((w1 : ℤ) : ZMod m)).val : ℕ) : ℤ) := by
        push_cast; rw [hval]
      rw [h', Int.cast_natCast]
    have he' := congrArg (fun z : ℤ => (z : ZMod (2 * g * m + 1))) he
    simp only [Int.cast_add, Int.cast_mul, hq0, zero_mul, add_zero] at he'
    rw [hc, hxr]
    push_cast at he' ⊢
    rw [← he']; ring
  rw [hx]
  have hspec : (((u : ℤ) : ZMod (2 * g * m + 1))).valMinAbs = u := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_⟩
    rw [abs_le] at hu
    have h3 : (3 : ℤ) ≤ m := by exact_mod_cast hm
    have hgm : 3 * (g : ℤ) ≤ g * m := by nlinarith
    constructor <;> push_cast <;> nlinarith
  rw [hspec]; exact hu

/-- **Shortness**: if `z` is short then `encML` passes the textbook test, `‖u‖∞ ≤ 2γ₂ + 1 ≤ ζ`. -/
theorem okTB_encML (hg : 0 < g) (hm : 3 ≤ m) {short shortTB : (Fin l → Rq) → Bool}
    (hsh : ∀ z, short z = true → shortTB z = true) (ζ : ℤ) (hζ : 2 * (g : ℤ) + 1 ≤ ζ)
    (pk : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq))
    (σ : C × (Fin l → Rq) × (Fin k → Fin n → Bool)) (hs : short σ.2.1 = true) :
    okTB shortTB ζ (encML X pk σ) = true := by
  simp only [okTB, encML, Bool.and_eq_true]
  exact ⟨hsh _ hs, decide_eq_true fun i j => (uML_le hg hm _ _).trans hζ⟩

end LeanGames.Comp
