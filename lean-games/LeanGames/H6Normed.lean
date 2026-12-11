import LeanGames.H6Link

/-!
# `thm:comp`, `H₆`: the norm-tested textbook SelfTargetMSIS and FIPS 204's `Power2Round`

Answers two gaps of `stmsis_link_ml` (`H6Link`):

* **`‖c‖∞` is tested.** `okTBn` is `okTB` plus the test that `c = SampleInBall(c̃)` lies in `B_τ`
  (`ballOK`: every coefficient in `{−1, 0, 1}` as `|· mod± q| ≤ 1`, Hamming weight `τ`). Under the
  hypothesis that every value of the sampler is in `B_τ` (`hsib`, FIPS 204's SampleInBall), the
  norm-tested and untested predicates are equal (`okTBn_eq`), so the games coincide
  (`stGame_okTBn_eq`), and `stmsis_link_ml_normed` holds with no loss.
* **`t₁ = Power2Round(t).1`.** `p2rLow`, `p2rHigh` are FIPS 204's `Power2Round` (Alg. 35) on the
  integer representative `r⁺ = r mod q ∈ [0, q)`: `r₀ = r⁺ mod± 2^d`, `r₁ = (r⁺ − r₀)/2^d`;
  `p2r_decomp` (`r = r₁·2^d + r₀`), `p2r_low_bound` (`−2^d < 2r₀ ≤ 2^d`), `p2r_low_bound_fips`
  (`−2^{d−1} < r₀ ≤ 2^{d−1}`, `1 ≤ d`). `p2rT1`, `p2rT0` lift it coefficient-wise to `R_q`,
  `p2r_rq` (`t = t₁·2^d + t₀`). `MLPar.fips` sets `t1Of := p2rT1 coef d` with the same `d`;
  `ptTB_fips` unfolds the textbook point to `Az − c·t₁·2^d + u` on `[A | t₁·2^d | I]`, and
  `stmsis_link_ml_fips` is `stmsis_link_ml_normed` for that instance.

Remaining abstractions: `SampleInBall` (only its range `B_τ` is used, as `hsib`), `w1Encode`, and
`R_q`'s multiplication (any `CommRing` with coefficients in `ZMod q`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

/-! ## `B_τ` and the norm-tested textbook predicate -/

section Ball

variable {Rq : Type} [CommRing Rq] {n q : ℕ}

/-- **`c ∈ B_τ`**: every coefficient `c_j` has `|c_j mod± q| ≤ 1` (`‖c‖∞ ≤ 1`) and exactly `τ`
coefficients are nonzero (FIPS 204's SampleInBall range). -/
def ballOK (coef : Rq ≃+ (Fin n → ZMod q)) (τ : ℕ) (c : Rq) : Bool :=
  decide (∀ j, |(coef c j).valMinAbs| ≤ 1) &&
    decide ((Finset.univ.filter fun j => coef c j ≠ 0).card = τ)

end Ball

variable {Rq C : Type} [CommRing Rq] {n k l g m : ℕ}

/-- **The norm-tested textbook shortness test**: `okTB` (`z` short, `‖u‖∞ ≤ ζ`) and
`c = SampleInBall(c̃) ∈ B_τ` (`‖c‖∞ ≤ 1`, weight `τ`), i.e. KLS18's `‖(z, c, u)‖∞ ≤ ζ` with the
challenge component tested. -/
def okTBn (X : MLPar Rq C n g m) (τ : ℕ) (shortTB : (Fin l → Rq) → Bool) (ζ : ℤ)
    (y : C × (Fin l → Rq) × (Fin k → Fin n → ℤ)) : Bool :=
  okTB shortTB ζ y && ballOK X.coef τ (X.sib (clTB y))

/-- If every sampler value is in `B_τ`, the norm test is vacuous: `okTBn = okTB`. -/
theorem okTBn_eq (X : MLPar Rq C n g m) (τ : ℕ) (hsib : ∀ c, ballOK X.coef τ (X.sib c) = true)
    (shortTB : (Fin l → Rq) → Bool) (ζ : ℤ) :
    okTBn (k := k) X τ shortTB ζ = okTB shortTB ζ := by
  funext y
  simp [okTBn, hsib]

section ML

variable {Msg : Type} [DecidableEq Msg] [DecidableEq Rq] [SampleableType C] [DecidableEq C]
  (X : MLPar Rq C n g m)

/-- **The norm-tested and untested textbook games coincide** when `SampleInBall`'s range is in
`B_τ`, for every adversary. -/
theorem stGame_okTBn_eq (τ : ℕ) (hsib : ∀ c, ballOK X.coef τ (X.sib c) = true)
    (AD₀ : ProbComp (Matrix (Fin k) (Fin l) Rq)) (TU : ProbComp (Fin k → Rq))
    (shortTB : (Fin l → Rq) → Bool) (ζ : ℤ)
    (B' : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
      OracleComp (hspec Msg (Fin k → Rq) C) (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → ℤ)))) :
    Pr{let b ← stGame AD₀ TU (okTBn X τ shortTB ζ) (ptTB X) clTB B'}[b = true] =
      Pr{let b ← stGame AD₀ TU (okTB shortTB ζ) (ptTB X) clTB B'}[b = true] := by
  rw [okTBn_eq X τ hsib]

/-- **`stmsis_link_ml` against the norm-tested textbook game.** If every value of `SampleInBall`
is in `B_τ` (`hsib`), then `Pr[stVf B] ≤ Pr[norm-tested textbook (linkRed eML encML B)]`, no loss.
Hypotheses: those of `stmsis_link_ml` and `hsib`. -/
theorem stmsis_link_ml_normed (hg : 0 < g) (hm : 3 ≤ m) (τ : ℕ)
    (hsib : ∀ c, ballOK X.coef τ (X.sib c) = true)
    (AD₀ : ProbComp (Matrix (Fin k) (Fin l) Rq)) (TU : ProbComp (Fin k → Rq))
    {short shortTB : (Fin l → Rq) → Bool} (hsh : ∀ z, short z = true → shortTB z = true)
    (ζ : ℤ) (hζ : 2 * (g : ℤ) + 1 ≤ ζ)
    (B : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
      OracleComp (hspec Msg (Fin k → Fin n → ZMod m) C)
        (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → Bool)))) :
    Pr{let b ← stVf AD₀ TU short (wfML X) B}[b = true] ≤
      Pr{let b ← (stGame AD₀ TU (okTBn X τ shortTB ζ) (ptTB X) clTB
        (linkRed (eML X) (encML X) B))}[b = true] := by
  rw [stGame_okTBn_eq X τ hsib]
  exact stmsis_link_ml X hg hm AD₀ TU hsh ζ hζ B

/-- **`Adv_STMSIS` in verification form from the norm-tested textbook advantage.** -/
theorem stVf_le_textbook_normed (hg : 0 < g) (hm : 3 ≤ m) (τ : ℕ)
    (hsib : ∀ c, ballOK X.coef τ (X.sib c) = true)
    (AD₀ : ProbComp (Matrix (Fin k) (Fin l) Rq)) (TU : ProbComp (Fin k → Rq))
    {short shortTB : (Fin l → Rq) → Bool} (hsh : ∀ z, short z = true → shortTB z = true)
    (ζ : ℤ) (hζ : 2 * (g : ℤ) + 1 ≤ ζ) (AdvSTMSIS : ℝ≥0∞)
    (hTB : ∀ B' : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
        OracleComp (hspec Msg (Fin k → Rq) C) (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → ℤ))),
      Pr{let b ← stGame AD₀ TU (okTBn X τ shortTB ζ) (ptTB X) clTB B'}[b = true] ≤ AdvSTMSIS)
    (B : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
      OracleComp (hspec Msg (Fin k → Fin n → ZMod m) C)
        (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → Bool)))) :
    Pr{let b ← stVf AD₀ TU short (wfML X) B}[b = true] ≤ AdvSTMSIS :=
  (stmsis_link_ml_normed X hg hm τ hsib AD₀ TU hsh ζ hζ B).trans (hTB _)

end ML

/-! ## FIPS 204's `Power2Round` -/

/-- `r₀ = r mod± 2^d ∈ (−2^{d−1}, 2^{d−1}]` (FIPS 204's `mod±`). -/
def p2rLow (d : ℕ) (r : ℤ) : ℤ := ((r : ZMod (2 ^ d))).valMinAbs

/-- `r₁ = (r − r₀)/2^d`. -/
def p2rHigh (d : ℕ) (r : ℤ) : ℤ := (r - p2rLow d r) / 2 ^ d

/-- **FIPS 204 `Power2Round` (Alg. 35)** on `x ∈ ℤ_q`: `r⁺ = x mod q ∈ [0, q)`,
`(r₁, r₀) = ((r⁺ − r₀)/2^d, r⁺ mod± 2^d)`. -/
def power2Round {q : ℕ} (d : ℕ) (x : ZMod q) : ℤ × ℤ :=
  (p2rHigh d (x.val : ℤ), p2rLow d (x.val : ℤ))

/-- **The decomposition** `r = r₁·2^d + r₀`. -/
theorem p2r_decomp (d : ℕ) (r : ℤ) : r = p2rHigh d r * 2 ^ d + p2rLow d r := by
  have hdvd : ((2 ^ d : ℕ) : ℤ) ∣ r - p2rLow d r :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (p2rLow d r) r (2 ^ d)).1 (by
      rw [p2rLow, ZMod.coe_valMinAbs])
  push_cast at hdvd
  have := Int.ediv_mul_cancel hdvd
  rw [p2rHigh, this]; ring

/-- **The bound** `−2^d < 2r₀ ≤ 2^d` (every `d`). -/
theorem p2r_low_bound (d : ℕ) (r : ℤ) :
    -(2 ^ d : ℤ) < 2 * p2rLow d r ∧ 2 * p2rLow d r ≤ 2 ^ d := by
  have : NeZero (2 ^ d) := ⟨by positivity⟩
  have h := ZMod.valMinAbs_mem_Ioc ((r : ZMod (2 ^ d)))
  simp only [Set.mem_Ioc] at h
  push_cast at h
  rw [p2rLow]
  constructor <;> linarith [h.1, h.2]

/-- **FIPS 204's range** `r₀ ∈ (−2^{d−1}, 2^{d−1}]` for `1 ≤ d`. -/
theorem p2r_low_bound_fips {d : ℕ} (hd : 1 ≤ d) (r : ℤ) :
    -(2 ^ (d - 1) : ℤ) < p2rLow d r ∧ p2rLow d r ≤ 2 ^ (d - 1) := by
  have h := p2r_low_bound d r
  have h2 : (2 : ℤ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2] at h
  constructor <;> linarith [h.1, h.2]

/-- **`Power2Round` on `ℤ_q`**: `x = r₁·2^d + r₀` in `ℤ_q`. -/
theorem power2Round_zmod {q : ℕ} [NeZero q] (d : ℕ) (x : ZMod q) :
    x = (((power2Round d x).1 : ℤ) : ZMod q) * 2 ^ d + (((power2Round d x).2 : ℤ) : ZMod q) := by
  have h := p2r_decomp d (x.val : ℤ)
  have hx : x = (((x.val : ℤ)) : ZMod q) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hx, h]
  simp [power2Round]

section Lift

variable {q : ℕ}

/-- `t₁ = Power2Round(t).1`, coefficient-wise on `R_q`. -/
def p2rT1 (coef : Rq ≃+ (Fin n → ZMod q)) (d : ℕ) (t : Rq) : Rq :=
  coef.symm fun j => (((power2Round d (coef t j)).1 : ℤ) : ZMod q)

/-- `t₀ = Power2Round(t).2`, coefficient-wise on `R_q`. -/
def p2rT0 (coef : Rq ≃+ (Fin n → ZMod q)) (d : ℕ) (t : Rq) : Rq :=
  coef.symm fun j => (((power2Round d (coef t j)).2 : ℤ) : ZMod q)

/-- **The decomposition on `R_q`**: `t = t₁·2^d + t₀`. -/
theorem p2r_rq [NeZero q] (coef : Rq ≃+ (Fin n → ZMod q)) (d : ℕ) (t : Rq) :
    t = p2rT1 coef d t * 2 ^ d + p2rT0 coef d t := by
  apply coef.injective
  have hs : p2rT1 coef d t * 2 ^ d = (2 ^ d : ℕ) • p2rT1 coef d t := by
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  rw [map_add, hs, map_nsmul]
  funext j
  simp only [p2rT1, p2rT0, AddEquiv.apply_symm_apply, Pi.add_apply, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm]
  exact power2Round_zmod d (coef t j)

/-- **The `t₀` bound on `R_q`**: every coefficient of `t₀` (as an integer) is `r mod± 2^d`. -/
theorem p2rT0_bound (coef : Rq ≃+ (Fin n → ZMod q)) {d : ℕ} (hd : 1 ≤ d) (t : Rq) (j : Fin n) :
    -(2 ^ (d - 1) : ℤ) < (power2Round d (coef t j)).2 ∧
      (power2Round d (coef t j)).2 ≤ 2 ^ (d - 1) :=
  p2r_low_bound_fips hd _

end Lift

/-- **FIPS 204's public algebra with `t₁ := Power2Round(t).1`** (same `d` in `Power2Round` and in
`c·t₁·2^d`). -/
def MLPar.fips (coef : Rq ≃+ (Fin n → ZMod (2 * g * m + 1))) (sib : C → Rq) (d : ℕ) :
    MLPar Rq C n g m :=
  ⟨coef, sib, p2rT1 coef d, d⟩

/-- **The textbook point for FIPS 204**: `[A | t₁·2^d | I]·(z, −c, u) = Az − c·t₁·2^d + u`,
`t₁ = Power2Round(t).1`, `c = SampleInBall(c̃)`. -/
theorem ptTB_fips (coef : Rq ≃+ (Fin n → ZMod (2 * g * m + 1))) (sib : C → Rq) (d : ℕ)
    (pk : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq))
    (y : C × (Fin l → Rq) × (Fin k → Fin n → ℤ)) :
    ptTB (MLPar.fips coef sib d) pk y =
      Matrix.mulVec pk.1 y.2.1 - (sib y.1 * 2 ^ d) • (fun i => p2rT1 coef d (pk.2 i)) +
        fun i => coef.symm fun j => ((y.2.2 i j : ℤ) : ZMod (2 * g * m + 1)) :=
  rfl

section FipsLink

variable {Msg : Type} [DecidableEq Msg] [DecidableEq Rq] [SampleableType C] [DecidableEq C]

/-- **`stmsis_link_ml_normed` for FIPS 204's instance** `[A | Power2Round(t).1·2^d | I]` with the
challenge norm tested: if SampleInBall's range is in `B_τ`, `Pr[stVf B] ≤ Pr[norm-tested textbook
(linkRed eML encML B)]` on `MLPar.fips coef sib d`, no loss. -/
theorem stmsis_link_ml_fips (coef : Rq ≃+ (Fin n → ZMod (2 * g * m + 1))) (sib : C → Rq)
    (d : ℕ) (hg : 0 < g) (hm : 3 ≤ m) (τ : ℕ) (hsib : ∀ c, ballOK coef τ (sib c) = true)
    (AD₀ : ProbComp (Matrix (Fin k) (Fin l) Rq)) (TU : ProbComp (Fin k → Rq))
    {short shortTB : (Fin l → Rq) → Bool} (hsh : ∀ z, short z = true → shortTB z = true)
    (ζ : ℤ) (hζ : 2 * (g : ℤ) + 1 ≤ ζ)
    (B : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
      OracleComp (hspec Msg (Fin k → Fin n → ZMod m) C)
        (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → Bool)))) :
    Pr{let b ← stVf AD₀ TU short (wfML (MLPar.fips coef sib d)) B}[b = true] ≤
      Pr{let b ← (stGame AD₀ TU (okTBn (MLPar.fips coef sib d) τ shortTB ζ)
        (ptTB (MLPar.fips coef sib d)) clTB
        (linkRed (eML (MLPar.fips coef sib d)) (encML (MLPar.fips coef sib d)) B))}[b = true] :=
  stmsis_link_ml_normed (MLPar.fips coef sib d) hg hm τ hsib AD₀ TU hsh ζ hζ B

end FipsLink

end LeanGames.Comp
