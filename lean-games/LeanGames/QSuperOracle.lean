import LeanGames.QO2H

/-!
# Superposition (purified) random oracle with reprogramming registers

The state space for the adaptive-reprogramming theorem (GHHM21 Thm. 1, `LeanGames.QRepro`).
Basis labels are `Lab = Cl × Orc` with

* `Cl = (X × Y × Z) × (Fin T → S)`: the distinguisher's query input `X`, query output `Y`,
  work register `Z`, and one classical sample register `S` per step (written once, by the
  reprogramming instruction at that step, and read-only for the distinguisher);
* `Orc = X ⊕ Fin T → Y`: the oracle table `f (inl x) = O(x)` and one fresh-value register
  `f (inr n)` per step (the fresh `y` used if step `n` reprograms).

The oracle and the fresh-value registers start in the uniform superposition, the purification
of a uniformly random `O : X → Y` and uniform fresh values. A query is the basis permutation
`|x, y, z, s, f⟩ ↦ |x, y + f (inl x), z, s, f⟩` (`qry`); reprogramming at `x` is the basis
permutation swapping `f (inl x)` with the fresh register `f (inr n)` (`swp`), i.e.
`O := O[x ↦ y_n]`.

Generic tools:
* `ctrlU U`: the controlled unitary `|a, k⟩ ↦ (U k |a⟩) |k⟩` on `A × K`.
* `avg κ`: the projector making coordinate `κ c` of the `I → Y` register uniform (averaging
  over its value). `avg (fun _ => inl x)` is `P_x` (oracle entry `x` uniform), and
  `avg (fun _ => inr n)` is the projector "fresh register `n` untouched".

Main results here: `avg` is an orthogonal projector (`avg_idem`, `avg_isSymmetric`), the
projectors commute (`avg_comm`), lifted unitaries commute with them, and the number operator
bound (`Nexp_qry_le`): the expected number of non-uniform oracle entries,
`Nexp v = ∑ₓ ‖(1 - Pₓ) v‖²`, grows by at most `‖v‖²` per query and is unchanged by every
other step.
-/

set_option linter.unusedSectionVars false

namespace QROM

open scoped InnerProductSpace
open RCLike

section Split

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A symmetric idempotent splits inner products. -/
theorem inner_split (P : E →ₗ[ℂ] E) (hPs : P.IsSymmetric) (hPi : ∀ v, P (P v) = P v)
    (x y : E) : ⟪x, y⟫_ℂ = ⟪P x, P y⟫_ℂ + ⟪x - P x, y - P y⟫_ℂ := by
  have o1 : ⟪P x, y - P y⟫_ℂ = 0 := by
    rw [hPs, map_sub, hPi, sub_self, inner_zero_right]
  have o2 : ⟪x - P x, P y⟫_ℂ = 0 := by
    rw [← hPs, map_sub, hPi, sub_self, inner_zero_left]
  have hx : x = P x + (x - P x) := by abel
  have hy : y = P y + (y - P y) := by abel
  conv_lhs => rw [hx, hy]
  rw [inner_add_left, inner_add_right, inner_add_right, o1, o2]
  ring

theorem norm_sq_split (P : E →ₗ[ℂ] E) (hPs : P.IsSymmetric) (hPi : ∀ v, P (P v) = P v)
    (x : E) : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have h := congrArg re (inner_split P hPs hPi x x)
  simpa only [inner_self_eq_norm_sq, map_add] using h

end Split

section Ctrl

variable {A K : Type*} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]

/-- The slice `a ↦ v (a, k)` of a vector on `A × K`. -/
noncomputable def sliceL (k : K) : EuclideanSpace ℂ (A × K) →ₗ[ℂ] EuclideanSpace ℂ A where
  toFun v := WithLp.toLp 2 (fun a => v (a, k))
  map_add' v w := by ext a; simp
  map_smul' c v := by ext a; simp

@[simp] theorem sliceL_apply (k : K) (v : EuclideanSpace ℂ (A × K)) (a : A) :
    sliceL k v a = v (a, k) := rfl

/-- The controlled linear map `|a, k⟩ ↦ (U k |a⟩) |k⟩`. -/
noncomputable def ctrlL (U : K → EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A) :
    EuclideanSpace ℂ (A × K) →ₗ[ℂ] EuclideanSpace ℂ (A × K) where
  toFun v := WithLp.toLp 2 (fun p => U p.2 (sliceL p.2 v) p.1)
  map_add' v w := by ext p; simp
  map_smul' c v := by ext p; simp

theorem ctrlL_apply (U : K → EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A)
    (v : EuclideanSpace ℂ (A × K)) (p : A × K) : ctrlL U v p = U p.2 (sliceL p.2 v) p.1 := rfl

theorem sliceL_ctrlL (U : K → EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A)
    (v : EuclideanSpace ℂ (A × K)) (k : K) : sliceL k (ctrlL U v) = U k (sliceL k v) := by
  ext a; rfl

theorem norm_sq_eq_sum_slice (v : EuclideanSpace ℂ (A × K)) :
    ‖v‖ ^ 2 = ∑ k, ‖sliceL k v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EuclideanSpace.norm_sq_eq]; rfl

theorem norm_ctrlL (U : K → EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A)
    (hU : ∀ k x, ‖U k x‖ = ‖x‖) (v : EuclideanSpace ℂ (A × K)) : ‖ctrlL U v‖ = ‖v‖ := by
  have h : ‖ctrlL U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum_slice, norm_sq_eq_sum_slice]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sliceL_ctrlL, hU]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The controlled unitary `|a, k⟩ ↦ (U k |a⟩) |k⟩` on `A × K`. -/
noncomputable def ctrlU (U : K → EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    EuclideanSpace ℂ (A × K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × K) :=
  LinearIsometryEquiv.mk
    (LinearEquiv.ofLinear (ctrlL fun k => (U k).toLinearEquiv.toLinearMap)
      (ctrlL fun k => (U k).symm.toLinearEquiv.toLinearMap)
      (LinearMap.ext fun v => by
        ext p; simp [ctrlL_apply, sliceL_ctrlL])
      (LinearMap.ext fun v => by
        ext p; simp [ctrlL_apply, sliceL_ctrlL]))
    (fun v => norm_ctrlL _ (fun k x => by simp) v)

theorem ctrlU_apply (U : K → EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (v : EuclideanSpace ℂ (A × K)) (p : A × K) : ctrlU U v p = U p.2 (sliceL p.2 v) p.1 := rfl

theorem sliceL_ctrlU (U : K → EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (v : EuclideanSpace ℂ (A × K)) (k : K) : sliceL k (ctrlU U v) = U k (sliceL k v) := by
  ext a; rfl

end Ctrl

/-- Relabel the basis along an equivalence of label types. -/
noncomputable def relabel {M M' : Type*} [Fintype M] [Fintype M'] (e : M ≃ M') :
    EuclideanSpace ℂ M ≃ₗᵢ[ℂ] EuclideanSpace ℂ M' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

theorem relabel_apply {M M' : Type*} [Fintype M] [Fintype M'] (e : M ≃ M')
    (v : EuclideanSpace ℂ M) (m : M') : relabel e v m = v (e.symm m) := rfl

theorem relabel_symm_apply {M M' : Type*} [Fintype M] [Fintype M'] (e : M ≃ M')
    (v : EuclideanSpace ℂ M') (m : M) : (relabel e).symm v m = v (e m) := by
  conv_rhs => rw [← (relabel e).apply_symm_apply v]
  rw [relabel_apply, Equiv.symm_apply_apply]

theorem permU_symm_apply {M : Type*} [Fintype M] [DecidableEq M] (σ : M ≃ M)
    (v : EuclideanSpace ℂ M) (m : M) : (permU σ).symm v m = v (σ m) := by
  conv_rhs => rw [← (permU σ).apply_symm_apply v]
  rw [permU_apply, Equiv.symm_apply_apply]

section Avg

variable {C I Y : Type*} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- `avg κ`: average the coordinate `κ c` of the `I → Y` register over `Y`. For a constant `κ`
this is the projector onto "that coordinate is in the uniform superposition". -/
noncomputable def avg (κ : C → I) :
    EuclideanSpace ℂ (C × (I → Y)) →ₗ[ℂ] EuclideanSpace ℂ (C × (I → Y)) where
  toFun v := WithLp.toLp 2 (fun m =>
    (Fintype.card Y : ℂ)⁻¹ * ∑ y, v (m.1, Function.update m.2 (κ m.1) y))
  map_add' v w := by
    ext m; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    ext m
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]; ring

theorem avg_apply (κ : C → I) (v : EuclideanSpace ℂ (C × (I → Y))) (m : C × (I → Y)) :
    avg κ v m = (Fintype.card Y : ℂ)⁻¹ * ∑ y, v (m.1, Function.update m.2 (κ m.1) y) := rfl

theorem card_ne_zero' : (Fintype.card Y : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem avg_update (κ : C → I) (v : EuclideanSpace ℂ (C × (I → Y))) (c : C) (f : I → Y)
    (y : Y) : avg κ v (c, Function.update f (κ c) y) = avg κ v (c, f) := by
  simp only [avg_apply, Function.update_idem]

theorem avg_idem (κ : C → I) (v : EuclideanSpace ℂ (C × (I → Y))) :
    avg κ (avg κ v) = avg κ v := by
  ext ⟨c, f⟩
  rw [avg_apply]
  dsimp only
  simp only [avg_update, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [card_ne_zero' (Y := Y)]

theorem avg_comm (κ κ' : C → I) (v : EuclideanSpace ℂ (C × (I → Y))) :
    avg κ (avg κ' v) = avg κ' (avg κ v) := by
  ext ⟨c, f⟩
  by_cases hκ : κ c = κ' c
  · have h1 : avg κ (avg κ' v) (c, f) = avg κ' v (c, f) := by
      rw [avg_apply]; dsimp only
      simp only [hκ, avg_update, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [card_ne_zero' (Y := Y)]
    have h2 : avg κ' (avg κ v) (c, f) = avg κ v (c, f) := by
      rw [avg_apply]; dsimp only
      simp only [← hκ, avg_update, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [card_ne_zero' (Y := Y)]
    rw [h1, h2, avg_apply, avg_apply, hκ]
  · simp only [avg_apply]
    simp_rw [Function.update_comm hκ]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm]

/-- Reindexing `(f, y) ↦ (f[i ↦ y], f i)`. -/
theorem sum_update_swap (i : I) (G : (I → Y) → (I → Y) → ℂ) :
    ∑ f, ∑ y, G (Function.update f i y) f = ∑ f, ∑ y, G f (Function.update f i y) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (I → Y) × Y ≃ (I → Y) × Y :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact Fintype.sum_equiv e _ _ (fun p => by simp [e])

theorem avg_isSymmetric (κ : C → I) : (avg (Y := Y) κ).IsSymmetric := by
  intro v u
  simp only [PiLp.inner_apply, RCLike.inner_apply, avg_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_mul, map_inv₀, map_natCast, map_sum, Finset.mul_sum, Finset.sum_mul]
  have := sum_update_swap (κ c)
    (fun a b => (Fintype.card Y : ℂ)⁻¹ * (u (c, b) * (starRingEnd ℂ) (v (c, a))))
  simp only at this
  calc _ = ∑ f, ∑ y, (Fintype.card Y : ℂ)⁻¹ *
          (u (c, f) * (starRingEnd ℂ) (v (c, Function.update f (κ c) y))) :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := this
    _ = _ := Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => by ring

/-- A vector fixed by `avg κ` is unchanged by changing coordinate `κ c`. -/
theorem eq_of_avg_eq (κ : C → I) (v : EuclideanSpace ℂ (C × (I → Y))) (hv : avg κ v = v)
    (c : C) (f : I → Y) (y : Y) : v (c, Function.update f (κ c) y) = v (c, f) := by
  rw [← hv, avg_update]

/-- `‖v - avg κ v‖ ≤ ‖v‖`. -/
theorem norm_sub_avg_le (κ : C → I) (v : EuclideanSpace ℂ (C × (I → Y))) :
    ‖v - avg κ v‖ ≤ ‖v‖ := by
  have h := norm_sq_split (avg κ) (avg_isSymmetric κ) (avg_idem κ) v
  nlinarith [norm_nonneg (v - avg κ v), norm_nonneg v, sq_nonneg ‖avg κ v‖]

/-- Unitaries acting on the `C` register only commute with every constant-coordinate `avg`. -/
theorem avg_ctrlU_comm (L : EuclideanSpace ℂ C ≃ₗᵢ[ℂ] EuclideanSpace ℂ C) (i : I)
    (v : EuclideanSpace ℂ (C × (I → Y))) :
    avg (fun _ => i) (ctrlU (fun _ => L) v) = ctrlU (fun _ => L) (avg (fun _ => i) v) := by
  have hs : ∀ f, sliceL f (avg (fun _ : C => i) v) =
      (Fintype.card Y : ℂ)⁻¹ • ∑ y, sliceL (Function.update f i y) v := by
    intro f; ext c; simp [avg_apply]
  ext ⟨c, f⟩
  rw [ctrlU_apply, avg_apply]
  dsimp only
  rw [hs, map_smul, map_sum]
  simp [ctrlU_apply]

end Avg


section Model

variable {X Y Z S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] [Inhabited S]
  {T : ℕ}

/-- The distinguisher's basis labels: query input, query output, work register, and one
classical sample register per step. -/
abbrev Cl (X Y Z S : Type) (T : ℕ) := (X × Y × Z) × (Fin T → S)
/-- The oracle table (`inl x`) and one fresh-value register per step (`inr n`). -/
abbrev Orc (X Y : Type) (T : ℕ) := X ⊕ Fin T → Y
/-- Basis labels of the whole system. -/
abbrev Lab (X Y Z S : Type) (T : ℕ) := Cl X Y Z S T × Orc X Y T
/-- The state space. -/
abbrev St (X Y Z S : Type) (T : ℕ) := EuclideanSpace ℂ (Lab X Y Z S T)

variable (X Y Z S T) in
/-- `P_x`: the projector onto "oracle entry `x` is in the uniform superposition". -/
noncomputable def Pora (x : X) : St X Y Z S T →ₗ[ℂ] St X Y Z S T :=
  avg (fun _ : Cl X Y Z S T => (Sum.inl x : X ⊕ Fin T))

variable (X Y Z S) in
/-- `Q_n`: the projector onto "fresh-value register `n` is in the uniform superposition". -/
noncomputable def Panc (n : Fin T) : St X Y Z S T →ₗ[ℂ] St X Y Z S T :=
  avg (fun _ : Cl X Y Z S T => (Sum.inr n : X ⊕ Fin T))

variable (Y Z) in
/-- The controlled projector of the reprogramming at step `n`: oracle entry `pt (s n)` uniform,
`s n` being the sample drawn at step `n`. -/
noncomputable def Pctl (pt : S → X) (n : Fin T) : St X Y Z S T →ₗ[ℂ] St X Y Z S T :=
  avg (fun c : Cl X Y Z S T => (Sum.inl (pt (c.2 n)) : X ⊕ Fin T))

variable (X Y Z S T) in
/-- The expected number of non-uniform oracle entries, `⟨v| N |v⟩` for the number operator
`N = ∑ₓ (1 - Pₓ)`. -/
noncomputable def Nexp (v : St X Y Z S T) : ℝ := ∑ x, ‖v - Pora X Y Z S T x v‖ ^ 2

/-! ### Query -/

variable (X Y Z S T) in
/-- The query permutation `|x, y, z, s, f⟩ ↦ |x, y + f (inl x), z, s, f⟩`. -/
def qryEquiv : Lab X Y Z S T ≃ Lab X Y Z S T where
  toFun m := (((m.1.1.1, m.1.1.2.1 + m.2 (Sum.inl m.1.1.1), m.1.1.2.2), m.1.2), m.2)
  invFun m := (((m.1.1.1, m.1.1.2.1 - m.2 (Sum.inl m.1.1.1), m.1.1.2.2), m.1.2), m.2)
  left_inv m := by simp
  right_inv m := by simp

variable (X Y Z S T) in
/-- A query to the superposition oracle. -/
noncomputable def qry : St X Y Z S T ≃ₗᵢ[ℂ] St X Y Z S T := permU (qryEquiv X Y Z S T)

theorem qry_apply (v : St X Y Z S T) (m : Lab X Y Z S T) :
    qry X Y Z S T v m =
      v (((m.1.1.1, m.1.1.2.1 - m.2 (Sum.inl m.1.1.1), m.1.1.2.2), m.1.2), m.2) := rfl

/-- Queries commute with every fresh-register projector. -/
theorem Panc_qry (n : Fin T) (v : St X Y Z S T) :
    Panc X Y Z S n (qry X Y Z S T v) = qry X Y Z S T (Panc X Y Z S n v) := by
  ext ⟨c, f⟩
  simp [Panc, avg_apply, qry_apply, Function.update_apply]

/-- Off the queried input, a query commutes with `P_x`. -/
theorem Pora_qry_off (x : X) (v : St X Y Z S T) (m : Lab X Y Z S T) (hm : m.1.1.1 ≠ x) :
    Pora X Y Z S T x (qry X Y Z S T v) m = qry X Y Z S T (Pora X Y Z S T x v) m := by
  obtain ⟨c, f⟩ := m
  simp [Pora, avg_apply, qry_apply, Function.update_apply, hm]

/-- Masks on the classical part commute with every `avg`. -/
theorem mask_avg (p : Cl X Y Z S T → Prop) [DecidablePred p] (κ : Cl X Y Z S T → X ⊕ Fin T)
    (v : St X Y Z S T) :
    mask (fun m : Lab X Y Z S T => p m.1) (avg κ v) =
      avg κ (mask (fun m : Lab X Y Z S T => p m.1) v) := by
  ext ⟨c, f⟩
  by_cases h : p c <;> simp [mask_apply, avg_apply, h]

/-- The basis-measurement probability after a permutation. -/
theorem basisProb_permU {M : Type*} [Fintype M] [DecidableEq M] (σ : M ≃ M) (p : M → Prop)
    [DecidablePred p] (v : EuclideanSpace ℂ M) :
    basisProb p (permU σ v) = basisProb (fun m => p (σ m)) v := by
  unfold basisProb
  exact (Fintype.sum_equiv σ _ _ (fun m => by simp [permU_apply])).symm

theorem basisProb_add_not {M : Type*} [Fintype M] (p : M → Prop) [DecidablePred p]
    (v : EuclideanSpace ℂ M) :
    basisProb p v + basisProb (fun m => ¬ p m) v = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, basisProb, basisProb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : p m <;> simp [h]

theorem basisProb_le {M : Type*} [Fintype M] (p : M → Prop) [DecidablePred p]
    (v : EuclideanSpace ℂ M) : basisProb p v ≤ ‖v‖ ^ 2 := by
  have := basisProb_add_not p v
  have h0 : 0 ≤ basisProb (fun m => ¬ p m) v :=
    Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
  linarith

theorem basisProb_congr {M : Type*} [Fintype M] (p : M → Prop) [DecidablePred p]
    (v w : EuclideanSpace ℂ M) (h : ∀ m, p m → v m = w m) : basisProb p v = basisProb p w := by
  unfold basisProb
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : p m <;> simp [hm, h]

/-- **Number-operator bound for one query**: `⟨N⟩` grows by at most `‖v‖²`. -/
theorem Nexp_qry_le (v : St X Y Z S T) :
    Nexp X Y Z S T (qry X Y Z S T v) ≤ Nexp X Y Z S T v + ‖v‖ ^ 2 := by
  set D : X → St X Y Z S T → St X Y Z S T := fun x w => w - Pora X Y Z S T x w with hD
  have hDl : ∀ x w, D x w = w - avg (fun _ : Cl X Y Z S T => (Sum.inl x : X ⊕ Fin T)) w :=
    fun _ _ => rfl
  -- off-input part
  have off : ∀ x, basisProb (fun m : Lab X Y Z S T => ¬ m.1.1.1 = x) (D x (qry X Y Z S T v)) ≤
      ‖D x v‖ ^ 2 := by
    intro x
    have h1 : basisProb (fun m : Lab X Y Z S T => ¬ m.1.1.1 = x) (D x (qry X Y Z S T v)) =
        basisProb (fun m : Lab X Y Z S T => ¬ m.1.1.1 = x) (qry X Y Z S T (D x v)) := by
      refine basisProb_congr _ _ _ fun m hm => ?_
      simp only [hD, PiLp.sub_apply, map_sub]
      rw [Pora_qry_off x v m hm]
    rw [h1, qry, basisProb_permU]
    exact basisProb_le _ _
  -- on-input part
  have on : ∀ x, basisProb (fun m : Lab X Y Z S T => m.1.1.1 = x) (D x (qry X Y Z S T v)) ≤
      basisProb (fun m : Lab X Y Z S T => m.1.1.1 = x) (qry X Y Z S T v) := by
    intro x
    rw [← norm_mask_sq, ← norm_mask_sq]
    have hm : mask (fun m : Lab X Y Z S T => m.1.1.1 = x) (D x (qry X Y Z S T v)) =
        D x (mask (fun m : Lab X Y Z S T => m.1.1.1 = x) (qry X Y Z S T v)) := by
      rw [hDl, hDl, map_sub]
      rw [mask_avg (fun c : Cl X Y Z S T => c.1.1 = x)]
    rw [hm, hDl]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_avg_le _ _) 2
  have hsum : ∑ x, basisProb (fun m : Lab X Y Z S T => m.1.1.1 = x) (qry X Y Z S T v) =
      ‖v‖ ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map (qry X Y Z S T) v, EuclideanSpace.norm_sq_eq]
    unfold basisProb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  have each : ∀ x, ‖D x (qry X Y Z S T v)‖ ^ 2 ≤
      ‖D x v‖ ^ 2 + basisProb (fun m : Lab X Y Z S T => m.1.1.1 = x) (qry X Y Z S T v) := by
    intro x
    rw [← basisProb_add_not (fun m : Lab X Y Z S T => m.1.1.1 = x)]
    linarith [off x, on x]
  unfold Nexp
  calc ∑ x, ‖qry X Y Z S T v - Pora X Y Z S T x (qry X Y Z S T v)‖ ^ 2
      ≤ ∑ x, (‖D x v‖ ^ 2 +
          basisProb (fun m : Lab X Y Z S T => m.1.1.1 = x) (qry X Y Z S T v)) :=
        Finset.sum_le_sum fun x _ => each x
    _ = _ := by rw [Finset.sum_add_distrib, hsum]

/-! ### Unitaries on the classical part -/

/-- Lift a unitary on the classical part (identity on the oracle registers). -/
noncomputable def liftC (L : EuclideanSpace ℂ (Cl X Y Z S T) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (Cl X Y Z S T)) : St X Y Z S T ≃ₗᵢ[ℂ] St X Y Z S T :=
  ctrlU (fun _ : Orc X Y T => L)

theorem avg_liftC (L : EuclideanSpace ℂ (Cl X Y Z S T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Cl X Y Z S T))
    (i : X ⊕ Fin T) (v : St X Y Z S T) :
    avg (fun _ : Cl X Y Z S T => i) (liftC L v) = liftC L (avg (fun _ : Cl X Y Z S T => i) v) :=
  avg_ctrlU_comm L i v

theorem Nexp_liftC (L : EuclideanSpace ℂ (Cl X Y Z S T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Cl X Y Z S T))
    (v : St X Y Z S T) : Nexp X Y Z S T (liftC L v) = Nexp X Y Z S T v := by
  unfold Nexp
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pora, avg_liftC, ← map_sub, LinearIsometryEquiv.norm_map]

/-- A distinguisher unitary: a family of unitaries on `X × Y × Z` controlled by the classical
sample registers (which the distinguisher can read but not overwrite). -/
noncomputable def advU (U : (Fin T → S) → EuclideanSpace ℂ (X × Y × Z) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (X × Y × Z)) : St X Y Z S T ≃ₗᵢ[ℂ] St X Y Z S T :=
  liftC (ctrlU U)

/-- Splitting off the sample register `n`. -/
def splitEq (n : Fin T) :
    Cl X Y Z S T ≃ S × ((X × Y × Z) × ({m : Fin T // m ≠ n} → S)) where
  toFun c := (c.2 n, c.1, fun m => c.2 m)
  invFun q := (q.2.1, fun m => if h : m = n then q.1 else q.2.2 ⟨m, h⟩)
  left_inv c := by
    refine Prod.ext rfl (funext fun m => ?_)
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  right_inv q := by
    obtain ⟨t, w, r⟩ := q
    refine Prod.ext (by simp) (Prod.ext rfl (funext fun m => ?_))
    simp [m.2]

/-- The sampling unitary on the classical part at step `n`: controlled by the distinguisher
register `w`, apply `V w` to the sample register `n`. For a fresh register (`|default⟩`), this
prepares `V w |default⟩ = ∑ₜ αₜ |t⟩`, i.e. samples `t` with probability `|αₜ|²`. -/
noncomputable def prepC (n : Fin T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    EuclideanSpace ℂ (Cl X Y Z S T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Cl X Y Z S T) :=
  (relabel (splitEq (X := X) (Y := Y) (Z := Z) (S := S) n)).trans
    ((ctrlU (fun k : (X × Y × Z) × ({m : Fin T // m ≠ n} → S) => V k.1)).trans
      (relabel (splitEq (X := X) (Y := Y) (Z := Z) (S := S) n)).symm)

theorem splitEq_symm_apply (n : Fin T) (c : Cl X Y Z S T) (t : S) :
    (splitEq n).symm (t, c.1, fun m => c.2 m) = (c.1, Function.update c.2 n t) := by
  refine Prod.ext rfl (funext fun m => ?_)
  by_cases h : m = n
  · subst h; simp [splitEq]
  · simp [splitEq, h, Function.update_apply]

theorem prepC_apply (n : Fin T) (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (u : EuclideanSpace ℂ (Cl X Y Z S T)) (c : Cl X Y Z S T) :
    prepC n V u c =
      V c.1 (WithLp.toLp 2 (fun t => u (c.1, Function.update c.2 n t))) (c.2 n) := by
  simp only [prepC, LinearIsometryEquiv.trans_apply]
  rw [relabel_symm_apply, ctrlU_apply]
  have h : sliceL ((splitEq (X := X) (Y := Y) (Z := Z) n) c).2
      (relabel (splitEq (X := X) (Y := Y) (Z := Z) n) u) =
      WithLp.toLp 2 (fun t => u (c.1, Function.update c.2 n t)) := by
    ext t
    simp only [sliceL_apply, PiLp.toLp_apply, relabel_apply]
    rw [show (splitEq (X := X) (Y := Y) (Z := Z) n).symm
        (t, ((splitEq (X := X) (Y := Y) (Z := Z) n) c).2) = (c.1, Function.update c.2 n t) from
      splitEq_symm_apply n c t]
  rw [h]
  rfl

/-- The step-`n` sampling on the whole state. -/
noncomputable def prep (n : Fin T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    St X Y Z S T ≃ₗᵢ[ℂ] St X Y Z S T :=
  liftC (prepC n V)

theorem prep_apply (n : Fin T) (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (v : St X Y Z S T) (c : Cl X Y Z S T) (f : Orc X Y T) :
    prep n V v (c, f) =
      V c.1 (WithLp.toLp 2 (fun t => v ((c.1, Function.update c.2 n t), f))) (c.2 n) := by
  rw [prep, liftC, ctrlU_apply]
  exact prepC_apply n V _ c

/-- On a state whose sample register `n` is fresh, sampling multiplies by the amplitude
`(V w |default⟩)(s n)`. -/
theorem prep_apply_fresh (n : Fin T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (v : St X Y Z S T)
    (hv : ∀ c f, c.2 n ≠ default → v (c, f) = 0) (c : Cl X Y Z S T) (f : Orc X Y T) :
    prep n V v (c, f) = V c.1 (EuclideanSpace.single default 1) (c.2 n) *
      v ((c.1, Function.update c.2 n default), f) := by
  rw [prep_apply]
  have : (WithLp.toLp 2 (fun t => v ((c.1, Function.update c.2 n t), f)) :
      EuclideanSpace ℂ S) = v ((c.1, Function.update c.2 n default), f) •
        EuclideanSpace.single default 1 := by
    ext t
    by_cases ht : t = default
    · subst ht; simp
    · rw [PiLp.toLp_apply, hv _ _ (by simpa using ht)]
      simp [ht]
  rw [this, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-! ### Reprogramming swap -/

variable (X Y Z) in
/-- The reprogramming permutation at step `n`: swap the oracle entry `pt (s n)` with the fresh
register `n`, i.e. `O := O[pt (s n) ↦ y_n]` (the old value moves to register `n`). -/
def swEquiv (pt : S → X) (n : Fin T) : Lab X Y Z S T ≃ Lab X Y Z S T where
  toFun m := (m.1, m.2 ∘ Equiv.swap (Sum.inl (pt (m.1.2 n))) (Sum.inr n))
  invFun m := (m.1, m.2 ∘ Equiv.swap (Sum.inl (pt (m.1.2 n))) (Sum.inr n))
  left_inv m := Prod.ext rfl (funext fun i => by simp)
  right_inv m := Prod.ext rfl (funext fun i => by simp)

variable (X Y Z) in
/-- The reprogramming unitary at step `n`. -/
noncomputable def swp (pt : S → X) (n : Fin T) : St X Y Z S T ≃ₗᵢ[ℂ] St X Y Z S T :=
  permU (swEquiv X Y Z pt n)

theorem swp_apply (pt : S → X) (n : Fin T) (v : St X Y Z S T) (c : Cl X Y Z S T)
    (f : Orc X Y T) :
    swp X Y Z pt n v (c, f) = v (c, f ∘ Equiv.swap (Sum.inl (pt (c.2 n))) (Sum.inr n)) := rfl

theorem comp_swap_update {I : Type*} [DecidableEq I] (f : I → Y) (a b i : I) (y : Y) :
    Function.update f i y ∘ Equiv.swap a b =
      Function.update (f ∘ Equiv.swap a b) (Equiv.swap a b i) y := by
  funext j
  simp only [Function.comp, Function.update_apply]
  congr 1
  exact propext Equiv.swap_apply_eq_iff

/-- Swaps at other steps commute with the fresh-register projector `Q_n`. -/
theorem Panc_swp (pt : S → X) (n m : Fin T) (hmn : m ≠ n) (v : St X Y Z S T) :
    Panc X Y Z S n (swp X Y Z pt m v) = swp X Y Z pt m (Panc X Y Z S n v) := by
  ext ⟨c, f⟩
  simp only [Panc, avg_apply, swp_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [comp_swap_update, Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hmn.symm)]

/-- `Q_n ∘ swap_n = swap_n ∘ P^ctrl_n`: the swap moves the fresh register onto the oracle entry. -/
theorem Panc_swp_self (pt : S → X) (n : Fin T) (v : St X Y Z S T) :
    Panc X Y Z S n (swp X Y Z pt n v) = swp X Y Z pt n (Pctl Y Z pt n v) := by
  ext ⟨c, f⟩
  simp only [Panc, Pctl, avg_apply, swp_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [comp_swap_update, Equiv.swap_apply_right]

/-- A vector with both swapped coordinates uniform is fixed by the swap. -/
theorem swp_fixed (pt : S → X) (n : Fin T) (v : St X Y Z S T)
    (h1 : Panc X Y Z S n v = v) (h2 : Pctl Y Z pt n v = v) : swp X Y Z pt n v = v := by
  ext ⟨c, f⟩
  rw [swp_apply]
  have e : f ∘ Equiv.swap (Sum.inl (pt (c.2 n))) (Sum.inr n) =
      Function.update (Function.update f (Sum.inl (pt (c.2 n))) (f (Sum.inr n))) (Sum.inr n)
        (f (Sum.inl (pt (c.2 n)))) := by
    funext j
    simp only [Function.comp, Function.update_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  rw [e, eq_of_avg_eq (fun _ : Cl X Y Z S T => (Sum.inr n : X ⊕ Fin T)) v h1,
    eq_of_avg_eq (fun c : Cl X Y Z S T => (Sum.inl (pt (c.2 n)) : X ⊕ Fin T)) v h2]

/-- Masks reading the classical part and the oracle table (not the fresh registers) commute
with `Q_n`. -/
theorem mask_Panc (acc : Cl X Y Z S T → (X → Y) → Bool) (n : Fin T) (v : St X Y Z S T) :
    mask (fun m : Lab X Y Z S T => acc m.1 (fun x => m.2 (Sum.inl x)) = true)
        (Panc X Y Z S n v) =
      Panc X Y Z S n
        (mask (fun m : Lab X Y Z S T => acc m.1 (fun x => m.2 (Sum.inl x)) = true) v) := by
  ext ⟨c, f⟩
  have hf : ∀ y : Y, (fun x => Function.update f (Sum.inr n) y (Sum.inl x)) =
      fun x => f (Sum.inl x) := fun y => funext fun x => by simp [Function.update_apply]
  by_cases h : acc c (fun x => f (Sum.inl x)) = true <;>
    simp [mask_apply, Panc, avg_apply, h, hf]

end Model


section Fresh

variable {X Y Z S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] [Inhabited S]
  {T : ℕ}

variable (X Y Z S T) in
/-- `Fresh j v`: every sample register `k ≥ j` of `v` is still in its initial state
`|default⟩`. -/
def Fresh (j : ℕ) (v : St X Y Z S T) : Prop :=
  ∀ (c : Cl X Y Z S T) (f : Orc X Y T), (∃ k : Fin T, j ≤ k.val ∧ c.2 k ≠ default) → v (c, f) = 0

theorem Fresh.mono {j j' : ℕ} (h : j ≤ j') {v : St X Y Z S T} (hv : Fresh X Y Z S T j v) :
    Fresh X Y Z S T j' v := fun c f ⟨k, hk, hk'⟩ => hv c f ⟨k, h.trans hk, hk'⟩

theorem Fresh.qry {j : ℕ} {v : St X Y Z S T} (hv : Fresh X Y Z S T j v) :
    Fresh X Y Z S T j (qry X Y Z S T v) := fun c f hk => by
  rw [qry_apply]; exact hv _ _ hk

theorem Fresh.swp (pt : S → X) (n : Fin T) {j : ℕ} {v : St X Y Z S T}
    (hv : Fresh X Y Z S T j v) : Fresh X Y Z S T j (swp X Y Z pt n v) := fun c f hk => by
  rw [swp_apply]; exact hv _ _ hk

theorem Fresh.advU (U : (Fin T → S) → EuclideanSpace ℂ (X × Y × Z) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (X × Y × Z)) {j : ℕ} {v : St X Y Z S T} (hv : Fresh X Y Z S T j v) :
    Fresh X Y Z S T j (advU U v) := fun c f hk => by
  have h0 : sliceL c.2 (sliceL f v) = 0 := by
    ext w; exact hv _ _ hk
  show ctrlU U (sliceL f v) c = 0
  rw [ctrlU_apply, h0, map_zero]; rfl

theorem Fresh.prep (n : Fin T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) {j : ℕ} (hj : n.val < j)
    {v : St X Y Z S T} (hv : Fresh X Y Z S T j v) : Fresh X Y Z S T j (prep n V v) :=
  fun c f ⟨k, hk, hk'⟩ => by
  have hkn : k ≠ n := fun h => by subst h; omega
  have h0 : (WithLp.toLp 2 (fun t => v ((c.1, Function.update c.2 n t), f)) :
      EuclideanSpace ℂ S) = 0 := by
    ext t
    simp only [PiLp.toLp_apply, PiLp.zero_apply]
    exact hv _ _ ⟨k, hk, by simpa [Function.update_apply, hkn] using hk'⟩
  rw [prep_apply, h0, map_zero]; rfl

/-- Lifted unitaries and `Panc` (constant `avg`) commute; used for sampling steps. -/
theorem Panc_prep (k n : Fin T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (v : St X Y Z S T) :
    Panc X Y Z S k (prep n V v) = prep n V (Panc X Y Z S k v) :=
  avg_liftC _ _ _

theorem Panc_advU (k : Fin T) (U : (Fin T → S) → EuclideanSpace ℂ (X × Y × Z) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (X × Y × Z)) (v : St X Y Z S T) :
    Panc X Y Z S k (advU U v) = advU U (Panc X Y Z S k v) :=
  avg_liftC _ _ _

theorem Nexp_prep (n : Fin T) (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (v : St X Y Z S T) : Nexp X Y Z S T (prep n V v) = Nexp X Y Z S T v :=
  Nexp_liftC _ _

theorem Nexp_advU (U : (Fin T → S) → EuclideanSpace ℂ (X × Y × Z) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (X × Y × Z)) (v : St X Y Z S T) :
    Nexp X Y Z S T (advU U v) = Nexp X Y Z S T v :=
  Nexp_liftC _ _

theorem splitEq_symm_snd_self (n : Fin T) (t : S)
    (q : (X × Y × Z) × ({m : Fin T // m ≠ n} → S)) :
    ((splitEq (X := X) (Y := Y) (Z := Z) n).symm (t, q)).2 n = t := by
  simp [splitEq]

theorem splitEq_symm_update (n : Fin T) (t t' : S)
    (q : (X × Y × Z) × ({m : Fin T // m ≠ n} → S)) :
    Function.update ((splitEq (X := X) (Y := Y) (Z := Z) n).symm (t, q)).2 n t' =
      ((splitEq (X := X) (Y := Y) (Z := Z) n).symm (t', q)).2 := by
  funext m
  by_cases h : m = n
  · subst h; simp [splitEq]
  · simp [splitEq, h, Function.update_apply]

/-- **The reprogramming error is at most `p_max ⟨N⟩`** (GHHM Eq. (12) in expectation form).
`ψ` is the state before the sampling at step `n` (sample register `n` fresh), `V w |default⟩`
puts mass at most `pm` on each fibre `pt⁻¹ x`. Then the part of the sampled state whose
oracle entry at the sampled point is not uniform has squared norm at most `pm · ⟨N⟩_ψ`. -/
theorem eps_le (pt : S → X) (n : Fin T)
    (V : X × Y × Z → EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (pm : ℝ) (hpm : 0 ≤ pm)
    (hV : ∀ w x, ∑ t ∈ Finset.univ.filter (fun t => pt t = x),
      ‖V w (EuclideanSpace.single default 1) t‖ ^ 2 ≤ pm)
    (ψ : St X Y Z S T) (hψ : ∀ c f, c.2 n ≠ default → ψ (c, f) = 0) :
    ‖prep n V ψ - Pctl Y Z pt n (prep n V ψ)‖ ^ 2 ≤ pm * Nexp X Y Z S T ψ := by
  set e0 : EuclideanSpace ℂ S := EuclideanSpace.single default 1 with he0
  set a := prep n V ψ with ha_def
  have ha : ∀ c f, a (c, f) =
      V c.1 e0 (c.2 n) * ψ ((c.1, Function.update c.2 n default), f) :=
    fun c f => prep_apply_fresh n V ψ hψ c f
  set D : X → St X Y Z S T := fun x => ψ - Pora X Y Z S T x ψ with hD_def
  have hD : ∀ c f, (a - Pctl Y Z pt n a) (c, f) =
      V c.1 e0 (c.2 n) * D (pt (c.2 n)) ((c.1, Function.update c.2 n default), f) := by
    intro c f
    simp only [hD_def, PiLp.sub_apply, Pctl, Pora, avg_apply, ha]
    rw [← Finset.mul_sum]; ring
  set B : (X × Y × Z) × ({m : Fin T // m ≠ n} → S) → X → ℝ := fun q x =>
    ∑ f, ‖D x ((splitEq n).symm (default, q), f)‖ ^ 2 with hB
  have hB0 : ∀ q x, 0 ≤ B q x := fun q x => Finset.sum_nonneg fun _ _ => by positivity
  have step1 : ‖a - Pctl Y Z pt n a‖ ^ 2 =
      ∑ q, ∑ t, ‖V q.1 e0 t‖ ^ 2 * B q (pt t) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [← (splitEq (X := X) (Y := Y) (Z := Z) n).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hD, norm_mul, mul_pow, splitEq_symm_snd_self, splitEq_symm_update]
    rfl
  have step2 : ∀ q, ∑ t, ‖V q.1 e0 t‖ ^ 2 * B q (pt t) ≤ pm * ∑ x, B q x := by
    intro q
    rw [← Finset.sum_fiberwise Finset.univ pt, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have : ∑ t ∈ Finset.univ.filter (fun t => pt t = x), ‖V q.1 e0 t‖ ^ 2 * B q (pt t) =
        (∑ t ∈ Finset.univ.filter (fun t => pt t = x), ‖V q.1 e0 t‖ ^ 2) * B q x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
    rw [this]
    exact mul_le_mul_of_nonneg_right (hV q.1 x) (hB0 q x)
  have step3 : ∀ x, ∑ q, B q x ≤ ‖D x‖ ^ 2 := by
    intro x
    have hsum : ‖D x‖ ^ 2 = ∑ t, ∑ q, ∑ f,
        ‖D x ((splitEq (X := X) (Y := Y) (Z := Z) n).symm (t, q), f)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        ← (splitEq (X := X) (Y := Y) (Z := Z) n).symm.sum_comp, Fintype.sum_prod_type]
    rw [hsum]
    exact Finset.single_le_sum (f := fun t => ∑ q, ∑ f,
        ‖D x ((splitEq (X := X) (Y := Y) (Z := Z) n).symm (t, q), f)‖ ^ 2)
      (fun t _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.mem_univ default)
  calc ‖a - Pctl Y Z pt n a‖ ^ 2 = ∑ q, ∑ t, ‖V q.1 e0 t‖ ^ 2 * B q (pt t) := step1
    _ ≤ ∑ q, pm * ∑ x, B q x := Finset.sum_le_sum fun q _ => step2 q
    _ = pm * ∑ x, ∑ q, B q x := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ pm * ∑ x, ‖D x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => step3 x) hpm
    _ = pm * Nexp X Y Z S T ψ := rfl

end Fresh

end QROM
