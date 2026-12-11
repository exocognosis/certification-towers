import CertTowers.MinEntB
import CertTowers.Shift

/-!
# Lemma `lem:minent`: the NTT block structure and the embedding of the box into `ℤ_q`

The proof of `lem:minent`(b) uses two facts that `CertTowers.MinEntB.highbits_box_card` takes as
given: that the `ℤ_q`-kernel of `y ↦ A_I y` on `R_q^ℓ` has dimension `d_I = Σ_j dim ker Â_I[j]`
(the NTT makes `A_I` block-diagonal over the 256 slots), and that the integer box `(−γ₁, γ₁]^n`
embeds into `ℤ_q^n` (`2γ₁ < q`). This file proves both.

* `finrank_ker_eq_sum_slots`: for any field `F`, any `F`-algebra `R` and any ring isomorphism
  `φ : R ≃ ∏_{j<N} F` fixing scalars, and any matrix `A` over `R`, the `F`-dimension of the kernel of
  `y ↦ A y` is the sum over slots `j` of `dim ker Â[j]`, with `Â[j] = (φ(a_{ik})_j)`.
* `ntt`, `ntt_scalar`: for `q = 8380417` and `ζ = 1753` (`ζ^{256} = −1`, so `ζ` has order 512), the
  CRT/NTT ring isomorphism `ℤ_q[X]/(X^{256}+1) ≃ ℤ_q^{256}`, `p ↦ (p(ζ^{2j+1}))_j`
  (`ntt_apply_mk`); `X^{256}+1 = ∏_j (X − ζ^{2j+1})` is `prod_roots`.
* `ntt_kernel_dim`: **for every `A_I` over `R_q`, `dim_{ℤ_q} ker(y ↦ A_I y) = d_I`**, with the slots of
  `ntt`. FIPS 204's NTT lists the same 256 evaluation points `ζ^{2 brv(j) + 1}` in another order, so
  its `d_I` is the same sum.
* `finrank_ker_conj`: the kernel dimension does not depend on the coordinates (e.g. coefficient
  vectors), so `highbits_box_card` applies with `finrank ker = d_I`.
* `int_box_card`: **the count of `lem:minent`(b) over the integer box** `(−γ₁, γ₁]^n` when `2γ₁ ≤ q`.
* `unit_affine_injective`: the injectivity step of `lem:minent`(a): `y ↦ a y + c` is injective for
  a unit `a`.
-/

open Polynomial Module Finset

namespace CertTowers.AlgNTT

/-! ## Block structure: kernel dimension over the slots -/

section Block

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {N k l : ℕ}

/-- The `F`-linear map `y ↦ A y` on `R^l`. -/
def mulVecF (A : Matrix (Fin k) (Fin l) R) : (Fin l → R) →ₗ[F] (Fin k → R) :=
  (Matrix.mulVecLin A).restrictScalars F

/-- Slot `j` of `A`: the matrix `(φ(a_{ik})_j)` over `F`. -/
def slot (φ : R ≃+* (Fin N → F)) (A : Matrix (Fin k) (Fin l) R) (j : Fin N) :
    Matrix (Fin k) (Fin l) F :=
  A.map fun a => φ a j

/-- Slot coordinates `y ↦ (φ(y_i)_j)_{j,i}`, an `F`-linear isomorphism `R^l ≃ (F^l)^N`. -/
def coordEquiv (φ : R ≃+* (Fin N → F)) (hφ : ∀ c : F, φ (algebraMap F R c) = fun _ => c) (l : ℕ) :
    (Fin l → R) ≃ₗ[F] (Fin N → Fin l → F) where
  toFun y := fun j i => φ (y i) j
  invFun v := fun i => φ.symm fun j => v j i
  map_add' y y' := by funext j i; simp [map_add]
  map_smul' c y := by
    funext j i
    simp only [Pi.smul_apply, Algebra.smul_def, map_mul, hφ, Pi.mul_apply, RingHom.id_apply,
      Algebra.algebraMap_self]
  left_inv y := by funext i; simp
  right_inv v := by funext j i; simp

theorem finrank_ker_comp_equiv {V W V' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] [AddCommGroup V'] [Module F V'] (e : V' ≃ₗ[F] V) (L : V →ₗ[F] W) :
    finrank F (LinearMap.ker (L ∘ₗ e.toLinearMap)) = finrank F (LinearMap.ker L) := by
  rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- **The kernel dimension does not depend on coordinates**: `dim ker(e₂ ∘ L ∘ e₁) = dim ker L`. -/
theorem finrank_ker_conj {V W V' W' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']
    (e₁ : V' ≃ₗ[F] V) (e₂ : W ≃ₗ[F] W') (L : V →ₗ[F] W) :
    finrank F (LinearMap.ker (e₂.toLinearMap ∘ₗ L ∘ₗ e₁.toLinearMap)) =
      finrank F (LinearMap.ker L) := by
  rw [LinearEquiv.ker_comp, finrank_ker_comp_equiv]

/-- The kernel of a product map is the product of the kernels. -/
def kerPiEquiv {V W : Fin N → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module F (V j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module F (W j)] (f : ∀ j, V j →ₗ[F] W j) :
    LinearMap.ker (LinearMap.piMap f) ≃ₗ[F] ∀ j, LinearMap.ker (f j) where
  toFun x := fun j => ⟨x.1 j, by
    have h := x.2
    rw [LinearMap.mem_ker] at h ⊢
    exact congrFun h j⟩
  invFun y := ⟨fun j => (y j).1, by
    rw [LinearMap.mem_ker]
    funext j
    exact (LinearMap.mem_ker.1 (y j).2)⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := rfl
  right_inv y := rfl

/-- **`lem:minent`(b), the NTT block structure.** For a ring isomorphism `φ : R ≃ F^N` fixing
scalars, `dim_F ker(y ↦ A y) = Σ_j dim_F ker Â[j]`. -/
theorem finrank_ker_eq_sum_slots (φ : R ≃+* (Fin N → F))
    (hφ : ∀ c : F, φ (algebraMap F R c) = fun _ => c) (A : Matrix (Fin k) (Fin l) R) :
    finrank F (LinearMap.ker (mulVecF (F := F) A)) =
      ∑ j, finrank F (LinearMap.ker (slot φ A j).mulVecLin) := by
  set P : (Fin N → Fin l → F) →ₗ[F] (Fin N → Fin k → F) :=
    LinearMap.piMap fun j => (slot φ A j).mulVecLin
  have hcomm : (coordEquiv φ hφ k).toLinearMap ∘ₗ mulVecF (F := F) A =
      P ∘ₗ (coordEquiv φ hφ l).toLinearMap := by
    apply LinearMap.ext; intro y
    funext j i
    simp [P, mulVecF, coordEquiv, slot, Matrix.mulVec, dotProduct, map_sum, map_mul]
  have h1 : LinearMap.ker (mulVecF (F := F) A) = LinearMap.ker (P ∘ₗ (coordEquiv φ hφ l).toLinearMap) := by
    rw [← hcomm, LinearEquiv.ker_comp]
  rw [h1, finrank_ker_comp_equiv, (kerPiEquiv (F := F) fun j => (slot φ A j).mulVecLin).finrank_eq,
    Module.finrank_pi_fintype]

end Block

/-! ## The NTT of ML-DSA: `q = 8380417`, `ζ = 1753` -/

instance factPrime : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- `R_q = ℤ_q[X]/(X^{256}+1)`. -/
abbrev Rq := Polynomial (ZMod 8380417) ⧸ Ideal.span {(X ^ 256 + 1 : Polynomial (ZMod 8380417))}

/-- `ζ = 1753`, FIPS 204's primitive 512th root of unity mod `q`. -/
def ζ : ZMod 8380417 := 1753

theorem zeta_256 : ζ ^ 256 = -1 := by unfold ζ; decide +kernel

theorem orderOf_zeta : orderOf ζ = 512 := by
  have h1 : ¬ ζ ^ 2 ^ 8 = 1 := by
    rw [show (2 : ℕ) ^ 8 = 256 by norm_num, zeta_256]; decide
  have h2 : ζ ^ 2 ^ (8 + 1) = 1 := by
    rw [show (2 : ℕ) ^ (8 + 1) = 256 * 2 by norm_num, pow_mul, zeta_256]; norm_num
  have := orderOf_eq_prime_pow (p := 2) h1 h2
  rw [this]; norm_num

/-- The 256 evaluation points `ζ^{2j+1}`, the roots of `X^{256} + 1`. -/
def root (j : Fin 256) : ZMod 8380417 := ζ ^ (2 * j.val + 1)

theorem root_injective : Function.Injective root := by
  intro i j h
  have hi : 2 * i.val + 1 ∈ Set.Iio (orderOf ζ) := by
    rw [orderOf_zeta]; simp only [Set.mem_Iio]; omega
  have hj : 2 * j.val + 1 ∈ Set.Iio (orderOf ζ) := by
    rw [orderOf_zeta]; simp only [Set.mem_Iio]; omega
  have := pow_injOn_Iio_orderOf hi hj h
  exact Fin.ext (by omega)

theorem root_isRoot (j : Fin 256) : (X ^ 256 + 1 : Polynomial (ZMod 8380417)).IsRoot (root j) := by
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one, root]
  rw [← pow_mul, mul_comm, pow_mul, zeta_256, Odd.neg_one_pow ⟨j.val, rfl⟩]
  norm_num

/-- **`X^{256} + 1 = ∏_j (X − ζ^{2j+1})` over `ℤ_q`.** -/
theorem prod_roots : ∏ j : Fin 256, (X - C (root j)) = (X ^ 256 + 1 : Polynomial (ZMod 8380417)) := by
  have hdvd : ∏ j : Fin 256, (X - C (root j)) ∣ (X ^ 256 + 1 : Polynomial (ZMod 8380417)) := by
    apply Finset.prod_dvd_of_coprime
    · intro _ _ _ _ hij
      exact pairwise_coprime_X_sub_C root_injective hij
    · intro j _
      exact dvd_iff_isRoot.2 (root_isRoot j)
  have hmon : (∏ j : Fin 256, (X - C (root j))).Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hmon' : (X ^ 256 + 1 : Polynomial (ZMod 8380417)).Monic := by
    have := monic_X_pow_add_C (1 : ZMod 8380417) (n := 256) (by norm_num)
    simpa using this
  have hdeg : (X ^ 256 + 1 : Polynomial (ZMod 8380417)).natDegree ≤
      (∏ j : Fin 256, (X - C (root j))).natDegree := by
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    have : (X ^ 256 + C 1 : Polynomial (ZMod 8380417)).natDegree = 256 := natDegree_X_pow_add_C
    simp only [map_one] at this
    rw [this]; simp
  exact (eq_of_monic_of_dvd_of_natDegree_le hmon hmon' hdvd hdeg).symm

theorem ideal_eq : Ideal.span {(X ^ 256 + 1 : Polynomial (ZMod 8380417))} =
    ⨅ j : Fin 256, Ideal.span {X - C (root j)} := by
  rw [Ideal.iInf_span_singleton (fun i j hij => pairwise_coprime_X_sub_C root_injective hij),
    prod_roots]

theorem ideals_coprime :
    Pairwise (Function.onFun IsCoprime fun j : Fin 256 => Ideal.span {(X - C (root j) : Polynomial (ZMod 8380417))}) :=
  fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).2 (pairwise_coprime_X_sub_C root_injective hij)

/-- **The NTT** `R_q ≃ ℤ_q^{256}`, `p ↦ (p(ζ^{2j+1}))_j` (Chinese remainder theorem). -/
noncomputable def ntt : Rq ≃+* (Fin 256 → ZMod 8380417) :=
  (Ideal.quotEquivOfEq ideal_eq).trans ((Ideal.quotientInfRingEquivPiQuotient _ ideals_coprime).trans
    (RingEquiv.piCongrRight fun j => (quotientSpanXSubCAlgEquiv (root j)).toRingEquiv))

/-- The NTT evaluates at the 256 points: `ntt(p mod X^{256}+1)_j = p(ζ^{2j+1})`. -/
theorem ntt_apply_mk (p : Polynomial (ZMod 8380417)) (j : Fin 256) :
    ntt (Ideal.Quotient.mk _ p) j = p.eval (root j) := by
  have key : (Ideal.quotientInfRingEquivPiQuotient _ ideals_coprime) (Ideal.Quotient.mk _ p) =
      fun i => Ideal.Quotient.mk (Ideal.span {X - C (root i)}) p :=
    Ideal.quotientInfToPiQuotient_mk _ p
  simp only [ntt, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, key, RingEquiv.piCongrRight_apply,
    AlgEquiv.coe_ringEquiv, quotientSpanXSubCAlgEquiv_mk]

/-- The NTT fixes scalars, so it is `ℤ_q`-linear. -/
theorem ntt_scalar (c : ZMod 8380417) : ntt (algebraMap (ZMod 8380417) Rq c) = fun _ => c := by
  rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast]
  rfl

/-- **`lem:minent`(b), `d_I` is the kernel dimension.** For every `A_I` over `R_q` (`k` rows,
`ℓ` columns), the `ℤ_q`-kernel of `y ↦ A_I y` on `R_q^ℓ` has dimension
`d_I = Σ_{j<256} dim ker Â_I[j]`, with `Â_I[j]` the matrix of NTT slot `j`. -/
theorem ntt_kernel_dim {k l : ℕ} (A : Matrix (Fin k) (Fin l) Rq) :
    finrank (ZMod 8380417) (LinearMap.ker (mulVecF (F := ZMod 8380417) A)) =
      ∑ j, finrank (ZMod 8380417) (LinearMap.ker (slot ntt A j).mulVecLin) :=
  finrank_ker_eq_sum_slots ntt ntt_scalar A

/-! ## The embedding of the integer box into `ℤ_q` -/

/-- **`lem:minent`(b) over the integer box.** For `2γ₁ ≤ q` and any `ℤ_q`-linear `L` (the action of
`A_I` on coefficient vectors), the integer masks `y ∈ (−γ₁, γ₁]^n` whose image `L(y mod q)` has a
fixed coefficient-wise HighBits pattern number at most `(2γ₂+1)^m (2γ₁)^{dim ker L}`. -/
theorem int_box_card {q : ℕ} [Fact q.Prime] (γ₁ γ₂ : ℤ) (hγ₁ : 0 < γ₁) (hq : 2 * γ₁ ≤ q)
    (hγ : 0 < γ₂) {n m : ℕ} (L : (Fin n → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q)) (w : Fin m → ℤ) :
    ((CertTowers.Shift.boxB (n := n) γ₁).filter fun y : Fin n → ℤ =>
        ∀ j, CertTowers.MinEntropy.highBits (q : ℤ) γ₂ ((L fun i => (y i : ZMod q)) j).val = w j).card
      ≤ (2 * γ₂ + 1).toNat ^ m * (2 * γ₁).toNat ^ finrank (ZMod q) (LinearMap.ker L) := by
  classical
  set S : Fin n → Finset (ZMod q) := fun _ => (Ioc (-γ₁) γ₁).image (fun a : ℤ => (a : ZMod q))
  have hS : ∀ i, (S i).card ≤ (2 * γ₁).toNat := by
    intro i
    refine le_trans card_image_le ?_
    rw [Int.card_Ioc]; omega
  have hinj : Set.InjOn (fun a : ℤ => (a : ZMod q)) (Ioc (-γ₁) γ₁ : Set ℤ) := by
    intro a ha b hb hab
    simp only [coe_Ioc, Set.mem_Ioc] at ha hb
    have hd : (q : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 hab
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  refine le_trans ?_ (CertTowers.MinEntB.highbits_box_card γ₂ hγ L S (by omega) hS w)
  refine card_le_card_of_injOn (fun y i => (y i : ZMod q)) ?_ ?_
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq, CertTowers.Shift.boxB, Fintype.mem_piFinset] at hy
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    refine ⟨fun i => mem_image_of_mem _ (hy.1 i), hy.2⟩
  · intro y hy y' hy' h
    simp only [coe_filter, Set.mem_ofPred_eq, CertTowers.Shift.boxB, Fintype.mem_piFinset] at hy hy'
    funext i
    exact hinj (by simpa using hy.1 i) (by simpa using hy'.1 i) (congrFun h i)

/-- `lem:minent`(a), the injectivity step: `y ↦ a y + c` is injective for a unit `a`. -/
theorem unit_affine_injective {R : Type*} [Ring R] (a : Rˣ) (c : R) :
    Function.Injective fun y : R => (a : R) * y + c := by
  intro y y' h
  have : (a : R) * y = (a : R) * y' := by simpa using h
  simpa using congrArg (fun x => (↑a⁻¹ : R) * x) this

end CertTowers.AlgNTT
