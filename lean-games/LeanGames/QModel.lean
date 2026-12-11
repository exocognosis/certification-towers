import Mathlib

/-!
# A finite-dimensional model of quantum oracle algorithms

A minimal model of quantum query algorithms, built on Mathlib alone, for the QROM steps of the
paper (`thm:qrej`, `cor:qbatch` in `sec-minent.tex`).

* States are vectors of a complex inner product space `E`; in the concrete layer
  `E = EuclideanSpace ℂ M` for a finite basis-label type `M` (for example `X × Y × Z`).
* A `q`-query algorithm `A : QAlg E` is an initial vector and unitaries `U 0, U 1, …`
  (linear isometric equivalences `E ≃ₗᵢ[ℂ] E`). Run against oracles `O 0, O 1, …` it computes
  `ψ_0 = U 0 init`, `ψ_{n+1} = U (n+1) (O n ψ_n)`; `ψ_i` for `i < q` is the state at the `i`-th
  query and `ψ_q` is the final state, measured by a projective measurement (see `QHybrid`).
  Allowing a different oracle at each step covers fixed query schedules over several oracles.
* `permU σ` is the unitary permuting the computational basis by `σ : M ≃ M`. The standard
  XOR oracle `|x,y,z⟩ ↦ |x, y + H x, z⟩` (`xorOracle`) and the in-place permutation oracle
  `|x,w⟩ ↦ |P x, w⟩` (`permOracle`) are instances.
* `mask p` is the orthogonal projector onto the basis states satisfying `p`; its squared norm is
  the probability that a computational-basis measurement lands in `p` (`norm_mask_sq`).

Differences from the sources' model: finite dimensions, pure states, exactly `q` oracle steps
(an algorithm making fewer queries is modelled with idle steps where both oracles are the
identity and the projector is `0`, so they add nothing to the guessing probability, matching
JST21 Fig. 2 where a missing `i`-th query makes the guess fail), and no classical computation beyond
unitaries (classical side computation, mixed states and intermediate measurements are absorbed by
purification and deferred measurement into the work register).
-/

set_option linter.unusedSectionVars false

namespace QROM

open scoped InnerProductSpace

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A quantum oracle algorithm on the state space `E`: an initial state and the unitaries
`U 0, U 1, …` applied between oracle calls. A `q`-query algorithm uses `U 0, …, U q`. -/
structure QAlg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The initial state. -/
  init : E
  /-- The unitary applied before the first query (`U 0`) and after the `n`-th query
  (`U (n + 1)`). -/
  U : ℕ → E ≃ₗᵢ[ℂ] E

namespace QAlg

/-- `A.state O n`: the state after `U n`, that is, the state on which query `n` is made when
`n < q`, and the final state when `n = q`. Query `n` is answered by the oracle `O n`. -/
def state (A : QAlg E) (O : ℕ → E ≃ₗᵢ[ℂ] E) : ℕ → E
  | 0 => A.U 0 A.init
  | n + 1 => A.U (n + 1) (O n (A.state O n))

@[simp] theorem state_zero (A : QAlg E) (O : ℕ → E ≃ₗᵢ[ℂ] E) :
    A.state O 0 = A.U 0 A.init := rfl

@[simp] theorem state_succ (A : QAlg E) (O : ℕ → E ≃ₗᵢ[ℂ] E) (n : ℕ) :
    A.state O (n + 1) = A.U (n + 1) (O n (A.state O n)) := rfl

/-- Unitaries and oracles preserve the norm, so every state has the norm of the initial state;
a unit initial state gives unit states throughout. -/
theorem norm_state (A : QAlg E) (O : ℕ → E ≃ₗᵢ[ℂ] E) (n : ℕ) :
    ‖A.state O n‖ = ‖A.init‖ := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

end QAlg

end Abstract

section Concrete

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The unitary permuting the computational basis of `EuclideanSpace ℂ M` by `σ`:
`|m⟩ ↦ |σ m⟩`. -/
noncomputable def permU (σ : M ≃ M) : EuclideanSpace ℂ M ≃ₗᵢ[ℂ] EuclideanSpace ℂ M :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ

theorem permU_apply (σ : M ≃ M) (v : EuclideanSpace ℂ M) (m : M) :
    permU σ v m = v (σ.symm m) := rfl

/-- `permU σ` sends the basis state `|m⟩` to `|σ m⟩`. -/
theorem permU_single (σ : M ≃ M) (m : M) (c : ℂ) :
    permU σ (EuclideanSpace.single m c) = EuclideanSpace.single (σ m) c :=
  EuclideanSpace.piLpCongrLeft_single σ m c

/-- `permU σ` is unitary as an operator: it lies in the unitary group of
`EuclideanSpace ℂ M →L[ℂ] EuclideanSpace ℂ M`. -/
theorem permU_mem_unitary (σ : M ≃ M) :
    (permU σ : EuclideanSpace ℂ M →L[ℂ] EuclideanSpace ℂ M) ∈
      unitary (EuclideanSpace ℂ M →L[ℂ] EuclideanSpace ℂ M) :=
  (Unitary.linearIsometryEquiv.symm (permU σ)).property

/-- The projector onto the basis states satisfying `p`: it keeps the amplitudes of the
labels in `p` and zeroes the rest. -/
noncomputable def mask (p : M → Prop) [DecidablePred p] :
    EuclideanSpace ℂ M →ₗ[ℂ] EuclideanSpace ℂ M where
  toFun v := WithLp.toLp 2 (fun m => if p m then v m else 0)
  map_add' v w := by
    ext m
    by_cases h : p m <;> simp [h]
  map_smul' c v := by
    ext m
    by_cases h : p m <;> simp [h]

theorem mask_apply (p : M → Prop) [DecidablePred p] (v : EuclideanSpace ℂ M) (m : M) :
    mask p v m = if p m then v m else 0 := rfl

/-- `mask p` is idempotent. -/
theorem mask_mask (p : M → Prop) [DecidablePred p] (v : EuclideanSpace ℂ M) :
    mask p (mask p v) = mask p v := by
  ext m
  by_cases h : p m <;> simp [mask_apply, h]

/-- `mask p` is self-adjoint. With `mask_mask` it is an orthogonal projector. -/
theorem mask_isSymmetric (p : M → Prop) [DecidablePred p] : (mask p).IsSymmetric := by
  intro v w
  simp only [PiLp.inner_apply, mask_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : p m <;> simp [h]

/-- The probability that measuring `v` in the computational basis gives a label in `p`. -/
noncomputable def basisProb (p : M → Prop) [DecidablePred p] (v : EuclideanSpace ℂ M) : ℝ :=
  ∑ m, if p m then ‖v m‖ ^ 2 else 0

/-- The squared norm of the projected state is the basis-measurement probability of `p`. -/
theorem norm_mask_sq (p : M → Prop) [DecidablePred p] (v : EuclideanSpace ℂ M) :
    ‖mask p v‖ ^ 2 = basisProb p v := by
  rw [EuclideanSpace.norm_sq_eq, basisProb]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : p m <;> simp [mask_apply, h]

/-- Two basis permutations that agree outside `p` act identically on every vector with no
amplitude in `p`: `permU σ (v - Π_p v) = permU σ' (v - Π_p v)`. This is the hypothesis of the
hybrid lemma. -/
theorem permU_agree (σ σ' : M ≃ M) (p : M → Prop) [DecidablePred p]
    (h : ∀ m, ¬ p m → σ m = σ' m) (v : EuclideanSpace ℂ M) :
    permU σ (v - mask p v) = permU σ' (v - mask p v) := by
  ext m
  simp only [permU_apply, PiLp.sub_apply, mask_apply]
  by_cases h1 : p (σ.symm m) <;> by_cases h2 : p (σ'.symm m)
  · simp [h1, h2]
  · exfalso
    have e : σ.symm m = σ'.symm m := (Equiv.symm_apply_eq σ).2 (by rw [h _ h2]; simp)
    exact h2 (e ▸ h1)
  · exfalso
    have e : σ'.symm m = σ.symm m := (Equiv.symm_apply_eq σ').2 (by rw [← h _ h1]; simp)
    exact h1 (e ▸ h2)
  · have e : σ.symm m = σ'.symm m := (Equiv.symm_apply_eq σ).2 (by rw [h _ h2]; simp)
    simp [h2, e]

end Concrete

section Oracles

variable {X Y Z W : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- The basis permutation `(x, y, z) ↦ (x, y + H x, z)`. -/
def xorEquiv [AddCommGroup Y] (H : X → Y) : X × Y × Z ≃ X × Y × Z where
  toFun m := (m.1, m.2.1 + H m.1, m.2.2)
  invFun m := (m.1, m.2.1 - H m.1, m.2.2)
  left_inv m := by simp
  right_inv m := by simp

/-- The standard oracle for `H : X → Y` on input, output and work registers:
`|x, y, z⟩ ↦ |x, y + H x, z⟩` (`y ⊕ H x` when `Y` is a group of bit strings). -/
noncomputable def xorOracle [AddCommGroup Y] (H : X → Y) :
    EuclideanSpace ℂ (X × Y × Z) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (X × Y × Z) :=
  permU (xorEquiv H)

theorem xorOracle_single [AddCommGroup Y] (H : X → Y) (x : X) (y : Y) (z : Z) :
    xorOracle H (EuclideanSpace.single (x, y, z) (1 : ℂ)) =
      EuclideanSpace.single (x, y + H x, z) (1 : ℂ) :=
  permU_single _ _ _

/-- The oracle `|x, y, z⟩ ↦ |x, y + H x, z⟩` is unitary. -/
theorem xorOracle_mem_unitary [AddCommGroup Y] (H : X → Y) :
    (xorOracle (Z := Z) H : EuclideanSpace ℂ (X × Y × Z) →L[ℂ] EuclideanSpace ℂ (X × Y × Z)) ∈
      unitary (EuclideanSpace ℂ (X × Y × Z) →L[ℂ] EuclideanSpace ℂ (X × Y × Z)) :=
  permU_mem_unitary _

/-- XOR oracles of functions agreeing outside `S` agree on vectors with no query in `S`. -/
theorem xorOracle_agree [AddCommGroup Y] (H H' : X → Y) (S : Set X) [DecidablePred (· ∈ S)]
    (hH : ∀ x, x ∉ S → H x = H' x) (v : EuclideanSpace ℂ (X × Y × Z)) :
    xorOracle H (v - mask (fun m : X × Y × Z => m.1 ∈ S) v) =
      xorOracle H' (v - mask (fun m : X × Y × Z => m.1 ∈ S) v) :=
  permU_agree _ _ _ (fun m hm => by simp [xorEquiv, hH _ hm]) v

/-- The in-place permutation oracle `|x, w⟩ ↦ |P x, w⟩`. -/
noncomputable def permOracle (P : Equiv.Perm X) :
    EuclideanSpace ℂ (X × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (X × W) :=
  permU (P.prodCongr (Equiv.refl W))

theorem permOracle_single (P : Equiv.Perm X) (x : X) (w : W) :
    permOracle P (EuclideanSpace.single (x, w) (1 : ℂ)) =
      EuclideanSpace.single (P x, w) (1 : ℂ) :=
  permU_single _ _ _

/-- The permutation oracle is unitary. -/
theorem permOracle_mem_unitary (P : Equiv.Perm X) :
    (permOracle (W := W) P : EuclideanSpace ℂ (X × W) →L[ℂ] EuclideanSpace ℂ (X × W)) ∈
      unitary (EuclideanSpace ℂ (X × W) →L[ℂ] EuclideanSpace ℂ (X × W)) :=
  permU_mem_unitary _

end Oracles

end QROM
