import LeanGames.QHybrid

/-!
# One-way to hiding for concrete oracles

Instances of `QAlg.o2h` on `EuclideanSpace ℂ M` with oracles that permute the computational
basis and guessing probabilities given by computational-basis measurements (`basisProb`).

* `o2h_basisPerm`, `o2h_fixedPerm`: the fixed-permutation O2H theorem. Two basis permutations
  `σ`, `σ'` of the whole register that agree outside a set `p` of basis labels give
  `|Pr[A^σ → 1] - Pr[A^{σ'} → 1]| ≤ 2 q √ε`, where `ε` is the probability that measuring a
  uniformly random one of the `q` query states (in the `σ`-run) in the computational basis gives
  a label in `p`. This is the form the paper's `thm:qrej` uses (`P_j(X, Y : st)` acting on the
  query and the game state, differing on labels whose `X` is a rejected point recorded in `st`).
* `o2h_xor`: the standard O2H for `|x, y, z⟩ ↦ |x, y + H x, z⟩` with `H`, `H'` differing on `S`.
* `o2h_jst`, `o2h_jst_avg`: JST21 Thm. 1 (Jaeger, Song, Tessaro, TCC 2021; = AHU19 Thm. 3 for
  arbitrary permutations and two oracles). The two oracles `(P₀, P₀')` vs `(P₁, P₁')` are one
  basis permutation of `X × X' × Bool × Z`, the `Bool` register selecting which oracle is queried
  (a classical schedule is the case where the unitaries set it classically). The guessing event
  is "the selected oracle's input is in `S` (for `P`) or `S'` (for `P'`)", as in JST21 Fig. 2,
  and is measured in the `b = 0` world `(P₀, P₀')`. `o2h_jst_avg` takes a finite distribution
  `D` over `(S, S', P₀, P₀', P₁, P₁', z)`, with `z` absorbed into the per-sample algorithm.

Differences from JST21/AHU19: finite registers, pure states, exactly `q` oracle steps
(for "at most `q`" queries use `o2h_basisPerm` with idle steps `σ i = σ' i = Equiv.refl _`,
`p i = fun _ => False`, which contribute `0` to the guessing sum by `basisProb_false`, as a
missing query does in JST21 Fig. 2), unitary algorithms with a binary projective final
measurement (general algorithms reduce to this by purification and deferred measurement),
finite distributions.

GHHM21 Thm. 1 (adaptive reprogramming, the `∑_r (√(q̂_r p_max) + ½ q̂_r p_max)` bound) is
formalized separately, on a superposition-oracle purification of the random oracle:
`LeanGames.QSuperOracle`, `LeanGames.QRepro` (`ReproAlg.ghhm_adaptive`, `ghhm_uniform`),
`LeanGames.QPurify` (`accProb_purify`, `ghhm_uniform_dist`). `LeanGames.QRejGhhm` connects it to
the games of `thm:qrej` / `cor:qbatch` (`qrej_G01`, `qbatch_G01`, `qrej_bound_full`,
`qbatch_bound_full`).
-/

set_option linter.unusedSectionVars false

namespace QROM

open scoped InnerProductSpace

section Perm

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The guessing event `False` has probability `0` (idle oracle steps). -/
theorem basisProb_false (v : EuclideanSpace ℂ M) : basisProb (fun _ : M => False) v = 0 := by
  simp [basisProb]

/-- **Hybrid lemma for basis-permutation oracles**: if `σ i` and `σ' i` agree outside `p i`, then
`‖ψ_q^σ - ψ_q^{σ'}‖ ≤ 2 ∑_{i<q} ‖Π_{p i} ψ_i^σ‖`. -/
theorem hybrid_basisPerm (A : QAlg (EuclideanSpace ℂ M)) (σ σ' : ℕ → M ≃ M)
    (p : ℕ → M → Prop) [∀ i, DecidablePred (p i)] (hσ : ∀ i m, ¬ p i m → σ i m = σ' i m)
    (q : ℕ) :
    ‖A.state (fun i => permU (σ i)) q - A.state (fun i => permU (σ' i)) q‖ ≤
      2 * ∑ i ∈ Finset.range q, ‖mask (p i) (A.state (fun i => permU (σ i)) i)‖ :=
  A.hybrid _ _ (fun i => mask (p i)) (fun i v => permU_agree _ _ _ (hσ i) v) q

/-- **O2H for basis-permutation oracles**, per-query version: at query `i` the oracles
`permU (σ i)` and `permU (σ' i)` agree outside the labels `p i`. The guessing probability is the
probability that, for a uniform `i < q`, measuring the `i`-th query state of the `σ`-run in the
computational basis gives a label in `p i`. -/
theorem o2h_basisPerm (A : QAlg (EuclideanSpace ℂ M)) (hA : ‖A.init‖ = 1)
    (σ σ' : ℕ → M ≃ M) (p : ℕ → M → Prop) [∀ i, DecidablePred (p i)]
    (hσ : ∀ i m, ¬ p i m → σ i m = σ' i m)
    (K : Submodule ℂ (EuclideanSpace ℂ M)) (q : ℕ) :
    |acceptProb K (A.state (fun i => permU (σ i)) q) -
        acceptProb K (A.state (fun i => permU (σ' i)) q)| ≤
      2 * q * Real.sqrt ((1 / q) * ∑ i ∈ Finset.range q,
        basisProb (p i) (A.state (fun i => permU (σ i)) i)) := by
  have h := A.o2h hA (fun i => permU (σ i)) (fun i => permU (σ' i)) (fun i => mask (p i))
    (fun i v => permU_agree _ _ _ (hσ i) v) K q
  simpa only [QAlg.guessProb, norm_mask_sq] using h

/-- **Fixed-permutation O2H** (JST21 Thm. 1, deterministic instance, single oracle): two fixed
basis permutations `σ`, `σ'` of the whole register agreeing outside `p`. -/
theorem o2h_fixedPerm (A : QAlg (EuclideanSpace ℂ M)) (hA : ‖A.init‖ = 1)
    (σ σ' : M ≃ M) (p : M → Prop) [DecidablePred p] (hσ : ∀ m, ¬ p m → σ m = σ' m)
    (K : Submodule ℂ (EuclideanSpace ℂ M)) (q : ℕ) :
    |acceptProb K (A.state (fun _ => permU σ) q) -
        acceptProb K (A.state (fun _ => permU σ') q)| ≤
      2 * q * Real.sqrt ((1 / q) * ∑ i ∈ Finset.range q,
        basisProb p (A.state (fun _ => permU σ) i)) :=
  o2h_basisPerm A hA (fun _ => σ) (fun _ => σ') (fun _ => p) (fun _ => hσ) K q

/-- The fixed-permutation O2H with the guessing game run in the `σ'`-world (the theorem's
symmetric form, used by the paper to measure in the `P₀` world). -/
theorem o2h_fixedPerm_symm (A : QAlg (EuclideanSpace ℂ M)) (hA : ‖A.init‖ = 1)
    (σ σ' : M ≃ M) (p : M → Prop) [DecidablePred p] (hσ : ∀ m, ¬ p m → σ m = σ' m)
    (K : Submodule ℂ (EuclideanSpace ℂ M)) (q : ℕ) :
    |acceptProb K (A.state (fun _ => permU σ) q) -
        acceptProb K (A.state (fun _ => permU σ') q)| ≤
      2 * q * Real.sqrt ((1 / q) * ∑ i ∈ Finset.range q,
        basisProb p (A.state (fun _ => permU σ') i)) := by
  rw [abs_sub_comm]
  exact o2h_fixedPerm A hA σ' σ p (fun m hm => (hσ m hm).symm) K q

end Perm

section Xor

variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Y]

/-- **Hybrid lemma** for XOR oracles: if `H` and `H'` agree outside `S`, then
`‖ψ_q^H - ψ_q^{H'}‖ ≤ 2 ∑_{i<q} ‖Π_S ψ_i^H‖`, with `Π_S` the projector onto queries whose input
is in `S`. -/
theorem hybrid_xor (A : QAlg (EuclideanSpace ℂ (X × Y × Z))) (H H' : X → Y) (S : Set X)
    [DecidablePred (· ∈ S)] (hH : ∀ x, x ∉ S → H x = H' x) (q : ℕ) :
    ‖A.state (fun _ => xorOracle H) q - A.state (fun _ => xorOracle H') q‖ ≤
      2 * ∑ i ∈ Finset.range q,
        ‖mask (fun m : X × Y × Z => m.1 ∈ S) (A.state (fun _ => xorOracle H) i)‖ :=
  A.hybrid _ _ (fun _ => mask (fun m : X × Y × Z => m.1 ∈ S))
    (fun _ v => xorOracle_agree H H' S hH v) q

/-- **Standard O2H** for the oracle `|x, y, z⟩ ↦ |x, y + H x, z⟩`: if `H` and `H'` agree outside
`S`, then `|Pr[A^H → 1] - Pr[A^{H'} → 1]| ≤ 2 q √ε`, where `ε` is the probability that measuring
the input register of a uniformly random query of `A^H` gives an element of `S`. -/
theorem o2h_xor (A : QAlg (EuclideanSpace ℂ (X × Y × Z))) (hA : ‖A.init‖ = 1)
    (H H' : X → Y) (S : Set X) [DecidablePred (· ∈ S)] (hH : ∀ x, x ∉ S → H x = H' x)
    (K : Submodule ℂ (EuclideanSpace ℂ (X × Y × Z))) (q : ℕ) :
    |acceptProb K (A.state (fun _ => xorOracle H) q) -
        acceptProb K (A.state (fun _ => xorOracle H') q)| ≤
      2 * q * Real.sqrt ((1 / q) * ∑ i ∈ Finset.range q,
        basisProb (fun m : X × Y × Z => m.1 ∈ S) (A.state (fun _ => xorOracle H) i)) :=
  o2h_fixedPerm A hA (xorEquiv H) (xorEquiv H') (fun m => m.1 ∈ S)
    (fun m hm => by simp [xorEquiv, hH _ hm]) K q

end Xor

section JST

variable {X X' Z : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype Z] [DecidableEq Z]

/-- The two-oracle basis permutation of JST21: on `|x, x', b, z⟩` it applies `P` to `x` when
`b = true` and `P'` to `x'` when `b = false`. -/
def jstEquiv (P : Equiv.Perm X) (P' : Equiv.Perm X') :
    X × X' × Bool × Z ≃ X × X' × Bool × Z where
  toFun m := if m.2.2.1 then (P m.1, m.2.1, m.2.2) else (m.1, P' m.2.1, m.2.2)
  invFun m := if m.2.2.1 then (P.symm m.1, m.2.1, m.2.2) else (m.1, P'.symm m.2.1, m.2.2)
  left_inv m := by
    rcases m with ⟨x, x', b, z⟩
    cases b <;> simp
  right_inv m := by
    rcases m with ⟨x, x', b, z⟩
    cases b <;> simp

theorem jstOracle_single_true (P : Equiv.Perm X) (P' : Equiv.Perm X') (x : X) (x' : X') (z : Z) :
    permU (jstEquiv P P') (EuclideanSpace.single (x, x', true, z) (1 : ℂ)) =
      EuclideanSpace.single (P x, x', true, z) (1 : ℂ) := by
  rw [permU_single]; rfl

theorem jstOracle_single_false (P : Equiv.Perm X) (P' : Equiv.Perm X') (x : X) (x' : X')
    (z : Z) :
    permU (jstEquiv P P') (EuclideanSpace.single (x, x', false, z) (1 : ℂ)) =
      EuclideanSpace.single (x, P' x', false, z) (1 : ℂ) := by
  rw [permU_single]; rfl

/-- The guessing event of JST21 Fig. 2 on a query label: the query goes to `P` with input in
`S`, or to `P'` with input in `S'`. -/
def jstPred (S : Set X) (S' : Set X') (m : X × X' × Bool × Z) : Prop :=
  (m.2.2.1 = true ∧ m.1 ∈ S) ∨ (m.2.2.1 = false ∧ m.2.1 ∈ S')

instance jstPred.decidable (S : Set X) (S' : Set X') [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ S')] : DecidablePred (jstPred (Z := Z) S S') :=
  fun m => by unfold jstPred; infer_instance

theorem jstEquiv_agree (P₀ P₁ : Equiv.Perm X) (P₀' P₁' : Equiv.Perm X') (S : Set X)
    (S' : Set X') (hP : ∀ x, x ∉ S → P₀ x = P₁ x) (hP' : ∀ x, x ∉ S' → P₀' x = P₁' x)
    (m : X × X' × Bool × Z) (hm : ¬ jstPred S S' m) :
    jstEquiv P₀ P₀' m = jstEquiv P₁ P₁' m := by
  rcases m with ⟨x, x', b, z⟩
  cases b
  · have : x' ∉ S' := fun h => hm (Or.inr ⟨rfl, h⟩)
    simp [jstEquiv, hP' _ this]
  · have : x ∉ S := fun h => hm (Or.inl ⟨rfl, h⟩)
    simp [jstEquiv, hP _ this]

/-- **JST21 Thm. 1, fixed instance.** `(P₀, P₀')` and `(P₁, P₁')` with `P₀ = P₁` outside `S` and
`P₀' = P₁'` outside `S'` (a valid instance). Then the distinguishing advantage is at most
`2 q √Adv^guess`, with `Adv^guess` the probability that halting `A^{P₀, P₀'}` at a uniformly
random query and measuring it finds a `P`-query in `S` or a `P'`-query in `S'`. -/
theorem o2h_jst (A : QAlg (EuclideanSpace ℂ (X × X' × Bool × Z))) (hA : ‖A.init‖ = 1)
    (P₀ P₁ : Equiv.Perm X) (P₀' P₁' : Equiv.Perm X') (S : Set X) (S' : Set X')
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S')]
    (hP : ∀ x, x ∉ S → P₀ x = P₁ x) (hP' : ∀ x, x ∉ S' → P₀' x = P₁' x)
    (K : Submodule ℂ (EuclideanSpace ℂ (X × X' × Bool × Z))) (q : ℕ) :
    |acceptProb K (A.state (fun _ => permU (jstEquiv P₀ P₀')) q) -
        acceptProb K (A.state (fun _ => permU (jstEquiv P₁ P₁')) q)| ≤
      2 * q * Real.sqrt ((1 / q) * ∑ i ∈ Finset.range q,
        basisProb (jstPred S S') (A.state (fun _ => permU (jstEquiv P₀ P₀')) i)) :=
  o2h_fixedPerm A hA _ _ (jstPred S S') (jstEquiv_agree P₀ P₁ P₀' P₁' S S' hP hP') K q

/-- **JST21 Thm. 1** for a finite distribution `D`: samples `j ∈ t` with probabilities `w j`,
each a valid instance `(S j, S' j, P₀ j, P₀' j, P₁ j, P₁' j)` together with the algorithm `A j`
run on the auxiliary input `z` of that sample. Then
`|Pr[G^dist_{D,1}] - Pr[G^dist_{D,0}]| ≤ 2 q √Adv^guess_D`. -/
theorem o2h_jst_avg {J : Type*} (t : Finset J) (w : J → ℝ) (hw : ∀ j ∈ t, 0 ≤ w j)
    (hw1 : ∑ j ∈ t, w j = 1) (A : J → QAlg (EuclideanSpace ℂ (X × X' × Bool × Z)))
    (hA : ∀ j, ‖(A j).init‖ = 1)
    (P₀ P₁ : J → Equiv.Perm X) (P₀' P₁' : J → Equiv.Perm X') (S : J → Set X) (S' : J → Set X')
    [∀ j, DecidablePred (· ∈ S j)] [∀ j, DecidablePred (· ∈ S' j)]
    (hP : ∀ j x, x ∉ S j → P₀ j x = P₁ j x) (hP' : ∀ j x, x ∉ S' j → P₀' j x = P₁' j x)
    (K : Submodule ℂ (EuclideanSpace ℂ (X × X' × Bool × Z))) (q : ℕ) :
    |∑ j ∈ t, w j * (acceptProb K ((A j).state (fun _ => permU (jstEquiv (P₀ j) (P₀' j))) q) -
        acceptProb K ((A j).state (fun _ => permU (jstEquiv (P₁ j) (P₁' j))) q))| ≤
      2 * q * Real.sqrt (∑ j ∈ t, w j * ((1 / q) * ∑ i ∈ Finset.range q,
        basisProb (jstPred (S j) (S' j))
          ((A j).state (fun _ => permU (jstEquiv (P₀ j) (P₀' j))) i))) := by
  have h := o2h_avg t w hw hw1 A hA (fun j _ => permU (jstEquiv (P₀ j) (P₀' j)))
    (fun j _ => permU (jstEquiv (P₁ j) (P₁' j))) (fun j _ => mask (jstPred (S j) (S' j)))
    (fun j _ v => permU_agree _ _ _ (jstEquiv_agree _ _ _ _ _ _ (hP j) (hP' j)) v)
    (fun _ => K) q
  simpa only [QAlg.guessProb, norm_mask_sq] using h

end JST

end QROM
