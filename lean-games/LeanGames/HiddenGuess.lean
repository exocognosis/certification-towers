import LeanGames.HiddenBirthday

/-!
# `thm:hidden(b)`: the guess event, a ghost-style lemma over the tree's hidden preimages

Abstract tree. A certification query `certify θ` returns the root `R`. In the game after the root
is replaced by a uniform string (`G₂`), the digests above the vote leaves are uniform and never
revealed. Every hidden node `j < D` has preimage `g θ j u w`, where `u` is a fresh uniform digest
of one of its hidden children (distinct nodes use distinct children) and `w` collects the
node's other inputs (public data, the other hidden digests); `g θ j · w` is injective, i.e. the
preimage contains that child digest. The verifier *guesses* when one of its hash queries equals
a hidden preimage.

`guess_le`: a verifier making at most `q` hash queries and at most `A` certification queries
guesses with probability at most `A · q · D / |C|`; with one certificate, `q D / |C|`, the
paper's `q_H · D · 2^{-256}`. It is an instance of the ghost lemma: hidden preimages are ghost
values, and each hits a fixed query with probability at most `1/|C|`.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Hidden

variable (P C Θ : Type)

/-- Queries of the guess game: coins, hash, certification. -/
inductive GIdx where
  | coin (n : ℕ)
  | hash (x : P)
  | certify (θ : Θ)

/-- Answers: coins, hash values, the root. -/
def gspec : OracleSpec (GIdx P Θ) := fun
  | .coin n => Fin (n + 1)
  | .hash _ => C
  | .certify _ => C

/-- Hash queries. -/
def GIdx.isHash {P Θ : Type} : GIdx P Θ → Prop
  | .hash _ => True
  | _ => False

/-- Certification queries. -/
def GIdx.isCertify {P Θ : Type} : GIdx P Θ → Prop
  | .certify _ => True
  | _ => False

instance : DecidablePred (GIdx.isHash (P := P) (Θ := Θ)) := fun t => by
  cases t <;> simp only [GIdx.isHash] <;> infer_instance

instance : DecidablePred (GIdx.isCertify (P := P) (Θ := Θ)) := fun t => by
  cases t <;> simp only [GIdx.isCertify] <;> infer_instance

variable {P C Θ} [DecidableEq P] [SampleableType C] [Fintype C] {Wt : Type}
variable (wd : Θ → ProbComp Wt) (g : Θ → ℕ → C → Wt → P) (D : ℕ)

/-- The hidden preimages of nodes `j < k`, each with a fresh uniform child digest. -/
def genHidden (θ : Θ) (w : Wt) : ℕ → ProbComp (List P)
  | 0 => pure []
  | k + 1 => do
      let u ← $ᵗ C
      let rest ← genHidden θ w k
      pure (g θ k u w :: rest)

/-- The visible step of the guess game: lazy hash on the visible cache; a certification returns
a uniform root and hides the tree's preimages as one ghost value. -/
def gstep : (t : GIdx P Θ) → List (P × C) → ProbComp ((gspec P C Θ).Range t × List (P × C) ×
    Option (List P))
  | .coin n, l => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, l, none)
  | .hash x, l =>
      match lk l x with
      | some c => pure (c, l, none)
      | none => do
          let c ← $ᵗ C
          pure (c, (x, c) :: l, none)
  | .certify θ, l => do
      let R ← $ᵗ C
      let w ← wd θ
      let xs ← genHidden g θ w D
      pure (R, l, some xs)

/-- A hash query guesses a hidden preimage. -/
def gprobe : GIdx P Θ → List P → Bool
  | .hash x => fun xs => xs.any fun y => decide (y = x)
  | _ => fun _ => false

lemma prEvent_genHidden_mem_le (hinj : ∀ θ j w, Function.Injective fun u => g θ j u w)
    (θ : Θ) (w : Wt) (x : P) (k : ℕ) :
    Pr{let xs ← genHidden g θ w k}[x ∈ xs] ≤ k * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  induction k with
  | zero => simp [genHidden]
  | succ k ih =>
    classical
    simp only [genHidden]
    rw [prEvent_bind_eq_tsum]
    have hu : ∀ u, Pr{let xs ← (genHidden g θ w k >>= fun rest => pure (g θ k u w :: rest))}[
        x ∈ xs] ≤ (if g θ k u w = x then 1 else 0) + Pr{let xs ← genHidden g θ w k}[x ∈ xs] := by
      intro u
      rw [LeanGames.Rej.prEvent_bind_pure']
      refine (prEvent_mono _ _ _ fun rest h => (List.mem_cons.1 h).imp_left Eq.symm).trans
        ((prEvent_or_le _ _ _).trans (add_le_add ?_ le_rfl))
      split_ifs with hx
      · exact prEvent_le_one _
      · rw [prEvent_eq_zero_of_forall_not]; exact fun _ h => hx h
    have hsing : Pr{let u ← ($ᵗ C)}[g θ k u w = x] ≤ (Fintype.card C : ℝ≥0∞)⁻¹ := by
      by_cases hx : ∃ u₀, g θ k u₀ w = x
      · obtain ⟨u₀, hu₀⟩ := hx
        refine le_of_eq ?_
        calc Pr{let u ← ($ᵗ C)}[g θ k u w = x] = Pr{let u ← ($ᵗ C)}[u = u₀] :=
              prEvent_congr _ _ _ fun u => ⟨fun h => hinj θ k w (h.trans hu₀.symm),
                fun h => h ▸ hu₀⟩
          _ = _ := SampleableType.prEvent_uniformSample_eq_singleton u₀
      · rw [prEvent_eq_zero_of_forall_not]
        · exact zero_le
        · exact fun u hu => hx ⟨u, hu⟩
    calc ∑' u, Pr{let z ← ($ᵗ C)}[z = u] *
          Pr{let xs ← (genHidden g θ w k >>= fun rest => pure (g θ k u w :: rest))}[x ∈ xs]
        ≤ ∑' u, (Pr{let z ← ($ᵗ C)}[z = u] * (if g θ k u w = x then 1 else 0) +
            Pr{let z ← ($ᵗ C)}[z = u] * Pr{let xs ← genHidden g θ w k}[x ∈ xs]) :=
          tsum_le_tsum fun u => by rw [← mul_add]; exact mul_le_mul' le_rfl (hu u)
      _ = Pr{let u ← ($ᵗ C)}[g θ k u w = x] * 1 + Pr{let xs ← genHidden g θ w k}[x ∈ xs] := by
          rw [tsum_add, LeanGames.Batch.tsum_mul_ite_const, ENNReal.tsum_mul_right,
            tsum_prEvent_eq_one, one_mul]
      _ ≤ (Fintype.card C : ℝ≥0∞)⁻¹ + k * (Fintype.card C : ℝ≥0∞)⁻¹ :=
          add_le_add (by rw [mul_one]; exact hsing) ih
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by push_cast; ring

lemma gstep_spread (hinj : ∀ θ j w, Function.Injective fun u => g θ j u w)
    (t : GIdx P Θ) (v : List (P × C)) (u : (gspec P C Θ).Range t) (v' : List (P × C))
    (t₀ : GIdx P Θ) :
    Pr{let z ← gstep wd g D t v}[z.1 = u ∧ z.2.1 = v' ∧
        ∃ gs, z.2.2 = some gs ∧ gprobe t₀ gs = true] ≤
      (D * (Fintype.card C : ℝ≥0∞)⁻¹) * Pr{let z ← gstep wd g D t v}[z.1 = u ∧ z.2.1 = v'] := by
  classical
  have hzero : (∀ z ∈ support (gstep wd g D t v), z.2.2 = none) →
      Pr{let z ← gstep wd g D t v}[z.1 = u ∧ z.2.1 = v' ∧
        ∃ gs, z.2.2 = some gs ∧ gprobe t₀ gs = true] = 0 := fun hn =>
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨_, _, gs, hg, _⟩ => by
      rw [hn z hz] at hg; exact absurd hg (by simp)
  cases t with
  | coin n =>
    rw [hzero (fun z hz => by
      simp only [gstep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨i, _, rfl⟩ := hz; rfl)]
    exact zero_le
  | hash x =>
    rw [hzero (fun z hz => by
      simp only [gstep] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨c, _, rfl⟩ := hz; rfl)]
    exact zero_le
  | certify θ =>
    cases t₀ with
    | hash x =>
      simp only [gstep, gprobe]
      rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun R => ?_
      rw [mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      by_cases hc : R = u ∧ v = v'
      · rw [prEvent_bind_eq_tsum]
        calc _ ≤ ∑' w, Pr{let z ← wd θ}[z = w] * (D * (Fintype.card C : ℝ≥0∞)⁻¹) := by
                refine tsum_le_tsum fun w => mul_le_mul' le_rfl ?_
                rw [LeanGames.Rej.prEvent_bind_pure']
                refine (prEvent_mono _ _ _ fun xs hx => ?_).trans
                  (prEvent_genHidden_mem_le g hinj θ w x D)
                obtain ⟨_, _, gs, hgs, hp⟩ := hx
                simp only [Option.some.injEq] at hgs
                subst hgs
                simpa [List.any_eq_true] using hp
          _ = D * (Fintype.card C : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
          _ = _ := by
              rw [prEvent_eq_one_of_forall_mem_support, mul_one]
              intro z hz
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
              obtain ⟨w, _, xs, _, rfl⟩ := hz
              exact hc
      · rw [prEvent_eq_zero_of_forall_mem_support]
        · exact zero_le
        · intro z hz ⟨h1, h2, _⟩
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨w, _, xs, _, rfl⟩ := hz
          exact hc ⟨h1, h2⟩
    | _ =>
      rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · rintro z ⟨_, _, gs, _, hp⟩
        simp [gprobe] at hp

/-- **Guess event (`thm:hidden(b)`).** A verifier with at most `q` hash queries and at most `A`
certification queries makes a hash query equal to a hidden preimage of the tree with probability
at most `A · q · D / |C|`.

Scope: this is the guess event in the uniform-digest world (`G₂` with the hidden digests kept as
ghosts). Only hash queries made after the certificate are counted; a query made earlier that
equals a hidden preimage, and the transfer from `G₁` (hidden digests are random-oracle values
at hidden preimages) to independent uniform digests, belong to the `G₁ → G₂` hop, formalized
as `hop_G1_G2` in `LeanGames/HChainA.lean`. The root's preimage must be one of the `D` hidden nodes, and `wd θ` must be drawn
independently of each node's own fresh child digest (as `genHidden` does). -/
theorem guess_le (hinj : ∀ θ j w, Function.Injective fun u => g θ j u w)
    {α : Type} (oa : OracleComp (gspec P C Θ) α) {q A : ℕ}
    (hq : oa.IsQueryBoundP GIdx.isHash q) (hA : oa.IsQueryBoundP GIdx.isCertify A) :
    Pr{let z ← (simulateQ (ghostImpl (gstep wd g D) gprobe) oa).run ([], [], false)}[
      z.2.2.2 = true] ≤ (A * q : ℝ≥0∞) * (D * (Fintype.card C : ℝ≥0∞)⁻¹) :=
  prEvent_ghost_flag_le (gstep wd g D) gprobe GIdx.isHash GIdx.isCertify
    (fun t ht gs => by cases t with
      | hash x => exact absurd trivial ht
      | _ => rfl)
    (fun t ht v z hz => by
      cases t with
      | coin n =>
        simp only [gstep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨i, _, rfl⟩ := hz; rfl
      | hash x =>
        simp only [gstep] at hz
        split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨c, _, rfl⟩ := hz; rfl
      | certify θ => exact absurd trivial ht)
    (gstep_spread wd g D hinj) oa hq hA []

end LeanGames.Hidden
