import LeanGames.HChainCert

/-!
# `thm:hidden(b)`, hop `G₁ → G₂`: certification and adversary phases

* `certF`: certification on the flagged state, with the real (`realNodeF`) or ghost
  (`ghostNodeF`) node rule. `certF_real_proj`: the real one is `G₁`'s certification.
  `tv_certF_le`: the two are within the pre-certificate-hit probability.
* `realF`/`idealF`: the adversary's oracles after the certificate, reading the whole table or the
  table without the ghost entries; both raise the flag on a query at a ghost preimage (a *guess*).
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

variable {U S C M X : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C] [Inhabited C]

/-! ### State bookkeeping of the public phase -/

omit [Inhabited C] in
lemma hEval_state (x : TP U S C) (s : St U S C) : ∀ z ∈ support (hEval x s),
    z.2 = { s with main := z.2.main } ∧ z.2.main.length ≤ s.main.length + 1 := by
  intro z hz
  simp only [hEval] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; simp

omit [Inhabited C] in
lemma pubDig_state : ∀ (k i : ℕ) (s : St U S C), ∀ z ∈ support (pubDig k i s),
    z.2 = { s with main := z.2.main } ∧ z.2.main.length ≤ s.main.length + (2 ^ (k + 1) - 1) := by
  intro k
  induction k with
  | zero => intro i s z hz; simpa [pubDig] using hEval_state _ s z hz
  | succ k ih =>
    intro i s z hz
    simp only [pubDig, mem_support_bind_iff] at hz
    obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := hz
    obtain ⟨e₁, l₁⟩ := ih _ _ z₁ hz₁
    obtain ⟨e₂, l₂⟩ := ih _ _ z₂ hz₂
    obtain ⟨e₃, l₃⟩ := hEval_state _ _ z hz
    refine ⟨by rw [e₃, e₂, e₁], ?_⟩
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (k + 1)]
    omega

omit [Inhabited C] in
lemma pubPhase_state (l : ℕ → Option U) : ∀ (k i : ℕ) (s : St U S C),
    ∀ z ∈ support (pubPhase l k i s),
      z.2 = { s with main := z.2.main } ∧ z.2.main.length ≤ s.main.length + np l k i := by
  intro k
  induction k with
  | zero =>
    intro i s z hz
    simp only [pubPhase] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp
    · rename_i hh
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨z₁, hz₁, rfl⟩ := hz
      simpa [np, hh] using pubDig_state 0 i s z₁ hz₁
  | succ k ih =>
    intro i s z hz
    simp only [pubPhase] at hz
    split at hz
    · rename_i hh
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz
      obtain ⟨e₁, l₁⟩ := ih _ _ z₁ hz₁
      obtain ⟨e₂, l₂⟩ := ih _ _ z₂ hz₂
      refine ⟨by rw [e₂, e₁], ?_⟩
      simp only [np, hh, ite_true]
      omega
    · rename_i hh
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨z₁, hz₁, rfl⟩ := hz
      obtain ⟨e₁, l₁⟩ := pubDig_state _ _ s z₁ hz₁
      refine ⟨e₁, ?_⟩
      simp only [np, hh]
      rw [show 2 ^ (k + 1 + 1) - 1 = 2 ^ (k + 2) - 1 from rfl] at l₁
      exact l₁

/-! ### Certification on the flagged state -/

variable (l : ℕ → Option U) (k₀ : ℕ) (certX : C → ProbComp X)

/-- Certification with vote leaves uniform, the node rule `nd` and a flag. -/
def certF (nd : TP U S C → St U S C × Bool → ProbComp (C × (St U S C × Bool)))
    (s : St U S C) : ProbComp (X × (St U S C × Bool)) := do
  let z ← pubPhase l k₀ 0 s
  let w ← hidP l (ptOf z.1) (liftLf unifLeaf) nd k₀ 0 (z.2, false)
  let x ← certX w.1
  pure (x, w.2)

omit [DecidableEq M] in
/-- The real flagged certification is `G₁`'s. -/
lemma certF_real_proj (s : St U S C) :
    (fun r => (r.1, r.2.1)) <$> certF l k₀ certX realNodeF s =
      certify l k₀ unifLeaf realNode certX s := by
  simp only [certF, certify, map_bind, map_pure]
  refine bind_congr fun z => ?_
  rw [← hidP_realNodeF_proj l (ptOf z.1) unifLeaf k₀ 0 (z.2, false)]
  simp

omit [DecidableEq M] in
lemma agree_certF (s : St U S C) :
    Agree (certF l k₀ certX realNodeF s) (certF l k₀ certX ghostNodeF s)
      (fun r => r.2.2 = true) := by
  refine (Agree.refl (pubPhase l k₀ 0 s) (fun _ => False)).bind
    (fun z _ => (agree_hidP l (ptOf z.1) unifLeaf k₀ 0 (z.2, false) (by simp)).bind
      (fun w _ => Agree.refl _ _) ?_ ?_) (fun _ h => h.elim) (fun _ h => h.elim)
  all_goals
    intro w hw r hr
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact hw

/-- **The certification step of `G₁ → G₂`.** The real and ghost certifications are within the
pre-certificate-hit probability. -/
lemma tv_certF_le (s : St U S C) :
    let : MeasurableSpace (X × (St U S C × Bool)) := ⊤
    measureETVDist (certF l k₀ certX realNodeF s) (certF l k₀ certX ghostNodeF s) ≤
      Pr{let r ← certF l k₀ certX ghostNodeF s}[r.2.2 = true] := by
  intro
  rw [(agree_certF l k₀ certX s).prEvent_bad_eq]
  exact (agree_certF l k₀ certX s).tv_le

omit [DecidableEq M] in
/-- **Pre-certificate hits.** With `L` table entries before certification, the ghost
certification raises the flag with probability at most `(H·(L + P) + C(H, 2)) / |C|`. -/
lemma prehit_certF_le [Fintype C] (hroot : hidden l k₀ 0 = true) (s : St U S C) :
    Pr{let r ← certF l k₀ certX ghostNodeF s}[r.2.2 = true] ≤
      ((nh l k₀ 0 * ((vNoLv s).length + np l k₀ 0) + (nh l k₀ 0).choose 2 : ℕ) : ℝ≥0∞) *
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
  simp only [certF]
  refine prEvent_bind_le_const (pubPhase l k₀ 0 s) _ _ _ fun z hz => ?_
  obtain ⟨e, hl⟩ := pubPhase_state l k₀ 0 s z hz
  have hL : (vNoLv z.2).length ≤ (vNoLv s).length + np l k₀ 0 := by
    rw [e]; simp only [vNoLv, List.length_append]; omega
  refine (prEvent_bind_le_add (hidP l (ptOf z.1) (liftLf unifLeaf) ghostNodeF k₀ 0 (z.2, false))
    _ _ (fun w => w.2.2 = true) 0 fun w _ hw => ?_).trans ?_
  · refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun r hr h => hw ?_)
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr; exact h
  · rw [add_zero]
    refine ((prehit_PQ l (ptOf z.1) k₀ 0 (z.2, false) hroot rfl).1).trans ?_
    gcongr

end LeanGames.HChain
