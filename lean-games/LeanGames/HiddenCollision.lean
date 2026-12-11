import LeanGames.Reprogram
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# `thm:hidden(b)` (paper.tex), collision part: a standalone game lemma

The collision event of `thm:hidden(b)`'s proof: among all oracle evaluations of a lazily sampled
hash `H : P → C` (the verifier's `q_H` queries and the at most `4N` digests of the padded tree
the challenger computes, all counted as queries of one computation), two distinct inputs get
the same output. `collision_le`: with at most `n` evaluations this happens with probability at
most `n² / |C|`, i.e. `(q_H + 4N)² · 2^{-256}` for 256-bit digests.

The proof is an ε-perturbed identical-until-bad step: the game that raises a flag on a fresh
answer equal to an earlier one is compared with the game that never raises it; each fresh
answer collides with probability at most `n / |C|` while at most `n` entries are cached.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Hidden

variable (P C : Type)

/-- Queries: own coins and the hash. -/
inductive HIdx where
  | coin (n : ℕ)
  | hash (x : P)

/-- Answers. -/
def hspec : OracleSpec (HIdx P) := fun
  | .coin n => Fin (n + 1)
  | .hash _ => C

/-- Hash queries (evaluations of `H`, by the verifier or by the challenger). -/
def HIdx.isHash {P : Type} : HIdx P → Prop
  | .hash _ => True
  | _ => False

instance : DecidablePred (HIdx.isHash (P := P)) := fun t => by
  cases t <;> simp only [HIdx.isHash] <;> infer_instance

variable {P C} [DecidableEq P] [DecidableEq C] [SampleableType C] [Fintype C]

/-- The lazily sampled hash with a collision flag (`track = true`) or without (`track = false`). -/
def colImpl (track : Bool) : QueryImpl (hspec P C) (StateT (List (P × C) × Bool) ProbComp) :=
  fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .hash x => StateT.mk fun s =>
      match lk s.1 x with
      | some c => pure (c, s)
      | none => do
          let c ← $ᵗ C
          pure (c, ((x, c) :: s.1, s.2 || (track && s.1.any fun e => decide (e.2 = c))))

/-- The collision flag: raised exactly when a fresh answer equals an earlier cached answer. -/
def collided (s : List (P × C) × Bool) : Prop := s.2 = true

lemma colImpl_length (track : Bool) (t : HIdx P) (s : List (P × C) × Bool)
    (z) (hz : z ∈ support ((colImpl track t).run s)) :
    s.1.length ≤ z.2.1.length ∧ z.2.1.length ≤ s.1.length + (if t.isHash then 1 else 0) := by
  cases t with
  | coin n =>
    simp only [colImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz
    simp [HIdx.isHash]
  | hash x =>
    simp only [colImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [HIdx.isHash]
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨c, _, rfl⟩ := hz
      simp [HIdx.isHash]

lemma colImpl_flag_false (t : HIdx P) (s : List (P × C) × Bool) (hs : s.2 = false)
    (z) (hz : z ∈ support ((colImpl false t).run s)) : z.2.2 = false := by
  cases t with
  | coin n =>
    simp only [colImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz; exact hs
  | hash x =>
    simp only [colImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hs
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨c, _, rfl⟩ := hz
      simp [hs]

lemma queryBoundP_false {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) : oa.IsQueryBoundP (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl not_false, fun u => by simpa using ih u⟩

/-- **Collision bound (`thm:hidden(b)`, the collision event).** A computation making at most `n`
evaluations of the lazily sampled hash `H : P → C` makes two distinct inputs collide with
probability at most `n · (n / |C|)`.

Differs from the paper: this is only the collision event of the `G₁ → G₂` hop; the tree, the
vote leaves, the "guessed an unqueried digest" event, the `bad` event and its EUF-CMA reduction
are not modelled here. The challenger's at most `4N` digest computations must be counted among
the `n` evaluations (`n = q_H + 4N`). The bound `n²/|C|` is the plain union bound, not the
birthday `n(n-1)/(2|C|)`. -/
theorem collision_le {α : Type} (oa : OracleComp (hspec P C) α) {n : ℕ}
    (hn : oa.IsQueryBoundP HIdx.isHash n) :
    Pr{let z ← (simulateQ (colImpl true) oa).run ([], false)}[z.2.2 = true] ≤
      n * (n * (Fintype.card C : ℝ≥0∞)⁻¹) := by
  classical
  let : MeasurableSpace (α × List (P × C) × Bool) := ⊤
  have hle := prEvent_le_prEvent_add_measureETVDist
    ((simulateQ (colImpl true) oa).run ([], false)) ((simulateQ (colImpl false) oa).run ([], false))
    (fun z => z.2.2 = true) Measurable.of_discrete
  have h0 : Pr{let z ← (simulateQ (colImpl (P := P) (C := C) false) oa).run ([], false)}[
      z.2.2 = true] = 0 :=
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
      have := forall_mem_support_simulateQ_run_of_bad (colImpl false)
        (fun s : List (P × C) × Bool => s.2 = false)
        (fun t s hs z hz => colImpl_flag_false t s hs z hz) oa rfl z hz
      simp [this]
  rw [h0, zero_add] at hle
  refine hle.trans ?_
  have h := measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad
    (colImpl true) (colImpl false) (fun s => n < s.1.length) HIdx.isHash
    (ε := n * (Fintype.card C : ℝ≥0∞)⁻¹) ?_ ?_ ?_ oa hn ([], false)
  · have hb : Pr{let z ← (simulateQ (colImpl (P := P) (C := C) true) oa).run ([], false)}[
        n < z.2.1.length] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
        have := size_le_of_queryBound (colImpl true) (fun s => s.1.length) HIdx.isHash
          (fun _ => False) (fun t s z hz => by
            have := (colImpl_length true t s z hz).2
            simp only [ite_false, add_zero] at this ⊢
            exact this)
          oa hn (queryBoundP_false oa) ([], false) z hz
        simp at this; omega
    rwa [hb, add_zero] at h
  · intro t ht s hs
    cases t with
    | coin n => exact absurd ht (by simp [HIdx.isHash])
    | hash x =>
      let : MeasurableSpace ((hspec P C).Range (HIdx.hash x) × List (P × C) × Bool) := ⊤
      obtain ⟨l, f⟩ := s
      simp only [colImpl, StateT.run_mk]
      split
      · simp
      · refine (measureETVDist_bind_le_prEvent ($ᵗ C) _ _
          (fun c => l.any (fun e => decide (e.2 = c)) = true) ?_).trans ?_
        · intro c hc
          simp only [Bool.not_eq_true] at hc
          simp [hc]
        · simp only [List.any_eq_true, decide_eq_true_eq]
          refine (prEvent_exists_list_le ($ᵗ C) l (fun e c => e.2 = c)).trans ?_
          refine (list_sum_map_le l _ fun e _ =>
            (SampleableType.prEvent_uniformSample_eq_singleton' e.2).le).trans ?_
          simp only [not_lt] at hs
          exact mul_le_mul' (by exact_mod_cast hs) le_rfl
  · intro t ht s _
    cases t with
    | coin n => rfl
    | hash x => exact absurd trivial ht
  · intro t s hs z hz
    exact lt_of_lt_of_le hs (colImpl_length true t s z hz).1

end LeanGames.Hidden
