import LeanGames.Tools

/-!
# Adaptive reprogramming of a classical random oracle

The generic core of the classical-ROM hops. A lazy random oracle `H : P → C` is kept as an
association list. The adversary may also ask for a reprogramming with a parameter `θ`: the game
draws `s ← D θ`, whose point `pt s` has min-entropy (`Pr[pt s = x] ≤ ε` for every `x`), and

* in the *unprogrammed* world answers `c = H(pt s)` (lazily);
* in the *programmed* world draws `c` uniformly and programs `H(pt s) := c`, overwriting.

Either way it returns `(c, aux s c)`; `aux` may reveal anything about `s`, the point included,
since the point is drawn after the adversary's view so far. With at most `q` hash queries and
at most `k` reprogramming queries the two worlds are within `k (q + k) ε` in total variation
(`reprogram_tv_le`).
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames

/-- Lookup in an association list: the most recent entry for `x`. -/
def lk {P C : Type} [DecidableEq P] (l : List (P × C)) (x : P) : Option C :=
  (l.find? fun e => decide (e.1 = x)).map Prod.snd

lemma exists_of_lk_ne_none {P C : Type} [DecidableEq P] {l : List (P × C)} {x : P}
    (h : lk l x ≠ none) : ∃ e ∈ l, e.1 = x := by
  unfold lk at h
  cases hf : l.find? (fun e => decide (e.1 = x)) with
  | none => simp [hf] at h
  | some e =>
    refine ⟨e, List.mem_of_find?_eq_some hf, ?_⟩
    simpa using List.find?_some hf

@[simp] lemma lk_cons_self {P C : Type} [DecidableEq P] (l : List (P × C)) (x : P) (c : C) :
    lk ((x, c) :: l) x = some c := by
  simp [lk]

/-- Probability that a fresh draw lands on a point already in a list is at most the list's
length times the min-entropy bound. -/
lemma prEvent_lk_ne_none_le {S P C : Type} [DecidableEq P] (D : ProbComp S) (pt : S → P)
    {ε : ℝ≥0∞} (hD : ∀ x, Pr{let s ← D}[pt s = x] ≤ ε) (l : List (P × C)) :
    Pr{let s ← D}[lk l (pt s) ≠ none] ≤ l.length * ε := by
  calc Pr{let s ← D}[lk l (pt s) ≠ none]
      ≤ Pr{let s ← D}[∃ e ∈ l, pt s = e.1] :=
        prEvent_mono _ _ _ fun s hs => by
          obtain ⟨e, he, hx⟩ := exists_of_lk_ne_none hs
          exact ⟨e, he, hx.symm⟩
    _ ≤ (l.map fun e => Pr{let s ← D}[pt s = e.1]).sum := prEvent_exists_list_le D l _
    _ ≤ l.length * ε := list_sum_map_le l _ fun e _ => hD e.1

section Game

variable (P Θ C X : Type)

/-- Queries of the reprogramming game: adversary coins, hash queries, reprogramming. -/
inductive RIdx where
  | coin (n : ℕ)
  | hash (x : P)
  | reprog (θ : Θ)

/-- Answers: a uniform `Fin (n+1)`, a hash value, a value and an auxiliary leak. -/
def rspec : OracleSpec (RIdx P Θ) := fun
  | .coin n => Fin (n + 1)
  | .hash _ => C
  | .reprog _ => C × X

variable {P Θ C X} [DecidableEq P] [SampleableType C] {S : Type}

/-- The value used at point `x`: the oracle's own (lazily) or, when programming, a fresh one. -/
def chal (prog : Bool) (l : List (P × C)) (x : P) : ProbComp C :=
  if prog then $ᵗ C else
    match lk l x with
    | some c => pure c
    | none => $ᵗ C

/-- The two worlds: `prog = false` reads `H(pt s)`, `prog = true` programs it with a fresh value. -/
def rImpl (D : Θ → ProbComp S) (pt : S → P) (aux : S → C → X) (prog : Bool) :
    QueryImpl (rspec P Θ C X) (StateT (List (P × C)) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun l => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, l)
  | .hash x => StateT.mk fun l =>
      match lk l x with
      | some c => pure (c, l)
      | none => do
          let c ← $ᵗ C
          pure (c, (x, c) :: l)
  | .reprog θ => StateT.mk fun l => do
      let s ← D θ
      let c ← chal prog l (pt s)
      pure ((c, aux s c), (pt s, c) :: l)

/-- Queries counted as hash queries. -/
def RIdx.isHash : RIdx P Θ → Prop
  | .hash _ => True
  | _ => False

/-- Queries counted as reprogramming queries. -/
def RIdx.isReprog : RIdx P Θ → Prop
  | .reprog _ => True
  | _ => False

instance : DecidablePred (RIdx.isHash (P := P) (Θ := Θ)) := fun t => by
  cases t <;> simp only [RIdx.isHash] <;> infer_instance

instance : DecidablePred (RIdx.isReprog (P := P) (Θ := Θ)) := fun t => by
  cases t <;> simp only [RIdx.isReprog] <;> infer_instance

variable (D : Θ → ProbComp S) (pt : S → P) (aux : S → C → X)

lemma rImpl_length_le (prog : Bool) (t : RIdx P Θ) (l : List (P × C))
    (z) (hz : z ∈ support ((rImpl D pt aux prog t).run l)) :
    z.2.length ≤ l.length + (if t.isHash then 1 else 0) + (if t.isReprog then 1 else 0) := by
  cases t with
  | coin n =>
    simp only [rImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz
    simp [RIdx.isHash, RIdx.isReprog]
  | hash x =>
    simp only [rImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [RIdx.isHash, RIdx.isReprog]
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨c, _, rfl⟩ := hz
      simp [RIdx.isHash, RIdx.isReprog]
  | reprog θ =>
    simp only [rImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨s, _, c, _, rfl⟩ := hz
    simp [RIdx.isHash, RIdx.isReprog]

lemma rImpl_length_mono (prog : Bool) (t : RIdx P Θ) (l : List (P × C))
    (z) (hz : z ∈ support ((rImpl D pt aux prog t).run l)) : l.length ≤ z.2.length := by
  cases t with
  | coin n =>
    simp only [rImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz
    simp
  | hash x =>
    simp only [rImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨c, _, rfl⟩ := hz
      simp
  | reprog θ =>
    simp only [rImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨s, _, c, _, rfl⟩ := hz
    simp

/-- **Adaptive reprogramming (generic core of `thm:rej`'s first hop).** For an adversary making
at most `q` hash queries and at most `k` reprogramming queries, each of whose points has
`Pr[pt s = x] ≤ ε`, the unprogrammed and programmed worlds started from the empty oracle are
within `k (q + k) ε` in total variation.

Modelling choices: the points (not the values) have min-entropy and the programmed values are
uniform on `C`, as in the paper's `G₀ → G₁` hop; `aux` may reveal the point and anything else
about the draw; the oracle is a lazily sampled association list; the adversary is adaptive and
has its own coins. -/
theorem reprogram_tv_le {α : Type} [MeasurableSpace α] {ε : ℝ≥0∞}
    (hD : ∀ θ x, Pr{let s ← D θ}[pt s = x] ≤ ε)
    (oa : OracleComp (rspec P Θ C X) α) {q k : ℕ}
    (hq : oa.IsQueryBoundP RIdx.isHash q) (hk : oa.IsQueryBoundP RIdx.isReprog k) :
    measureETVDist ((simulateQ (rImpl D pt aux false) oa).run' [])
      ((simulateQ (rImpl D pt aux true) oa).run' []) ≤ k * ((q + k) * ε) := by
  have h := measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad
    (rImpl D pt aux false) (rImpl D pt aux true) (fun l => q + k < l.length) RIdx.isReprog
    (ε := (q + k) * ε) ?_ ?_ ?_ oa hk []
  · have h0 : Pr{let z ← (simulateQ (rImpl D pt aux false) oa).run []}[q + k < z.2.length] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
        have := size_le_of_queryBound (rImpl D pt aux false) List.length RIdx.isHash
          RIdx.isReprog (rImpl_length_le D pt aux false) oa hq hk [] z hz
        simp only [List.length_nil, zero_add] at this
        omega
    rwa [h0, add_zero] at h
  · intro t ht l hl
    cases t with
    | coin n => exact absurd ht (by simp [RIdx.isReprog])
    | hash x => exact absurd ht (by simp [RIdx.isReprog])
    | reprog θ =>
      let : MeasurableSpace ((rspec P Θ C X).Range (RIdx.reprog θ) × List (P × C)) := ⊤
      simp only [rImpl, StateT.run_mk]
      refine (measureETVDist_bind_le_prEvent (D θ) _ _ (fun s => lk l (pt s) ≠ none) ?_).trans ?_
      · intro s hs
        simp only [ne_eq, not_not] at hs
        simp [chal, hs]
      · refine (prEvent_lk_ne_none_le (D θ) pt (hD θ) l).trans ?_
        gcongr
        exact_mod_cast not_lt.1 hl
  · intro t ht l _
    cases t with
    | coin n => rfl
    | hash x => rfl
    | reprog θ => exact absurd trivial ht
  · intro t l hl z hz
    exact lt_of_lt_of_le hl (rImpl_length_mono D pt aux false t l z hz)

end Game

end LeanGames
