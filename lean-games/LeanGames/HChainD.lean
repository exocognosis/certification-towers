import LeanGames.HChainD1

/-!
# `thm:hidden(b)`, `bad` is a forgery

`redB v`: the reduction `𝓑_v` against validator `v`'s key. It samples `β` and every other key
itself, runs `G₁` (which needs no vote), answers `v`'s signing queries with its own signing oracle
and every other one with the keys it holds, and outputs the first valid vote of `v` on `(h, B)` in
the adversary's hash queries. That vote is a forgery: the adversary's signing oracle refuses the
vote message, so `𝓑_v` never asked for it.

`hop_bad_le`: `Pr_{G₁}[bad] ≤ Σ_{v ∈ Q₀ ∪ Q₁} Adv^{EUF-CMA}(𝓑_v)`.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

variable {U S C M X PK SK : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C]

variable (sgn : SK → M → ProbComp S) (vf : PK → M → S → Bool) (mstar : M)

/-- Signing with a key vector. -/
def sgK (K : U → PK × SK) (u : U) (m : M) : ProbComp S := sgn (K u).2 m

/-- A valid vote of `u` on `(h, B)` under the key vector. -/
def okK (K : U → PK × SK) (u : U) (σ : S) : Bool := vf (K u).1 mstar σ

/-- The public keys. -/
def pkOf (K : U → PK × SK) : U → PK := fun u => (K u).1

/-- A logged valid vote of `v` on `(h, B)`. -/
def badV (pk : PK) (v : U) (log : List (TP U S C)) : Prop :=
  ∃ x ∈ log, ∃ i σ, x = TP.leaf i (some (v, σ)) ∧ vf pk mstar σ = true

variable [Inhabited S]

/-- The reduction's output: the first logged valid vote of `v`. -/
def findVote (pk : PK) (v : U) : List (TP U S C) → S
  | [] => default
  | .leaf _ (some (u, σ)) :: rest => if u = v ∧ vf pk mstar σ = true then σ else findVote pk v rest
  | _ :: rest => findVote pk v rest

lemma findVote_valid (pk : PK) (v : U) :
    ∀ log : List (TP U S C), badV vf mstar pk v log → vf pk mstar (findVote vf mstar pk v log) = true
  | [], ⟨x, hx, _⟩ => by simp at hx
  | x :: rest, h => by
    obtain ⟨y, hy, i, σ, rfl, hσ⟩ := h
    simp only [List.mem_cons] at hy
    cases x with
    | node a b =>
      rcases hy with h | h
      · cases h
      · exact findVote_valid pk v rest ⟨_, h, i, σ, rfl, hσ⟩
    | leaf j o =>
      cases o with
      | none =>
        rcases hy with h | h
        · cases h
        · exact findVote_valid pk v rest ⟨_, h, i, σ, rfl, hσ⟩
      | some p =>
        obtain ⟨u, τ⟩ := p
        simp only [findVote]
        split
        · rename_i h; exact h.2
        · rename_i hn
          rcases hy with h | h
          · cases h; exact absurd ⟨rfl, hσ⟩ hn
          · exact findVote_valid pk v rest ⟨_, h, i, σ, rfl, hσ⟩

/-- The reduction's oracles for the adversary: `v`'s signing through the EUF-CMA oracle, the rest
as in `G₁` with the keys it holds. -/
def bImpl (v : U) (K : U → PK × SK) :
    QueryImpl (aspec U S C M) (StateT (St U S C) (OracleComp (espec M S))) := fun t =>
  match t with
  | .sign u m => StateT.mk fun s =>
      if u = v ∧ m ≠ mstar then do
        let σ ← (liftM ((espec M S).query (Sum.inr m)) : OracleComp (espec M S) S)
        pure (some σ, s)
      else liftComp (((cImpl (sgK sgn K) mstar) (.sign u m)).run s) (espec M S)
  | t => StateT.mk fun s => liftComp (((cImpl (sgK sgn K) mstar) t).run s) (espec M S)

/-- Per step, the reduction's oracles answered by the EUF-CMA challenger are `G₁`'s oracles with
`v`'s key replaced by the challenger's. -/
lemma bImpl_proj (v : U) (K : U → PK × SK) (pk : PK) (sk : SK) (t : AIdx U S C M)
    (p : St U S C × List M) :
    Prod.map id Prod.fst <$> ((composeSt (bImpl sgn mstar v (Function.update K v (pk, (K v).2)))
        (eImpl sgn sk)) t).run p =
      ((cImpl (sgK sgn (Function.update K v (pk, sk))) mstar) t).run p.1 := by
  have hsg : ∀ u m, u ≠ v →
      sgK sgn (Function.update K v (pk, (K v).2)) u m = sgK sgn (Function.update K v (pk, sk)) u m :=
    fun u m h => by simp [sgK, Function.update_of_ne h]
  cases t with
  | coin n =>
    simp only [composeSt, bImpl, StateT.run_mk, eImpl_liftComp, Functor.map_map]
    simp [aImpl, Prod.map]
  | hash x =>
    simp only [composeSt, bImpl, StateT.run_mk, eImpl_liftComp, Functor.map_map]
    simp only [aImpl, StateT.run_mk]
    cases lk (vAll p.1) x <;> simp [Prod.map]
  | sign u m =>
    simp only [composeSt, bImpl, StateT.run_mk]
    split
    · rename_i h
      obtain ⟨rfl, hm⟩ := h
      rw [simulateQ_bind, StateT.run_bind, eImpl_sign]
      simp [aImpl, hm, sgK, Prod.map]
      rfl
    · rename_i h
      rw [eImpl_liftComp, Functor.map_map]
      simp only [aImpl, StateT.run_mk]
      by_cases hu : u = v
      · subst hu
        have hm : m = mstar := by by_contra hm; exact h ⟨rfl, hm⟩
        simp [hm, Prod.map]
      · rw [hsg u m hu]
        split <;> simp [Prod.map]

/-- The reduction never asks its signing oracle for the vote message. -/
lemma bImpl_log (v : U) (K : U → PK × SK) (sk : SK) {α : Type} (oa : OracleComp (aspec U S C M) α)
    (p : St U S C × List M) (hp : mstar ∉ p.2) :
    ∀ r ∈ support ((simulateQ (composeSt (bImpl sgn mstar v K) (eImpl sgn sk)) oa).run p),
      mstar ∉ r.2.2 := by
  refine forall_mem_support_simulateQ_run_of_bad _ (fun q : St U S C × List M => mstar ∉ q.2)
    (fun t q hq z hz => ?_) oa hp
  cases t with
  | coin n =>
    simp only [composeSt, bImpl, StateT.run_mk, eImpl_liftComp, Functor.map_map, support_map,
      Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact hq
  | hash x =>
    simp only [composeSt, bImpl, StateT.run_mk, eImpl_liftComp, Functor.map_map, support_map,
      Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact hq
  | sign u m =>
    simp only [composeSt, bImpl, StateT.run_mk] at hz
    split at hz
    · rename_i h
      rw [simulateQ_bind, StateT.run_bind, eImpl_sign] at hz
      simp [simulateQ_pure] at hz
      obtain ⟨σ, _, rfl⟩ := hz
      simp [hq, Ne.symm h.2]
    · rw [eImpl_liftComp, Functor.map_map] at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, _, rfl⟩ := hz; exact hq

/-- The reduction's run, through the EUF-CMA challenger, projects onto `G₁`'s run. -/
lemma composeSt_proj (v : U) (K : U → PK × SK) (pk : PK) (sk : SK) {α : Type}
    (oa : OracleComp (aspec U S C M) α) (p : St U S C × List M) :
    Prod.map id Prod.fst <$> (simulateQ (composeSt (bImpl sgn mstar v
        (Function.update K v (pk, (K v).2))) (eImpl sgn sk)) oa).run p =
      (simulateQ (cImpl (sgK sgn (Function.update K v (pk, sk))) mstar) oa).run p.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (bImpl_proj sgn mstar v K pk sk) oa p

end LeanGames.HChain
