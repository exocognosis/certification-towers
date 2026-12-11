import LeanGames.CompH5

/-!
# `thm:comp`, hop `H₆` (ML-DSA), per key

* `simEuf`: the EUF game of ML-DSA from the point where signing is simulated: a key from `kgen`,
  the adversary gets `(A, t)`, the random oracle and `Sim_batch(A, t)` (which programs the oracle
  at accepted attempts), and wins with `(m, σ)` if no attempt on `m` was ever charged and the
  oracle's table holds `c̃` at the point `w'` recomputed from `σ`. The challenger checks both on its
  own state.
* `redB`: the reduction for key `j`: it samples every other key itself and runs the composition
  adversary `wrap` for key `j` with the challenge public key (and a dummy secret, never used).
* `wrap_secret`: in `H₄'` the composition adversary for key `j` does not depend on key `j`'s
  secret (shares of `0`, ideal check, no ghost).
* `forge_wins`: on every run, a forgery under key `j` is a win of the challenger.
* `hop_H6`: `Pr_{H₅,j}[forgery under key j] ≤ Adv(redB j)`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-! ## The freshness invariant -/

/-- Every message with a charged attempt under key `j`'s simulator was launched (logged). -/
def FreshInv (j : Fin Q) (s : CSt Q Msg W C Z Sec Vld) (r : RState Msg W C (ℕ × Z)) : Prop :=
  ∀ m, r.ctr m ≠ 0 → (j, m) ∈ s.log

lemma logT_sub (k : Fin Q) (u : Rej.Idx Msg W) (l : List (Fin Q × Msg)) : ∀ e ∈ l, e ∈ logT k u l := by
  intro e he; cases u <;> simp [logT, he]

/-- The game's steps only extend the log. -/
lemma impl_log (md : Mode) (keys : Fin Q → Key AM Tv Sec) (t) (s : CSt Q Msg W C Z Sec Vld)
    (z) (hz : z ∈ support ((impl P md keys t).run s)) : ∀ e ∈ s.log, e ∈ z.2.log := by
  cases t with
  | coin n =>
    rw [impl_coin] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact fun e h => h
  | sig k u =>
    rw [impl_sig] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact logT_sub k u s.log
  | corrupt v =>
    rw [impl_corrupt] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact fun e h => h
  | pub k =>
    rw [impl_pub] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact fun e h => h
  | fresh k m =>
    rw [impl_fresh] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact fun e h => h
  | custody k =>
    rw [impl_custody] at hz
    unfold custRun at hz
    by_cases hT : s.nT < P.LT
    · simp only [hT, ↓reduceIte, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨d, _, rfl⟩ := hz; exact fun e h => h
    · simp only [hT, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact fun e h => h
  | reshare k Δ =>
    rw [impl_reshare] at hz
    unfold reshRun at hz
    by_cases hT : s.nC < P.LC
    · simp only [hT, ↓reduceIte, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨d, _, rfl⟩ := hz; exact fun e h => h
    · simp only [hT, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact fun e h => h

/-- The simulator charges a counter only on a launch of that message. -/
lemma sim_ctr (pk : AM × Tv) (u : Rej.Idx Msg W) (r : RState Msg W C (ℕ × Z))
    (y) (hy : y ∈ support ((simOf P pk u).run r)) :
    ∀ m, y.2.ctr m ≠ 0 → r.ctr m ≠ 0 ∨ u = .launch m := by
  intro m hm
  cases u with
  | coin n =>
    simp only [simOf, bsimImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy; exact Or.inl hm
  | hash μ w =>
    simp only [simOf, bsimImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy; exact Or.inl hm
  | launch μ =>
    simp only [simOf, bsimImpl, StateT.run_mk] at hy
    split_ifs at hy
    · simp only [support_map, Set.mem_image] at hy
      obtain ⟨_, _, rfl⟩ := hy
      by_cases hμ : m = μ
      · subst hμ; exact Or.inr rfl
      · left; simpa [addS, Function.update_of_ne hμ] using hm
    · simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact Or.inl hm
  | reveal =>
    simp only [simOf, bsimImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact Or.inl hm

lemma simOf_coin (pk : AM × Tv) (n : ℕ) (s : RState Msg W C (ℕ × Z)) :
    (simOf P pk (.coin n)).run s = (do let i ← $ᵗ Fin (n + 1); pure (i, s)) := rfl

variable (md : Mode)

/-- One composed step of the routed game against key `j`'s simulator keeps the invariant. -/
lemma comp_inv (j : Fin Q) (keys : Fin Q → Key AM Tv Sec) (pk : AM × Tv)
    (t : AQ Q Msg W Sec Vld) (s : CSt Q Msg W C Z Sec Vld) (r : RState Msg W C (ℕ × Z))
    (h : FreshInv j s r)
    (y) (hy : y ∈ support ((HChain.composeSt (rimpl P md j keys) (simOf P pk) t).run (s, r))) :
    FreshInv j y.2.1 y.2.2 := by
  rw [composeSt_run] at hy
  by_cases hsig : ∃ u, t = .sig j u
  · obtain ⟨u, rfl⟩ := hsig
    rw [rimpl_sig_self] at hy
    simp only [simulateQ_map, StateT.run_map, run_simulateQ_query, support_map, Set.mem_image,
      Functor.map_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    intro m hm
    rcases sim_ctr P pk u r x hx m hm with h' | h'
    · exact logT_sub j u s.log _ (h m h')
    · subst h'; simp [logT]
  · rw [rimpl_other P md j keys t fun u h => hsig ⟨u, h⟩,
      run_liftC _ (simOf_coin P pk)] at hy
    simp only [Functor.map_map, support_map, Set.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact fun m hm => impl_log P md keys t s x hx _ (h m hm)

lemma mem_support_run_query_bind {ι σ β : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec (StateT σ ProbComp)) (t : ι) (f : spec.Range t → OracleComp spec β)
    (p : σ) (z : β × σ) :
    z ∈ support ((simulateQ H (liftM (OracleSpec.query (spec := spec) t) >>= f)).run p) ↔
      ∃ x ∈ support ((H t).run p), z ∈ support ((simulateQ H (f x.1)).run x.2) := by
  simp [simulateQ_bind, StateT.run_bind]

lemma run_simulateQ_liftM {ι σ : Type} {spec : OracleSpec ι}
    (H : QueryImpl spec (StateT σ ProbComp)) (t : ι) (p : σ) :
    (simulateQ H (liftM (OracleSpec.query (spec := spec) t))).run p = (H t).run p := by
  simp

lemma comp_other (j : Fin Q) (keys : Fin Q → Key AM Tv Sec) (pk : AM × Tv)
    (t : AQ Q Msg W Sec Vld) (ht : ∀ u, t ≠ .sig j u) (s : CSt Q Msg W C Z Sec Vld)
    (r : RState Msg W C (ℕ × Z)) :
    (HChain.composeSt (rimpl P md j keys) (simOf P pk) t).run (s, r) =
      (fun x => (x.1, (x.2, r))) <$> (impl P md keys t).run s := by
  rw [composeSt_run, rimpl_other P md j keys t ht, run_liftC _ (simOf_coin P pk), Functor.map_map]

lemma comp_sig (j : Fin Q) (keys : Fin Q → Key AM Tv Sec) (pk : AM × Tv) (u : Rej.Idx Msg W)
    (s : CSt Q Msg W C Z Sec Vld) (r : RState Msg W C (ℕ × Z)) :
    (HChain.composeSt (rimpl P md j keys) (simOf P pk) (.sig j u)).run (s, r) =
      (fun x => (x.1, ({ s with log := logT j u s.log }, x.2))) <$> (simOf P pk u).run r := by
  rw [composeSt_run, rimpl_sig_self]
  simp only [simulateQ_map, StateT.run_map, run_simulateQ_query, Functor.map_map]

/-- **A forgery under key `j` wins the challenge (`thm:comp`, `H₆`).** On every run of the
composition adversary for key `j` against `Sim_batch(A_j, t_j)`, a forgery claimed under key `j`
is on a message with no charged attempt, and the challenger's oracle table holds the claimed `c̃`
at the recomputed point. This is `hemb` (`prop:keybias`) for this model, on the challenger's own
state.

Differences from the paper: freshness is "no charged attempt on `m` under the key" (requests the
functionality refused do not count, which only helps the reduction). -/
theorem forge_wins (j : Fin Q) (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    ∀ y ∈ support ((simulateQ (simOf P (keys j).1) (wrap P md j keys adv)).run rInit),
      y.1.2.2.2 = true → y.1.1 = j →
        y.2.ctr y.1.2.1 = 0 ∧
        y.2.cache y.1.2.1 (P.verPt (keys j).1 y.1.2.1 y.1.2.2.1).1 =
          some (P.verPt (keys j).1 y.1.2.1 y.1.2.2.1).2 := by
  intro y hy hf hj
  unfold wrap at hy
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, HChain.run_simulateQ_compose] at hy
  simp only [Functor.map_map, support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  unfold advF at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have hinv := simulateQ_run_preserves_inv_of_query
    (HChain.composeSt (rimpl P md j keys) (simOf P (keys j).1)) (fun p => FreshInv j p.1 p.2)
    (fun t p hp y hy => comp_inv P md j keys (keys j).1 t p.1 p.2 hp y hy) adv
    (CSt.init, rInit) (fun m hm => absurd rfl hm) w hw
  obtain ⟨x, ⟨s, r⟩⟩ := w
  simp only [aq] at hz
  obtain ⟨p1, hp1, p2, hp2, hz⟩ := hz
  rw [run_simulateQ_liftM] at hp1 hp2
  obtain ⟨p3, hp3, hz⟩ := (mem_support_run_query_bind _
    (AQ.sig x.1 (.hash x.2.1 (P.verPt p1.1 x.2.1 x.2.2).1)) _ _ _).1 hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  dsimp only at hj hf ⊢
  subst hj
  rw [comp_other P md x.1 keys _ _ (fun u h => by cases h), impl_pub] at hp1
  simp only [map_pure, support_pure, Set.mem_singleton_iff] at hp1
  subst hp1
  rw [comp_other P md x.1 keys _ _ (fun u h => by cases h), impl_fresh] at hp2
  simp only [map_pure, support_pure, Set.mem_singleton_iff] at hp2
  subst hp2
  rw [comp_sig] at hp3
  simp only [support_map, Set.mem_image] at hp3
  obtain ⟨c, hc, rfl⟩ := hp3
  simp only [simOf, bsimImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hc
  obtain ⟨c', -, rfl⟩ := hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hf.1 (hinv _ h)
  · simp [upd, hf.2]

/-! ## The reduction -/

/-- In `H₄'` the game's oracles other than key `j`'s signer read key `j`'s public key only. -/
lemma impl5_secret (j : Fin Q) (keys keys' : Fin Q → Key AM Tv Sec)
    (h1 : ∀ k, (keys k).1 = (keys' k).1) (h2 : ∀ k, k ≠ j → keys k = keys' k)
    (t : AQ Q Msg W Sec Vld) (ht : ∀ u, t ≠ .sig j u) :
    impl P (mH 5) keys t = impl P (mH 5) keys' t := by
  cases t with
  | sig k u =>
    have hk : k ≠ j := fun h => ht u (h ▸ rfl)
    dsimp only [impl]
    rw [h2 k hk]
  | pub k => dsimp only [impl]; rw [h1 k]
  | custody k =>
    show StateT.mk (custRun P (mH 5) (keys k).2) = StateT.mk (custRun P (mH 5) (keys' k).2)
    congr 1
  | reshare k Δ =>
    show StateT.mk (reshRun P (mH 5) k (keys k) Δ) = StateT.mk (reshRun P (mH 5) k (keys' k) Δ)
    congr 1; funext s; simp only [reshRun, mH, ↓reduceIte, h1 k, Bool.false_and, Bool.false_eq_true]
  | _ => rfl

/-- **The composition adversary does not use key `j`'s secret** in `H₄'` (`thm:comp`, `H₆`: "the
adversary's view is now computed from `(A, t)` and its coins"): shares of `0`, the ideal check and
no ghost leave key `j`'s secret only inside its signer, which `wrap` does not contain.

Differences from the paper: none beyond the model's (`CompModel`). -/
theorem wrap_secret (j : Fin Q) (keys : Fin Q → Key AM Tv Sec) (s' : Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    wrap P (mH 5) j (Function.update keys j ((keys j).1, s')) adv = wrap P (mH 5) j keys adv := by
  unfold wrap
  congr 2
  funext t
  by_cases ht : ∃ u, t = .sig j u
  · obtain ⟨u, rfl⟩ := ht
    simp only [rimpl, ↓reduceIte]
  · have ht' : ∀ u, t ≠ .sig j u := fun u h => ht ⟨u, h⟩
    have e := impl5_secret P j (Function.update keys j ((keys j).1, s')) keys
      (fun k => by by_cases hk : k = j <;> simp [hk])
      (fun k hk => by simp [Function.update_of_ne hk]) t ht'
    cases t with
    | sig k u =>
      have hk : k ≠ j := fun h => ht' u (h ▸ rfl)
      simp only [rimpl, hk, ↓reduceIte, e]
    | _ => simp only [rimpl, e]

/-- **The EUF game from the point where signing is simulated (`thm:comp`, `H₆`; `Adv_ML-DSA`).**
A key from `kgen`; the adversary, given `(A, t)`, runs against `Sim_batch(A, t)` and the random
oracle (`simOf`), and outputs `(m, σ)`; it wins if no attempt on `m` was charged and the oracle's
table holds the claimed `c̃` at the point `w'` recomputed from `σ`. Both checks read the
challenger's own state.

Differences from the paper: `Adv_ML-DSA` is defined here as this game's advantage, not as the bound
of Barbosa et al.'s proof (no-message reduction, MLWE, SelfTargetMSIS are not modelled);
verification is a table lookup (a never-queried point loses), which can only lower the advantage;
the simulator is `cor:batch`'s `Sim_batch` with `(A, t)` folded into `simAtt`, `simPoint`. -/
def simEuf (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) : ProbComp Bool := do
  let key ← kgen P
  let r ← (simulateQ (simOf P key.1) (B key.1)).run rInit
  pure (decide (r.2.ctr r.1.1 = 0) &&
    decide (r.2.cache r.1.1 (P.verPt key.1 r.1.1 r.1.2).1 = some (P.verPt key.1 r.1.1 r.1.2).2))

/-- **The `H₆` reduction for key `j`.** It samples every key itself, replaces key `j` by the
challenge public key with a dummy secret `0` (never used), runs the composition adversary for key
`j` (its key-`j` signer and oracle queries go to the challenger), and outputs the forgery.

Differences from the paper: the reduction guesses no key; the guess is the sum over `j` in
`comp_bound` (equivalent to a uniform guess, factor `Q_K`). -/
def redB (j : Fin Q)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (pk : AM × Tv) : OracleComp (bspec Msg W C Z) (Msg × Sig) := do
  let f ← liftC (sampleFun (kgen P) Q)
  let out ← wrap P (mH 5) j (Function.update f j (pk, 0)) adv
  pure (out.2.1, out.2.2.1)

lemma prEvent_bind_mono {β γ δ : Type} (mx : ProbComp β) (f : β → ProbComp γ)
    (g : β → ProbComp δ) (p : γ → Prop) (q : δ → Prop)
    (h : ∀ x, Pr{let z ← f x}[p z] ≤ Pr{let z ← g x}[q z]) :
    Pr{let z ← mx >>= f}[p z] ≤ Pr{let z ← mx >>= g}[q z] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  exact tsum_le_tsum fun x => mul_le_mul' le_rfl (h x)

/-- **`H₆` (ML-DSA), `thm:comp`, for key `j`.** In `H₅` for key `j`, a forgery claimed under key
`j` is a win of `redB j` in `simEuf`: `Pr_{H₅,j}[forgery under key j] ≤ Adv(redB j)`.

No hypothesis: the planting (`sampleFun_plant`), the secret's absence from the composition
adversary (`wrap_secret`) and the forgery's win on the challenger's own state (`forge_wins`) are
proved.

Differences from the paper:
* `Adv_ML-DSA` is the advantage in `simEuf`, the game from the point where signing is simulated
  from `(A, t)` (here `Sim_batch` of `cor:batch` with `(A, t)` folded into `simAtt`, `simPoint`);
  Barbosa et al.'s no-message reduction, MLWE and SelfTargetMSIS, which bound it, are not
  modelled; verification is a lookup in the oracle's table (a point never queried loses), which
  can only lower the advantage;
* a forgery is on a message with no charged attempt under its key (the paper's "unrequested
  message"); the claim that it is at an unprogrammed point is not needed;
* the key is drawn by `kgen` (with `d = 0` inside `AD`), and the guess over keys is the sum over
  `j` in `comp_bound`. -/
theorem hop_H6 (j : Fin Q)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    Pr{let z ← G5sim P j adv}[forged z ∧ z.1 = j] ≤
      Pr{let b ← simEuf P (redB P j adv)}[b = true] := by
  -- plant key `j` at time 0
  have hplant : G5sim P j adv =ᵈ (do
      let key ← kgen P
      let f ← sampleFun (kgen P) Q
      (simulateQ (simOf P key.1) (wrap P (mH 5) j (Function.update f j key) adv)).run' rInit) := by
    have h := EvalDistEq.bind_left (sampleFun_plant (kgen P) Q j) fun keys =>
      (simulateQ (simOf P (keys j).1) (wrap P (mH 5) j keys adv)).run' rInit
    simp only [bind_assoc, pure_bind, Function.update_self] at h
    exact h.symm
  rw [hplant.prEvent_eq]
  unfold simEuf
  refine prEvent_bind_mono _ _ _ _ _ fun key => ?_
  have hR : (simulateQ (simOf P key.1) (redB P j adv key.1)).run rInit =
      sampleFun (kgen P) Q >>= fun f =>
        (simulateQ (simOf P key.1) (wrap P (mH 5) j (Function.update f j (key.1, 0)) adv)).run rInit
          >>= fun y => pure ((y.1.2.1, y.1.2.2.1), y.2) := by
    unfold redB
    simp only [simulateQ_bind, StateT.run_bind, run_liftC _ (simOf_coin P key.1), bind_map_left,
      simulateQ_pure, StateT.run_pure]
  rw [hR]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_mono _ _ _ _ _ fun f => ?_
  have hw := wrap_secret P j (Function.update f j key) 0 adv
  simp only [Function.update_idem, Function.update_self] at hw
  rw [← hw, LeanGames.Rej.prEvent_bind_pure', StateT.run'_eq, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun y hy hf => ?_
  have hk : (Function.update f j (key.1, (0 : Sec)) j).1 = key.1 := by simp
  have := forge_wins P (mH 5) j (Function.update f j (key.1, 0)) adv y (by rwa [hk]) hf.1 hf.2
  rw [hk] at this
  simp [this.1, this.2]

end LeanGames.Comp
