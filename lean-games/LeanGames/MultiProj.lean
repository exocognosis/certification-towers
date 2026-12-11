import LeanGames.MultiGames

/-!
# `cor:batch` for many keys: the end hybrids are the functionality and `Sim_batch`

* `rbatch_slice`, `sbatch_slice`: a batch at `(k, μ)` on the cache over `(K × M) × W` is the batch
  at `μ` on key `k`'s slice, the other keys' slices untouched.
* `run'_mG0_eq_real`: `G₀` projects exactly onto `mrealImpl`.
* `run'_mG2_evalDistEq_sim`: `G₂` projects onto `msimImpl` in distribution under `lem:shift` for
  every key (`hshift`), by `cor:batch`'s per-batch induction (`ubatch_proj2`).
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.MultiBatch

open LeanGames.Rej LeanGames.Batch

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {K M W C Z : Type} [DecidableEq K] [DecidableEq M] [DecidableEq W] [SampleableType C]
  {St : Type}

/-! ## Slices of the shared cache -/

/-- Key `k`'s slice of a cache on `(K × M) × W`. -/
def slice (c : K × M → W → Option C) (k : K) : M → W → Option C := fun m w => c (k, m) w

/-- Replacing key `k`'s slice. -/
def unslice (c : K × M → W → Option C) (k : K) (f : M → W → Option C) : K × M → W → Option C :=
  fun p w => if p.1 = k then f p.2 w else c p w

lemma unslice_slice (c : K × M → W → Option C) (k : K) : unslice c k (slice c k) = c := by
  funext p w
  by_cases h : p.1 = k
  · simp only [unslice, slice, h, ite_true]; rw [← h]
  · simp [unslice, h]

lemma unslice_upd (c : K × M → W → Option C) (k : K) (μ : M) (w : W) (x : C)
    (f : M → W → Option C) : unslice (upd c (k, μ) w x) k f = unslice c k f := by
  funext p w'
  by_cases h : p.1 = k
  · simp [unslice, h]
  · have : ¬ (p = (k, μ) ∧ w' = w) := fun e => h (by rw [e.1])
    simp [unslice, upd, h, this]

lemma slice_upd (c : K × M → W → Option C) (k : K) (μ : M) (w : W) (x : C) :
    slice (upd c (k, μ) w x) k = upd (slice c k) μ w x := by
  funext m w'
  simp [slice, upd]

lemma slice_unslice_self (c : K × M → W → Option C) (k : K) (f : M → W → Option C) :
    slice (unslice c k f) k = f := by
  funext m w; simp [slice, unslice]

lemma slice_unslice_ne (c : K × M → W → Option C) (k k' : K) (h : k' ≠ k)
    (f : M → W → Option C) : slice (unslice c k f) k' = slice c k' := by
  funext m w; simp [slice, unslice, h]

lemma bnext_fst_x {P₁ Q₁ P₂ Q₂ : Type} (acc : Option (ℕ × Z)) (i : ℕ) (r : Bool × Z) (x : P₁ × Q₁)
    (x' : P₂ × Q₂) (c : C) (vis hidB : List ((P₁ × Q₁) × C)) (vis' hidB' : List ((P₂ × Q₂) × C)) :
    (bnext acc i r x c vis hidB).1 = (bnext acc i r x' c vis' hidB').1 := by
  cases acc <;> simp only [bnext] <;> split_ifs <;> rfl

section Real
variable (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)

/-- **A batch at `(k, μ)` is key `k`'s batch on its slice.** -/
lemma rbatch_slice (k : K) (μ : M) (n : ℕ) : ∀ (i : ℕ) (acc : Option (ℕ × Z))
    (cache : K × M → W → Option C),
    rbatch commit wOf respond (k, μ) n i acc cache =
      (fun r => (r.1, r.2.1, unslice cache k r.2.2)) <$>
        rbatch commit wOf respond μ n i acc (slice cache k) := by
  induction n with
  | zero => intro i acc cache; simp [rbatch, unslice_slice]
  | succ n ih =>
    intro i acc cache
    simp only [rbatch, map_bind]
    refine bind_congr fun y => ?_
    show (realChal cache (k, μ) (wOf y) >>= _) = (realChal (slice cache k) μ (wOf y) >>= _)
    have hc : realChal cache (k, μ) (wOf y) = realChal (slice cache k) μ (wOf y) := rfl
    rw [hc]
    refine bind_congr fun c => ?_
    rw [ih, slice_upd, bind_map_left,
      bnext_fst_x acc i (respond y c) ((k, μ), wOf y) (μ, wOf y) c [] [] [] []]
    simp [unslice_upd]

end Real

section Sim
variable (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)

lemma slice_simCache (c : K × M → W → Option C) (k : K) (μ : M) (x : C) (o : Option Z) :
    slice (simCache simPoint c (k, μ) x o) k = simCache simPoint (slice c k) μ x o := by
  cases o <;> simp [simCache, slice_upd]

lemma unslice_simCache (c : K × M → W → Option C) (k : K) (μ : M) (x : C) (o : Option Z)
    (f : M → W → Option C) : unslice (simCache simPoint c (k, μ) x o) k f = unslice c k f := by
  cases o <;> simp [simCache, unslice_upd]

/-- **A simulated batch at `(k, μ)` is key `k`'s simulated batch on its slice.** -/
lemma sbatch_slice (k : K) (μ : M) (n : ℕ) : ∀ (i : ℕ) (acc : Option (ℕ × Z))
    (cache : K × M → W → Option C),
    sbatch simAtt simPoint (k, μ) n i acc cache =
      (fun r => (r.1, r.2.1, unslice cache k r.2.2)) <$>
        sbatch simAtt simPoint μ n i acc (slice cache k) := by
  induction n with
  | zero => intro i acc cache; simp [sbatch, unslice_slice]
  | succ n ih =>
    intro i acc cache
    simp only [sbatch, map_bind]
    refine bind_congr fun c => bind_congr fun o => ?_
    rw [ih, slice_simCache, bind_map_left]
    simp [unslice_simCache]

end Sim

/-! ## Projections -/

/-- The real functionality's state seen in the hybrids: key `k`'s slice of the view of hidden and
visible entries, key `k`'s counters and pending batch. -/
def mproj0 (s : HS K M W C Z) : K → RState M W C (ℕ × Z) := fun k =>
  ⟨slice (fun μ w => view s.2.1.flatten s.1.vis (μ, w)) k, s.1.ctr k, s.1.pend k⟩

/-- `Sim_batch`'s state seen in the hybrids: visible entries only. -/
def mproj2 (s : HS K M W C Z) : K → RState M W C (ℕ × Z) := fun k =>
  ⟨slice (fun μ w => lk s.1.vis (μ, w)) k, s.1.ctr k, s.1.pend k⟩

/-- The common shape of a launch's new projected state. -/
lemma launch_state (cache : K × M → W → Option C) (old : K → RState M W C (ℕ × Z))
    (ctr : K → M → ℕ) (pend : K → Option (Option (ℕ × Z))) (k : K) (μ : M) (S : ℕ)
    (hold : ∀ k', old k' = ⟨slice cache k', ctr k', pend k'⟩)
    (r : List C × Option (ℕ × Z) × (M → W → Option C)) :
    (fun k' => (⟨slice (unslice cache k r.2.2) k', addK ctr k μ S k',
        Function.update pend k (some r.2.1) k'⟩ : RState M W C (ℕ × Z))) =
      Function.update old k ⟨r.2.2, addS (ctr k) μ S, some r.2.1⟩ := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [slice_unslice_self, addK]
  · simp [Function.update_of_ne h, slice_unslice_ne _ _ _ h, addK, hold k']

section Steps
variable (S κ : ℕ) (commit : K → ProbComp St) (wOf : K → St → W)
  (respond : K → St → C → Bool × Z)

lemma prodImpl_sig {σ : Type} (H : K → QueryImpl (bspec M W C Z) (StateT σ ProbComp)) (k : K)
    (u : Rej.Idx M W) (s : K → σ) :
    (prodImpl H (.sig k u)).run s = (fun r => (r.1, Function.update s k r.2)) <$> (H k u).run (s k) :=
  rfl

lemma prodImpl_coin {σ : Type} (H : K → QueryImpl (bspec M W C Z) (StateT σ ProbComp)) (n : ℕ)
    (s : K → σ) :
    (prodImpl H (.coin n)).run s = (do let i ← $ᵗ Fin (n + 1); pure (i, s)) := rfl

lemma brealImpl_launch (S κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)
    (μ : M) (s : RState M W C (ℕ × Z)) :
    (brealImpl S κ commit wOf respond (.launch μ)).run s =
      if s.ctr μ + S ≤ κ then
        (fun r => ((some r.1 : (bspec M W C Z).Range (.launch μ)),
          (⟨r.2.2, addS s.ctr μ S, some r.2.1⟩ : RState M W C (ℕ × Z)))) <$>
          rbatch commit wOf respond μ S 0 none s.cache
      else pure (none, s) := rfl

lemma bsimImpl_launch (S κ : ℕ) (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)
    (μ : M) (s : RState M W C (ℕ × Z)) :
    (bsimImpl S κ simAtt simPoint (.launch μ)).run s =
      if s.ctr μ + S ≤ κ then
        (fun r => ((some r.1 : (bspec M W C Z).Range (.launch μ)),
          (⟨r.2.2, addS s.ctr μ S, some r.2.1⟩ : RState M W C (ℕ × Z)))) <$>
          sbatch simAtt simPoint μ S 0 none s.cache
      else pure (none, s) := rfl

lemma muImpl_launch (readHid prog : Bool) (k : K) (μ : M) (s : HS K M W C Z) :
    (muImpl S κ commit wOf respond readHid prog (.sig k (.launch μ))).run s =
      if s.1.ctr k μ + S ≤ κ then
        (fun r => ((some r.1 : (mspec K M W C Z).Range (.sig k (.launch μ))),
          ((⟨r.2.2.1, addK s.1.ctr k μ S, Function.update s.1.pend k (some r.2.1)⟩ :
            MVS K M W C (ℕ × Z)), r.2.2.2 :: s.2.1, s.2.2))) <$>
          ubatch (commit k) (wOf k) (respond k) prog (k, μ) S 0 none s.1.vis [] s.2.1.flatten
      else pure (none, s) := rfl

lemma mproj0_cons (v : MVS K M W C (ℕ × Z)) (h : List (List (((K × M) × W) × C))) (f : Bool)
    (k : K) (μ : M) (w : W) (c : C) (hh : lk h.flatten ((k, μ), w) = none) :
    mproj0 ({ v with vis := (((k, μ), w), c) :: v.vis }, h, f) =
      Function.update (mproj0 (v, h, f)) k
        { mproj0 (v, h, f) k with cache := upd (mproj0 (v, h, f) k).cache μ w c } := by
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp only [Function.update_self, mproj0]
    congr 1
    funext μ' w'
    simp only [slice, upd, view, lk_cons, hh]
    by_cases he : μ' = μ ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := he; simp [hh]
    · have : ¬ ((k', μ), w) = ((k', μ'), w') := fun e => he (by
        simp only [Prod.mk.injEq] at e; exact ⟨e.1.2.symm, e.2.symm⟩)
      simp only [this, ite_false, he]
  · simp only [Function.update_of_ne hk, mproj0]
    congr 1
    funext μ' w'
    have : ¬ ((k, μ), w) = ((k', μ'), w') := fun e => hk (by
      simp only [Prod.mk.injEq] at e; exact e.1.1.symm)
    simp only [slice, view, lk_cons, this, ite_false]

lemma mproj2_cons (v : MVS K M W C (ℕ × Z)) (h : List (List (((K × M) × W) × C))) (f : Bool)
    (k : K) (μ : M) (w : W) (c : C) :
    mproj2 ({ v with vis := (((k, μ), w), c) :: v.vis }, h, f) =
      Function.update (mproj2 (v, h, f)) k
        { mproj2 (v, h, f) k with cache := upd (mproj2 (v, h, f) k).cache μ w c } := by
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp only [Function.update_self, mproj2]
    congr 1
    funext μ' w'
    simp only [slice, upd, lk_cons]
    by_cases he : μ' = μ ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := he; simp
    · have : ¬ ((k', μ), w) = ((k', μ'), w') := fun e => he (by
        simp only [Prod.mk.injEq] at e; exact ⟨e.1.2.symm, e.2.symm⟩)
      simp only [this, ite_false, he]
  · simp only [Function.update_of_ne hk, mproj2]
    congr 1
    funext μ' w'
    have : ¬ ((k, μ), w) = ((k', μ'), w') := fun e => hk (by
      simp only [Prod.mk.injEq] at e; exact e.1.1.symm)
    simp only [slice, lk_cons, this, ite_false]

lemma mproj0_launch (k : K) (μ : M) (s : HS K M W C Z) :
    (Prod.map id mproj0 <$> (if s.1.ctr k μ + S ≤ κ then
        (fun r => ((some r.1 : Option (List C)),
          ((⟨r.2.2.1, addK s.1.ctr k μ S, Function.update s.1.pend k (some r.2.1)⟩ :
            MVS K M W C (ℕ × Z)), r.2.2.2 :: s.2.1, s.2.2))) <$>
          ubatch (commit k) (wOf k) (respond k) false (k, μ) S 0 none s.1.vis [] s.2.1.flatten
      else pure (none, s)) : ProbComp (Option (List C) × (K → RState M W C (ℕ × Z)))) =
    (fun r => (r.1, Function.update (mproj0 s) k r.2)) <$>
      (if (mproj0 s k).ctr μ + S ≤ κ then
        (fun r => ((some r.1 : Option (List C)),
          (⟨r.2.2, addS (mproj0 s k).ctr μ S, some r.2.1⟩ : RState M W C (ℕ × Z)))) <$>
          rbatch (commit k) (wOf k) (respond k) μ S 0 none (mproj0 s k).cache
      else pure (none, mproj0 s k)) := by
  obtain ⟨v, h, f⟩ := s
  have hctr : (mproj0 (v, h, f) k).ctr μ = v.ctr k μ := rfl
  have hs : (mproj0 (v, h, f) k).cache = slice (fun μ w => view h.flatten v.vis (μ, w)) k := rfl
  rw [hctr, hs]
  split_ifs with hc
  · have e := ubatch_proj0 (commit k) (wOf k) (respond k) (k, μ) S 0 none v.vis [] h.flatten
    simp only [List.nil_append] at e
    rw [rbatch_slice] at e
    rw [Functor.map_map, Functor.map_map]
    have hG : (fun r : List C × Option (ℕ × Z) × List (((K × M) × W) × C) ×
          List (((K × M) × W) × C) => Prod.map id mproj0 ((some r.1 : Option (List C)),
        ((⟨r.2.2.1, addK v.ctr k μ S, Function.update v.pend k (some r.2.1)⟩ :
          MVS K M W C (ℕ × Z)), r.2.2.2 :: h, f))) =
        (fun r : List C × Option (ℕ × Z) × (K × M → W → Option C) =>
          ((some r.1 : Option (List C)), fun k' => (⟨slice r.2.2 k', addK v.ctr k μ S k',
            Function.update v.pend k (some r.2.1) k'⟩ : RState M W C (ℕ × Z)))) ∘
        (fun r => (r.1, r.2.1, fun μ' w' => view (r.2.2.2 ++ h.flatten) r.2.2.1 (μ', w'))) := by
      funext r
      rfl
    rw [hG, comp_map]
    dsimp only
    rw [e, Functor.map_map]
    congr 1
    funext r
    simp only [Function.comp]
    congr 1
    exact launch_state _ (mproj0 (v, h, f)) v.ctr v.pend k μ S (fun k' => rfl) r
  · simp only [map_pure, Prod.map, id, Function.update_eq_self]

lemma mproj0_step (t : MIdx K M W) (s : HS K M W C Z) :
    Prod.map id mproj0 <$> ((muImpl S κ commit wOf respond true false t).run s) =
      (mrealImpl S κ commit wOf respond t).run (mproj0 s) := by
  obtain ⟨v, h, f⟩ := s
  rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
  · simp only [muImpl, mrealImpl, prodImpl, Prod.map, StateT.run_mk, map_bind, map_pure]; rfl
  · rw [mrealImpl, prodImpl_sig]
    simp only [muImpl, brealImpl, StateT.run_mk, map_bind, map_pure, Prod.map, id,
      Function.update_eq_self]
  · rw [mrealImpl, prodImpl_sig]
    simp only [muImpl, brealImpl, StateT.run_mk, ite_true, realChal]
    have hv0 : (mproj0 (v, h, f) k).cache μ w = view h.flatten v.vis ((k, μ), w) := rfl
    cases hh : lk h.flatten ((k, μ), w) with
    | some c =>
      have hv : view h.flatten v.vis ((k, μ), w) = some c := by simp [view, hh]
      have hu := upd_eq_self (mproj0 (v, h, f) k).cache μ w c (by rw [hv0, hv])
      simp only [hv0, hv, pure_bind, map_pure, Prod.map, id, hu, Function.update_eq_self]
      rfl
    | none =>
      have hv : view h.flatten v.vis ((k, μ), w) = lk v.vis ((k, μ), w) := by simp [view, hh]
      simp only [hv0, hv, mvisHash]
      cases hl : lk v.vis ((k, μ), w) with
      | some c =>
        have hu := upd_eq_self (mproj0 (v, h, f) k).cache μ w c (by rw [hv0, hv, hl])
        simp only [pure_bind, map_pure, Prod.map, id, hu, Function.update_eq_self]
        rfl
      | none =>
        simp only [map_bind, map_pure, Prod.map, id, mproj0_cons v h _ k μ w _ hh]
        rfl
  · exact mproj0_launch S κ commit wOf respond k μ (v, h, f)
  · rw [mrealImpl, prodImpl_sig]
    simp only [muImpl, brealImpl, StateT.run_mk, map_pure, Prod.map, id]
    congr 2
    funext k'
    by_cases hk : k' = k
    · subst hk; simp [mproj0]
    · simp [mproj0, Function.update_of_ne hk]

/-- `G₀` is the multi-key batched functionality. -/
theorem run'_mG0_eq_real {α : Type} (oa : OracleComp (mspec K M W C Z) α) (s : HS K M W C Z) :
    (simulateQ (muImpl S κ commit wOf respond true false) oa).run' s =
      (simulateQ (mrealImpl S κ commit wOf respond) oa).run' (mproj0 s) :=
  run'_simulateQ_eq_of_query_map_eq _ _ mproj0 (mproj0_step S κ commit wOf respond) oa s

end Steps

section SimSteps
variable (S κ : ℕ) (commit : K → ProbComp St) (wOf : K → St → W)
  (respond : K → St → C → Bool × Z)
  (simAtt : K → C → ProbComp (Option Z)) (simPoint : K → Z → C → W)

lemma mproj2_launch
    (hshift : ∀ k c, ((fun y => realOut (wOf k) (respond k) y c) <$> commit k) =ᵈ
      ((fun o => o.map fun z => (z, simPoint k z c)) <$> simAtt k c))
    (k : K) (μ : M) (s : HS K M W C Z) :
    (Prod.map id mproj2 <$> (if s.1.ctr k μ + S ≤ κ then
        (fun r => ((some r.1 : Option (List C)),
          ((⟨r.2.2.1, addK s.1.ctr k μ S, Function.update s.1.pend k (some r.2.1)⟩ :
            MVS K M W C (ℕ × Z)), r.2.2.2 :: s.2.1, s.2.2))) <$>
          ubatch (commit k) (wOf k) (respond k) true (k, μ) S 0 none s.1.vis [] s.2.1.flatten
      else pure (none, s)) : ProbComp (Option (List C) × (K → RState M W C (ℕ × Z)))) =ᵈ
    (fun r => (r.1, Function.update (mproj2 s) k r.2)) <$>
      (if (mproj2 s k).ctr μ + S ≤ κ then
        (fun r => ((some r.1 : Option (List C)),
          (⟨r.2.2, addS (mproj2 s k).ctr μ S, some r.2.1⟩ : RState M W C (ℕ × Z)))) <$>
          sbatch (simAtt k) (simPoint k) μ S 0 none (mproj2 s k).cache
      else pure (none, mproj2 s k)) := by
  obtain ⟨v, h, f⟩ := s
  have hctr : (mproj2 (v, h, f) k).ctr μ = v.ctr k μ := rfl
  have hs : (mproj2 (v, h, f) k).cache = slice (fun μ w => lk v.vis (μ, w)) k := rfl
  rw [hctr, hs]
  split_ifs with hc
  · let G := fun r : List C × Option (ℕ × Z) × (K × M → W → Option C) =>
      ((some r.1 : Option (List C)), fun k' => (⟨slice r.2.2 k', addK v.ctr k μ S k',
        Function.update v.pend k (some r.2.1) k'⟩ : RState M W C (ℕ × Z)))
    have e := (ubatch_proj2 (commit k) (wOf k) (respond k) (simAtt k) (simPoint k) (hshift k)
      (k, μ) S 0 none v.vis [] h.flatten).map G
    rw [sbatch_slice] at e
    have hG : (fun r : List C × Option (ℕ × Z) × List (((K × M) × W) × C) ×
          List (((K × M) × W) × C) => Prod.map id mproj2 ((some r.1 : Option (List C)),
        ((⟨r.2.2.1, addK v.ctr k μ S, Function.update v.pend k (some r.2.1)⟩ :
          MVS K M W C (ℕ × Z)), r.2.2.2 :: h, f))) =
        G ∘ (fun r => (r.1, r.2.1, fun μ' w' => lk r.2.2.1 (μ', w'))) := by
      funext r
      rfl
    rw [Functor.map_map, hG, comp_map]
    dsimp only
    refine e.trans (eq_to_evalDistEq ?_)
    rw [Functor.map_map, Functor.map_map]
    congr 1
    funext r
    simp only [Function.comp, G]
    congr 1
    exact launch_state _ (mproj2 (v, h, f)) v.ctr v.pend k μ S (fun k' => rfl) r
  · exact eq_to_evalDistEq (by simp only [map_pure, Prod.map, id, Function.update_eq_self])

lemma mproj2_step
    (hshift : ∀ k c, ((fun y => realOut (wOf k) (respond k) y c) <$> commit k) =ᵈ
      ((fun o => o.map fun z => (z, simPoint k z c)) <$> simAtt k c))
    (t : MIdx K M W) (s : HS K M W C Z) :
    (Prod.map id mproj2 <$> ((muImpl S κ commit wOf respond false true t).run s)) =ᵈ
      ((msimImpl S κ simAtt simPoint t).run (mproj2 s)) := by
  obtain ⟨v, h, f⟩ := s
  rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
  · exact eq_to_evalDistEq (by
      simp only [muImpl, msimImpl, prodImpl, Prod.map, StateT.run_mk, map_bind, map_pure]; rfl)
  · refine eq_to_evalDistEq ?_
    rw [msimImpl, prodImpl_sig]
    simp only [muImpl, bsimImpl, StateT.run_mk, map_bind, map_pure, Prod.map, id,
      Function.update_eq_self]
  · refine eq_to_evalDistEq ?_
    rw [msimImpl, prodImpl_sig]
    simp only [muImpl, bsimImpl, StateT.run_mk, Bool.false_eq_true, ite_false, realChal,
      mvisHash]
    have hv0 : (mproj2 (v, h, f) k).cache μ w = lk v.vis ((k, μ), w) := rfl
    cases hl : lk v.vis ((k, μ), w) with
    | some c =>
      have hu := upd_eq_self (mproj2 (v, h, f) k).cache μ w c (by rw [hv0, hl])
      simp only [hv0, hl, pure_bind, map_pure, Prod.map, id, hu, Function.update_eq_self]
      rfl
    | none =>
      simp only [hv0, hl, map_bind, map_pure, Prod.map, id, mproj2_cons v h _ k μ w]
      rfl
  · exact mproj2_launch S κ commit wOf respond simAtt simPoint hshift k μ (v, h, f)
  · refine eq_to_evalDistEq ?_
    rw [msimImpl, prodImpl_sig]
    simp only [muImpl, bsimImpl, StateT.run_mk, map_pure, Prod.map, id]
    congr 2
    funext k'
    by_cases hk : k' = k
    · subst hk; simp [mproj2]
    · simp [mproj2, Function.update_of_ne hk]

/-- `G₂` is the multi-key `Sim_batch` in distribution, given `lem:shift` for every key. -/
theorem run'_mG2_evalDistEq_sim
    (hshift : ∀ k c, ((fun y => realOut (wOf k) (respond k) y c) <$> commit k) =ᵈ
      ((fun o => o.map fun z => (z, simPoint k z c)) <$> simAtt k c))
    {α : Type} (oa : OracleComp (mspec K M W C Z) α) (s : HS K M W C Z) :
    ((simulateQ (muImpl S κ commit wOf respond false true) oa).run' s) =ᵈ
      ((simulateQ (msimImpl S κ simAtt simPoint) oa).run' (mproj2 s)) := by
  have h := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq _ _ mproj2
    (mproj2_step S κ commit wOf respond simAtt simPoint hshift) oa s
  have h' := h.map Prod.fst
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, Prod.map, id] using h'

end SimSteps

end LeanGames.MultiBatch
