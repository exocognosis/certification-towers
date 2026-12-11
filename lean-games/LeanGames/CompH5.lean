import LeanGames.CompRoute

/-!
# `thm:comp`, hop `H₅` (signing), per key

* `run_isQueryBoundP`: a handler that spends at most one target query per source query of a kind
  transfers a query bound.
* `wrap_hash`, `wrap_launch`: the composition adversary `wrap` for key `j` makes at most `q_j + 1`
  hash queries and `A_j` launches when the adversary makes `q_j` key-`j` hash queries and `A_j`
  key-`j` launches.
* `hop_H5`: in `H₄'`, replacing key `j`'s `F^leak_Sign` by `Sim_batch(A_j, t_j)` (the oracle shared
  with every other query on key `j`'s domain) changes the game by at most
  `6 (S A_j) (q_j + 1 + S A_j) ε`, from `Batch.cor_batch_six`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

/-- Query-bound transfer through a stateful handler. -/
theorem run_isQueryBoundP {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α : Type}
    (h : QueryImpl spec (StateT σ (OracleComp spec'))) (p : ι → Prop) [DecidablePred p]
    (p' : ι' → Prop) [DecidablePred p']
    (hstep : ∀ t s, ((h t).run s).IsQueryBoundP p' (if p t then 1 else 0))
    (oa : OracleComp spec α) {n : ℕ} (hn : oa.IsQueryBoundP p n) (s : σ) :
    ((simulateQ h oa).run s).IsQueryBoundP p' n := by
  induction oa using OracleComp.inductionOn generalizing s n with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    have hb := isQueryBoundP_bind (hstep t s) fun x _ => ih x.1 (hn.2 x.1) x.2
    refine hb.mono ?_
    by_cases hp : p t
    · have := hn.1.resolve_left (not_not.2 hp); simp [hp]; omega
    · simp [hp]

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-- Key `j`'s hash queries. -/
def AQ.isHashAt (j : Fin Q) : AQ Q Msg W Sec Vld → Prop
  | .sig k (.hash _ _) => k = j
  | _ => False

/-- Key `j`'s launches. -/
def AQ.isLaunchAt (j : Fin Q) : AQ Q Msg W Sec Vld → Prop
  | .sig k (.launch _) => k = j
  | _ => False

instance (j : Fin Q) : DecidablePred (AQ.isHashAt (Msg := Msg) (W := W) (Sec := Sec) (Vld := Vld) j) :=
  fun t => by
    rcases t with _ | ⟨k, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ <;> simp only [AQ.isHashAt] <;>
      infer_instance

instance (j : Fin Q) :
    DecidablePred (AQ.isLaunchAt (Msg := Msg) (W := W) (Sec := Sec) (Vld := Vld) j) :=
  fun t => by
    rcases t with _ | ⟨k, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ <;> simp only [AQ.isLaunchAt] <;>
      infer_instance

lemma liftC_bound {α : Type} (p' : Rej.Idx Msg W → Prop) [DecidablePred p']
    (hp : ∀ n, ¬ p' (.coin n)) (pc : ProbComp α) :
    (liftC (Msg := Msg) (W := W) (C := C) (Z := Z) pc).IsQueryBoundP p' 0 := by
  induction pc using OracleComp.inductionOn with
  | pure a => simp [liftC]
  | query_bind n k ih =>
    simp only [liftC, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map] at ih ⊢
    show IsQueryBoundP ((liftM (OracleSpec.query (spec := bspec Msg W C Z) (.coin n)) :
      OracleComp (bspec Msg W C Z) (Fin (n + 1))) >>= fun u => liftC (k u)) p' 0
    exact (isQueryBoundP_query_bind_iff (spec := bspec Msg W C Z) p' (Idx.coin n)
      (fun u => liftC (k u)) 0).2 ⟨Or.inl (hp n), fun u => by simpa [hp n, liftC] using ih u⟩

variable (md : Mode)

lemma rimpl_step (j : Fin Q) (keys : Fin Q → Key AM Tv Sec)
    (p : AQ Q Msg W Sec Vld → Prop) [DecidablePred p] (p' : Rej.Idx Msg W → Prop)
    [DecidablePred p'] (hp' : ∀ n, ¬ p' (.coin n)) (hpp : ∀ u, p (.sig j u) ↔ p' u)
    (t : AQ Q Msg W Sec Vld) (s : CSt Q Msg W C Z Sec Vld) :
    ((rimpl P md j keys t).run s).IsQueryBoundP p' (if p t then 1 else 0) := by
  by_cases ht : ∃ u, t = .sig j u
  · obtain ⟨u, rfl⟩ := ht
    rw [rimpl_sig_self, map_eq_bind_pure_comp]
    refine (isQueryBoundP_bind (n := if p' u then 1 else 0) (m := 0) ?_ fun _ _ => by simp).mono
      (by simp [hpp u])
    rw [isQueryBoundP_query_iff]; intro h; simp [h]
  · rw [rimpl_other P md j keys t fun u h => ht ⟨u, h⟩]
    exact (liftC_bound p' hp' _).mono (Nat.zero_le _)

lemma advF_bound (p : AQ Q Msg W Sec Vld → Prop) [DecidablePred p]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {n : ℕ}
    (hn : adv.IsQueryBoundP p n) (hpub : ∀ k, ¬ p (.pub k)) (hfr : ∀ k m, ¬ p (.fresh k m)) :
    (advF P adv).IsQueryBoundP p (n + 1) := by
  unfold advF
  refine isQueryBoundP_bind hn fun r _ => ?_
  simp only [aq]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (hpub _), fun pk => ?_⟩
  simp only [hpub, ↓reduceIte]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (hfr _ _), fun fr => ?_⟩
  simp only [hfr, ↓reduceIte]
  exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr one_pos, fun c => by simp⟩

lemma advF_bound_launch (j : Fin Q)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {n : ℕ}
    (hn : adv.IsQueryBoundP (AQ.isLaunchAt j) n) :
    (advF P adv).IsQueryBoundP (AQ.isLaunchAt j) n := by
  unfold advF
  refine (isQueryBoundP_bind (m := 0) hn fun r _ => ?_).mono (by omega)
  simp only [aq]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (by simp [AQ.isLaunchAt]), fun pk => ?_⟩
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (by simp [AQ.isLaunchAt]), fun fr => ?_⟩
  exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [AQ.isLaunchAt]), fun c => by simp⟩

/-- The composition adversary's hash queries. -/
theorem wrap_hash (j : Fin Q) (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {q : ℕ}
    (hq : adv.IsQueryBoundP (AQ.isHashAt j) q) :
    (wrap P md j keys adv).IsQueryBoundP Idx.isHash (q + 1) := by
  unfold wrap
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  refine (isQueryBoundP_bind (m := 0) (run_isQueryBoundP _ (AQ.isHashAt j) Idx.isHash
    (rimpl_step P md j keys _ Idx.isHash (fun n h => h) (fun u => by
      cases u <;> simp [AQ.isHashAt, Idx.isHash])) _
    (advF_bound P _ adv hq (fun k h => h) (fun k m h => h)) _) fun _ _ => by simp).mono le_rfl

/-- The composition adversary's launches. -/
theorem wrap_launch (j : Fin Q) (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {A : ℕ}
    (hA : adv.IsQueryBoundP (AQ.isLaunchAt j) A) :
    (wrap P md j keys adv).IsQueryBoundP Idx.isLaunch A := by
  unfold wrap
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  refine (isQueryBoundP_bind (m := 0) (run_isQueryBoundP _ (AQ.isLaunchAt j) Idx.isLaunch
    (rimpl_step P md j keys _ Idx.isLaunch (fun n h => h) (fun u => by
      cases u <;> simp [AQ.isLaunchAt, Idx.isLaunch])) _
    (advF_bound_launch P j adv hA) _) fun _ _ => by simp).mono le_rfl

/-- `H₄'` with key `j`'s signer routed to `cor:batch`'s interface and run by `F^leak_Sign`. -/
def G5real (j : Fin Q)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    ProbComp (Fin Q × Msg × Sig × Bool) := do
  let keys ← sampleFun (kgen P) Q
  (simulateQ (sigOf P (keys j)) (wrap P (mH 5) j keys adv)).run' rInit

/-- **`H₅` for key `j`**: key `j`'s signer replaced by `Sim_batch(A_j, t_j)`. -/
def G5sim (j : Fin Q)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    ProbComp (Fin Q × Msg × Sig × Bool) := do
  let keys ← sampleFun (kgen P) Q
  (simulateQ (simOf P (keys j).1) (wrap P (mH 5) j keys adv)).run' rInit

/-- The routed game is `H₄'`. -/
theorem G5real_eq (j : Fin Q)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    G5real P j adv =ᵈ game P (mH 5) adv := by
  rw [game_eq]
  exact EvalDistEq.bind_right _ fun keys => routed_eq P (mH 5) j keys adv

/-- **`H₅` (signing), `thm:comp`, for key `j`.** Replacing key `j`'s batched `F^leak_Sign` by
`Sim_batch(A_j, t_j)` of `cor:batch`, the random oracle on key `j`'s domain shared by the
adversary, the signer and the forgery check, changes `H₄'` by at most
`6 (S A_j) (q_j + 1 + S A_j) ε`, when the adversary makes at most `q_j` hash queries and `A_j`
launches on key `j` (the `+1` is the forgery check's query).

Hypotheses (those of `cor_batch_six`, for every key in the support of `kgen`): `hent` (min-entropy
of the commitment, `lem:minent`), `hp₀`, `hp3` (rejection probability above `1/3`), `hshift`
(`Sim_batch`'s attempt has the real attempt's law, `thm:rej`).

Differences from the paper:
* one key at a time: `cor:batch` is for one signer, so `H₅` is applied to the key that the
  forgery claims, after splitting the forgery by that key (`comp_bound`); the other keys are signed
  by the composition adversary itself, on their own oracles. Summing over keys gives
  `Σ_j 6 S A_j (q_j + 1 + S A_j) ε ≤ ε_sim` when `Σ_j A_j ≤ A_all` and `q_j ≤ q_H`
  (`sum_eps_le`), which needs per-key launch bounds fixed in advance;
* attempt counters are per `(key, μ)`, not per `(committee, μ)`: `κ` bounds the attempts on `μ`
  under a key over all its committees, which only restricts the adversary;
* the oracle is domain-separated by the key (one cache per key). -/
theorem hop_H5 (j : Fin Q)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    {ε p₀ : ℝ≥0∞} {qj Aj : ℕ}
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : adv.IsQueryBoundP (AQ.isHashAt j) qj) (hA : adv.IsQueryBoundP (AQ.isLaunchAt j) Aj) :
    tv (G5real P j adv) (G5sim P j adv) ≤
      6 * ((P.S * Aj : ℕ) : ℝ≥0∞) * ((qj + 1 + P.S * Aj : ℕ) : ℝ≥0∞) * ε := by
  let _ : MeasurableSpace (Fin Q × Msg × Sig × Bool) := ⊤
  show measureETVDist _ _ ≤ _
  unfold G5real G5sim
  refine (measureETVDist_bind_left_le_tsum _ _ _).trans ?_
  calc ∑' keys, Pr{let z ← sampleFun (kgen P) Q}[z = keys] * measureETVDist
          ((simulateQ (sigOf P (keys j)) (wrap P (mH 5) j keys adv)).run' rInit)
          ((simulateQ (simOf P (keys j).1) (wrap P (mH 5) j keys adv)).run' rInit)
      ≤ ∑' keys, Pr{let z ← sampleFun (kgen P) Q}[z = keys] *
          (6 * ((P.S * Aj : ℕ) : ℝ≥0∞) * ((qj + 1 + P.S * Aj : ℕ) : ℝ≥0∞) * ε) := by
        refine tsum_le_tsum fun keys => ?_
        by_cases hk : keys ∈ support (sampleFun (kgen P) Q)
        · have hkey := mem_support_sampleFun _ Q keys hk j
          exact mul_le_mul' le_rfl (cor_batch_six P.S P.κ _ _ _ _ _ (hent _ hkey) (hp₀ _ hkey)
            hp3 (hshift _ hkey) _ (wrap_hash P (mH 5) j keys adv hq)
            (wrap_launch P (mH 5) j keys adv hA))
        · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz (e : z = keys) => hk (e ▸ hz),
            zero_mul, zero_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- **Summing `H₅` over keys (`thm:comp`, `ε_sim` of `cor:batch`).** With per-key launch bounds
summing to at most `A_all` and per-key hash bounds at most `q`, the per-key `H₅` losses sum to at
most `cor:batch`'s bound for `A_all` attempts and `q + 1` queries, `ε_sim`.

Differences from the paper: the paper applies `cor:batch` once to all epochs; here the per-key
budgets `A j` must be fixed in advance (an adversary splitting launches adaptively across keys
gets only `Q_K · ε_sim` from the per-key bounds); the `+ 1` is the forgery check's query. -/
theorem sum_eps_le (S q Aall : ℕ) (A : Fin Q → ℕ) (qj : Fin Q → ℕ) (ε : ℝ≥0∞)
    (hA : ∑ j, A j ≤ Aall) (hq : ∀ j, qj j ≤ q) :
    ∑ j, 6 * ((S * A j : ℕ) : ℝ≥0∞) * ((qj j + 1 + S * A j : ℕ) : ℝ≥0∞) * ε ≤
      6 * ((S * Aall : ℕ) : ℝ≥0∞) * ((q + 1 + S * Aall : ℕ) : ℝ≥0∞) * ε := by
  have hAj : ∀ j, A j ≤ Aall := fun j =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (A i)) (Finset.mem_univ j)).trans hA
  calc ∑ j, 6 * ((S * A j : ℕ) : ℝ≥0∞) * ((qj j + 1 + S * A j : ℕ) : ℝ≥0∞) * ε
      ≤ ∑ j, 6 * ((S * A j : ℕ) : ℝ≥0∞) * ((q + 1 + S * Aall : ℕ) : ℝ≥0∞) * ε := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h : ((qj j + 1 + S * A j : ℕ) : ℝ≥0∞) ≤ ((q + 1 + S * Aall : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.add_le_add (Nat.add_le_add_right (hq j) 1)
            (Nat.mul_le_mul_left S (hAj j))
        gcongr
    _ = 6 * ((S * ∑ j, A j : ℕ) : ℝ≥0∞) * ((q + 1 + S * Aall : ℕ) : ℝ≥0∞) * ε := by
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    _ ≤ _ := by gcongr

end LeanGames.Comp
