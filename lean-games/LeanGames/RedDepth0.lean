import LeanGames.MultiCompMain

/-!
# `cor:depth0` (paper.tex): committee signing as depth-0 custody

* `depth0 P`: the composition model of `thm:comp` at tree depth 0: no tree lifetime (`L_T = 0`,
  the custody dealing ignores the key), and no handover (the key check's bit is `Δ = 0`, i.e.
  `F_Key` deals the key itself and the check of `H₄` never sees a deviation).
* `b2_empty`, `hcomm_zero`: when the committee sharing gives no authorized view to at most `t`
  corrupt validators and the adversary makes at most `t` corruption queries, no committee is ever
  out of its trust model: `p_comm = 0` deterministically.
* `depth0_bound`: `eq:comp` at depth 0: `Pr[forgery] ≤ ε_sim + Q · Adv_ML-DSA`.
* `cor_depth0`: with an `ε_MPC` realization step and the selection step of `prop:keybias`, and
  `Q = Q_K W_adm (1+n_rec) R_key` key slots (one per key-setup run), the paper's bound
  `ε_MPC + ε_sim + Q_K W_adm (1+n_rec) R_key · Adv`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Red

open LeanGames.Comp LeanGames.Rej LeanGames.Batch

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

/-- **The composition model at depth 0 (`cor:depth0`).** No custody tree: `L_T = 0` and the
custody dealing is constant in the key. No handover: the key check's bit is `1[Δ = 0]`, so the
check of `H₄` is the ideal one. Everything else (signing, keys, committees) is `P`'s. -/
def depth0 (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig) :
    Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig :=
  { P with LT := 0, deal₁ := fun _ => P.deal₁ 0, kcheck := fun _ _ Δ => decide (Δ = 0) }

/-! ## Corruption queries and the committee term -/

/-- Corruption queries. -/
def AQ.isCor : AQ Q Msg W Sec Vld → Prop
  | .corrupt _ => True
  | _ => False

instance : DecidablePred (AQ.isCor (Q := Q) (Msg := Msg) (W := W) (Sec := Sec) (Vld := Vld)) :=
  fun t => by
    cases t <;> simp only [AQ.isCor] <;> infer_instance

variable (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-- The forgery check adds no corruption query. -/
lemma advF_bound_cor
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {m : ℕ}
    (hm : adv.IsQueryBoundP AQ.isCor m) : (advF P adv).IsQueryBoundP AQ.isCor m := by
  unfold advF
  refine (isQueryBoundP_bind (m := 0) hm fun r _ => ?_).mono (by omega)
  simp only [aq]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (by simp [AQ.isCor]), fun pk => ?_⟩
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (by simp [AQ.isCor]), fun fr => ?_⟩
  exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [AQ.isCor]), fun c => by simp⟩

/-- One query keeps `b2` empty while the corrupt set has at most `t` members, and grows the corrupt
set by at most one, only on a corruption query. -/
lemma step_inv (t : ℕ) (hauth : ∀ T d, T.card ≤ t → P.auth₂ T d = false) (md : Mode)
    (keys : Fin Q → Key AM Tv Sec) (q : AQ Q Msg W Sec Vld) (s : CSt Q Msg W C Z Sec Vld)
    (hb : s.b2 = ∅) (hc : s.cor.card ≤ t) :
    ∀ us ∈ support ((impl P md keys q).run s),
      us.2.b2 = ∅ ∧ us.2.cor.card ≤ s.cor.card + (if AQ.isCor q then 1 else 0) := by
  intro us hus
  cases q with
  | coin n =>
    rw [impl_coin] at hus
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hus
    obtain ⟨i, -, rfl⟩ := hus
    simp [hb, AQ.isCor]
  | sig k u =>
    rw [impl_sig] at hus
    simp only [support_map, Set.mem_image] at hus
    obtain ⟨r, -, rfl⟩ := hus
    simp [hb, AQ.isCor]
  | corrupt v =>
    rw [impl_corrupt] at hus
    simp only [support_pure, Set.mem_singleton_iff] at hus
    subst hus
    simp only [hb, AQ.isCor, ↓reduceIte, true_and]
    exact Finset.card_insert_le _ _
  | pub k =>
    rw [impl_pub] at hus
    simp only [support_pure, Set.mem_singleton_iff] at hus
    subst hus
    simp [hb, AQ.isCor]
  | fresh k m =>
    rw [impl_fresh] at hus
    simp only [support_pure, Set.mem_singleton_iff] at hus
    subst hus
    simp [hb, AQ.isCor]
  | custody k =>
    rw [impl_custody] at hus
    unfold custRun at hus
    by_cases h : s.nT < P.LT
    · rw [if_pos h] at hus
      simp only [mem_support_bind_iff] at hus
      obtain ⟨d, -, hus⟩ := hus
      simp at hus
      subst hus
      simp [hb, AQ.isCor]
    · rw [if_neg h] at hus
      simp at hus
      subst hus
      simp [hb, AQ.isCor]
  | reshare k Δ =>
    rw [impl_reshare] at hus
    unfold reshRun at hus
    by_cases h : s.nC < P.LC
    · rw [if_pos h] at hus
      simp only [mem_support_bind_iff] at hus
      obtain ⟨d, -, hus⟩ := hus
      simp at hus
      subst hus
      simp [hb, AQ.isCor, hauth _ d hc]
    · rw [if_neg h] at hus
      simp at hus
      subst hus
      simp [hb, AQ.isCor]

/-- **The committee term vanishes (`cor:depth0`, `lem:seats`).** From a state with `b2 = ∅` and a
corrupt set that together with the remaining corruption budget has at most `t` members, `b2`
stays empty. -/
theorem b2_empty (t : ℕ) (hauth : ∀ T d, T.card ≤ t → P.auth₂ T d = false) (md : Mode)
    (keys : Fin Q → Key AM Tv Sec) {α : Type}
    (oa : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) α) :
    ∀ (m : ℕ) (s : CSt Q Msg W C Z Sec Vld), oa.IsQueryBoundP AQ.isCor m → s.b2 = ∅ →
      s.cor.card + m ≤ t →
      ∀ z ∈ support ((simulateQ (impl P md keys) oa).run s), z.2.b2 = ∅ := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro m s _ hb _ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hb
  | query_bind q k ih =>
    intro m s hm hb hc z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    rw [isQueryBoundP_query_bind_iff] at hm
    obtain ⟨h1, h2⟩ := step_inv P t hauth md keys q s hb (by omega) us hus
    refine ih us.1 _ us.2 (hm.2 us.1) h1 ?_ z hz
    split_ifs at h2 ⊢ with hq
    · have := hm.1.resolve_left (not_not.2 hq)
      omega
    · omega

/-- **`p_comm = 0` (`cor:depth0`).** If no set of at most `t` validators is authorized for the
committee sharing and the adversary makes at most `t` corruption queries, no committee is ever
out of its trust model, in every mode. -/
theorem hcomm_zero (t : ℕ) (hauth : ∀ T d, T.card ≤ t → P.auth₂ T d = false) (md : Mode)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (hcor : adv.IsQueryBoundP AQ.isCor t) (c : ℕ) :
    Pr{let z ← gameRun P md adv}[c ∈ z.2.b2] ≤ 0 := by
  refine (prEvent_mono_of_support _ _ (fun _ => False) fun z hz hc => ?_).trans (by simp)
  unfold gameRun runK at hz
  simp only [mem_support_bind_iff] at hz
  obtain ⟨keys, -, hz⟩ := hz
  have := b2_empty P t hauth md keys (advF P adv) t CSt.init (advF_bound_cor P adv hcor) rfl
    (by simp [CSt.init]) z hz
  rw [this] at hc
  simp at hc

/-! ## The bound at depth 0 -/

/-- **`eq:comp` at depth 0 (`cor:depth0`, the step `H₃`, `H₅`, `H₆` with `H₁`, `H₂` empty).** In
the depth-0 model `depth0 P`, if the committee sharing is perfect (`h₂`) and gives no authorized
view to at most `t` validators (`hauth`), and the adversary makes at most `t` corruption queries,
`q_H` hash queries and `A_all` launches in total, then
`Pr[forgery] ≤ 6 (S A_all)(q_H + 1 + S A_all) ε + Q · Adv_ML-DSA`.

The tree term vanishes (`L_T = 0`), the committee term vanishes deterministically (`hcomm_zero`),
and the MSIS term vanishes (no handover: the ideal check, with the solution predicate `false`).

Named hypotheses: `h₂` (`thm:minority`(a), `lem:priv`); `hauth`, `hcor` (`lem:seats`: the stake
bound leaves a corrupt seat minority; here every corrupt validator is one seat); `hent`, `hp₀`,
`hp3`, `hshift` (`lem:minent`, `thm:rej`, via `cor:batch`); `hEUF` (the definition of
`Adv_ML-DSA` as a bound over all adversaries of `simEuf`). -/
theorem depth0_bound [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (ε p₀ AdvEUF : ℝ≥0∞) (qH Aall t : ℕ)
    (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hauth : ∀ T d, T.card ≤ t → P.auth₂ T d = false)
    (hcor : adv.IsQueryBoundP AQ.isCor t)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : adv.IsQueryBoundP AQ.isHashAny qH) (hA : adv.IsQueryBoundP AQ.isLaunchAny Aall)
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvEUF) :
    Pr{let z ← game (depth0 P) (mH 0) adv}[forged z] ≤
      6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        (Q : ℝ≥0∞) * AdvEUF := by
  have h := comp_bound_shared_adv (depth0 P) adv (Sol := Unit) (fun _ _ => false) (fun _ => ())
    0 0 ε p₀ 0 AdvEUF qH Aall
    (fun ℓ hℓ => absurd hℓ (Nat.not_lt_zero ℓ))
    (fun c _ => hcomm_zero (depth0 P) t hauth (mH 1) adv hcor c)
    (fun _ _ => EvalDistEq.rfl) h₂
    (fun _ _ _ => by simp [depth0])
    (fun _ _ Δ _ h hΔ => absurd (of_decide_eq_true h) hΔ)
    hent hp₀ hp3 hshift hq hA
    (fun B => (prEvent_mono_of_support _ _ (fun _ => False) fun b hb h => by
      simp only [msisExp, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
      obtain ⟨_, _, _, _, rfl⟩ := hb
      simp at h).trans (by simp))
    hEUF
  simp only [mul_zero, zero_add] at h
  exact h

/-- **`cor:depth0` (paper.tex): committee signing is depth-0 custody.** Take the depth-0 model with
`Q = Q_K W_adm (1+n_rec) R_key` key slots, one per key-setup run that can complete (`hQ`), the
whole validator set as the committee (its sharing perfect, `h₂`, and unauthorized for at most `t`
corrupt validators, `hauth`, `hcor`). If the real system's forgery probability `pReal` is within
`ε_MPC` of the hybrid's `pIdeal` (`hMPC`) and the hybrid's forgery is a forgery of the model
(`hsel`), then
`pReal ≤ ε_MPC + ε_sim + Q_K W_adm (1+n_rec) R_key · Adv_ML-DSA`,
with `ε_sim = 6 (S A_all)(q_H + 1 + S A_all) ε`.

Named hypotheses: those of `depth0_bound`; `hMPC` (`ε_MPC = ε^Key_MPC + ε^Sign_MPC + ε_share`:
the committee MPC realizes `F^(R_key)_Key` and `F^leak_Sign`, sec:comp, static corruption);
`hsel` (`prop:keybias`: the installed key of each epoch index is one of at most
`W_adm (1+n_rec) R_key` independent run keys whose labels are fixed in advance, under its premises;
the model lets the adversary sign and forge under every run's key, which covers any selection).

Differences from the paper:
* the run guess of `prop:keybias` is the sum over the `Q` slots inside `comp_bound_shared`
  (`KeyBias.guess_sum`), not a uniform guess over `(e, r)`; no installation predicate: every run's
  key is signable;
* "no handover" is an idealized check bit, not the removal of `reshare` from the interface;
  "no tree" is `L_T = 0`; recovery committees are dealings of the same model;
* `ε_MPC` and the selection are not modelled (`hMPC`, `hsel`); static corruption per dealing;
* seats stand for validators (`hcor` counts corrupted seats); the apportionment of `lem:seats`
  and its stake bound are the premise `hcor`;
* the dealt-key variant with `(1-2^{-37.99})^{-1}` in place of `(1+n_rec) R_key` is not built;
  the conditioning on `d = 0` is inside `AD`, and `Adv_ML-DSA` is `simEuf`'s advantage. -/
theorem cor_depth0 (QK Wadm nrec Rkey : ℕ) (hQ : Q = QK * Wadm * (1 + nrec) * Rkey) [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (pReal pIdeal εMPC ε p₀ AdvEUF : ℝ≥0∞) (qH Aall t : ℕ)
    (hMPC : pReal ≤ pIdeal + εMPC)
    (hsel : pIdeal ≤ Pr{let z ← game (depth0 P) (mH 0) adv}[forged z])
    (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hauth : ∀ T d, T.card ≤ t → P.auth₂ T d = false)
    (hcor : adv.IsQueryBoundP AQ.isCor t)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : adv.IsQueryBoundP AQ.isHashAny qH) (hA : adv.IsQueryBoundP AQ.isLaunchAny Aall)
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvEUF) :
    pReal ≤ εMPC + 6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
      ((QK * Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF := by
  have h := depth0_bound P adv ε p₀ AdvEUF qH Aall t h₂ hauth hcor hent hp₀ hp3 hshift hq hA hEUF
  have hc : ((Q : ℕ) : ℝ≥0∞) = ((QK * Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) := by rw [hQ]
  rw [hc] at h
  calc pReal ≤ pIdeal + εMPC := hMPC
    _ ≤ Pr{let z ← game (depth0 P) (mH 0) adv}[forged z] + εMPC := add_le_add hsel le_rfl
    _ ≤ (6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
          ((QK * Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF) + εMPC := add_le_add h le_rfl
    _ = _ := by ring

end LeanGames.Red
