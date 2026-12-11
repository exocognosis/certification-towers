import LeanGames.RedDepth0
import LeanGames.CompShamir

/-!
# `thm:minority`(c) (paper.tex): a corrupt seat minority cannot sign

* `perfPriv_shamirV`: the key vector shared coefficientwise, each coefficient by degree-`t` Shamir
  with its own randomness, is a perfect scheme for at most `t` seats (`thm:minority`(a) for the
  key vector, from `shamir_bijective`, the core of `perfPriv_shamir`).
* `committee P x t`: the model's committee sharing set to that scheme, seats as validators.
* `hagree_unlaunched`: under H-agree, with at most `t` of `2t+1` seats corrupt, a message no
  honest member entered was never launched.
* `minority_c`: a coalition of at most `t` seats outputs a valid signature on a message no honest
  member entered with probability at most `ε_MPC + ε_sim + W_adm (1+n_rec) R_key · Adv`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp Finset
open scoped ENNReal

namespace LeanGames.Red

open LeanGames.Comp LeanGames.Rej LeanGames.Batch LeanGames.Comp.Shamir

section ShamirV

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- Coefficientwise degree-`t` Shamir dealing of a key vector `s : Fin L → F` to `n` seats at
points `x`; seat `i` receives the vector of its shares. Each coefficient has its own uniform
randomness. -/
def dealV {n t L : ℕ} (x : Fin n → F) (s : Fin L → F) : ProbComp (Fin n → Fin L → F) :=
  (fun a i l => share (Fin.cons (s l) (a l) : Fin (t + 1) → F) (x i)) <$>
    ($ᵗ (Fin L → Fin t → F))

/-- Authorized: more than `t` seats. -/
def authV {n L : ℕ} (t : ℕ) (T : Finset (Fin n)) (_ : Fin n → Fin L → F) : Bool :=
  decide (t < #T)

/-- The corrupt seats' share vectors. -/
def seeV {n L : ℕ} (T : Finset (Fin n)) (d : Fin n → Fin L → F) : Fin n → Option (Fin L → F) :=
  fun i => if i ∈ T then some (d i) else none

/-- **`thm:minority`(a) for the key vector.** For seats at distinct nonzero points and `t ≤ n`, the
coefficientwise Shamir sharing with authorized = "more than `t` seats" satisfies `PerfPriv`: the
share vectors of at most `t` seats have one distribution for every key.

Differences from the paper: none beyond `perfPriv_shamir`'s (seats stand for validators); the
paper's "extension to the key vector on paper" is this theorem. -/
theorem perfPriv_shamirV {n t L : ℕ} (x : Fin n → F) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (htn : t ≤ n) :
    PerfPriv (Sec := Fin L → F) (dealV (t := t) x) (authV t) seeV := by
  intro T s
  by_cases hT : t < #T
  · have hw : wview (authV (F := F) (L := L) t) seeV T = fun _ => none := by
      funext d; simp [wview, authV, hT]
    rw [hw]
    exact (EvalDistEq.map_const _ _).trans (EvalDistEq.map_const _ _).symm
  · obtain ⟨T', hTT', -, hT'⟩ := Finset.exists_subsuperset_card_eq (subset_univ T)
      (not_lt.1 hT) (by simpa using htn)
    let e := T'.orderIsoOfFin hT'
    let y : Fin t → F := fun i => x (e i)
    have hy : Function.Injective y := fun i j h =>
      e.injective (Subtype.ext (hx h))
    have hy0 : ∀ i, y i ≠ 0 := fun i => h0 _
    let g : (Fin L → Fin t → F) → Option (Fin n → Option (Fin L → F)) := fun v => some fun i =>
      if h : i ∈ T then some (fun l => v l (e.symm ⟨i, hTT' h⟩)) else none
    let f : (Fin L → F) → (Fin L → Fin t → F) → (Fin L → Fin t → F) :=
      fun sec a l => shares y (sec l) (a l)
    have hw : ∀ sec : Fin L → F, wview (authV (F := F) t) seeV T <$> dealV (t := t) x sec =
        g <$> (f sec <$> ($ᵗ (Fin L → Fin t → F))) := by
      intro sec
      simp only [dealV, Functor.map_map]
      congr 1
      funext a
      simp only [wview, authV, hT, decide_false, Bool.false_eq_true, ↓reduceIte, g, f,
        Option.some.injEq]
      funext i
      simp only [seeV, shares, y]
      split_ifs with hi
      · simp
      · rfl
    have hb : ∀ sec, Function.Bijective (f sec) := fun sec => by
      refine ⟨fun a b h => funext fun l => (shamir_bijective hy hy0 (sec l)).1 (congrFun h l),
        fun v => ?_⟩
      choose a ha using fun l => (shamir_bijective hy hy0 (sec l)).2 (v l)
      exact ⟨a, funext ha⟩
    rw [hw s, hw 0]
    exact evalDistEq_map ((SampleableType.map_uniformSample_evalDistEq_of_bijective (hb s)).trans
      (SampleableType.map_uniformSample_evalDistEq_of_bijective (hb 0)).symm) g

end ShamirV

/-! ## H-agree -/

/-- **H-agree (`thm:minority`(c), first claim).** If the MPC releases a signature on `μ` only when
every member entered `μ` (`hag`), and no honest member (seat outside the coalition `cor`) entered
`μ`, then, with at most `t` of `n = 2t+1` seats corrupt, `μ` was never launched. -/
theorem hagree_unlaunched {n t : ℕ} (hn : n = 2 * t + 1) (cor : Finset (Fin n)) (hc : #cor ≤ t)
    (launched : Prop) (entered : Fin n → Prop) (hag : launched → ∀ i, entered i)
    (hnot : ∀ i ∉ cor, ¬ entered i) : ¬ launched := by
  intro hl
  have : ∃ i, i ∉ cor := by
    by_contra h
    push_neg at h
    have hu : cor = univ := eq_univ_of_forall h
    have := card_univ (α := Fin n)
    rw [← hu, Fintype.card_fin] at this
    omega
  obtain ⟨i, hi⟩ := this
  exact hnot i hi (hag hl i)

/-! ## The reduction -/

variable {Q : ℕ} {Msg W C Z St AM Tv D₁ V₁ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] {n L : ℕ}

/-- The model with its committee sharing set to coefficientwise degree-`t` Shamir over the `n`
seats at points `x` (`thm:minority`'s committee; seats stand for validators). -/
def committee
    (P : Sys Msg W C Z St AM Tv (Fin L → F) (Fin n) D₁ V₁ (Fin n → Fin L → F)
      (Fin n → Option (Fin L → F)) Opn Sig) (x : Fin n → F) (t : ℕ) :
    Sys Msg W C Z St AM Tv (Fin L → F) (Fin n) D₁ V₁ (Fin n → Fin L → F)
      (Fin n → Option (Fin L → F)) Opn Sig :=
  { P with deal₂ := dealV (t := t) x, auth₂ := authV t, see₂ := seeV }

/-- **`thm:minority`(c) (paper.tex): a corrupt seat minority cannot sign.** A committee of
`n = 2t+1` seats at distinct nonzero points holds the key vector coefficientwise by degree-`t`
Shamir (`committee P x t`, depth 0). In the real protocol (`real`), the coalition holds at most `t`
seats (`hcorR`), and H-agree holds (`hagree`: a launched message was entered by every member).
Then the probability that the coalition outputs a valid signature on a message no honest member
entered is at most
`ε_MPC + 6 (S A_all)(q_H + 1 + S A_all) ε + W_adm (1+n_rec) R_key · Adv_ML-DSA`,
i.e. the paper's `Adv ≥ (ε - ε_MPC - ε_sim) / (W_adm (1+n_rec) R_key)`.

Proved here: H-agree turns the event into "valid and never launched" (`hagree_unlaunched`); the
perfect privacy of the coalition's shares (`perfPriv_shamirV`) and the absence of authorized
views (`hcomm_zero`) discharge `H₂`, `H₃`; `H₅`, `H₆` and the run guess come from
`comp_bound_shared` at depth 0 (`depth0_bound`) with `Q = W_adm (1+n_rec) R_key` slots.

Named hypotheses: `hMPC` (`ε_MPC`, sec:comp: realization of `F^(R_key)_Key` and
`F^leak_Sign` by the malicious-with-abort MPC, `ε_share` included, static corruption, with the
attempt cap enforced by the members); `hsel` (`prop:keybias`, under its premises for each epoch
index: the key is one of at most `W_adm (1+n_rec) R_key` independent run keys with labels fixed in
advance; the model lets the adversary sign and forge under every run's key); `hcor` (the ideal
adversary corrupts at most `t` seats, the same coalition bound as `hcorR`); `hent`, `hp₀`, `hp3`,
`hshift` (`lem:minent`, `thm:rej`, via `cor:batch` and `lem:otheropen`); `hEUF` (the definition of
`Adv_ML-DSA` as a bound over all `simEuf` adversaries).

Differences from the paper:
* the real protocol is abstract (`real`, with predicates for validity, launch and entry); its link
  to the model is `hMPC` and `hsel`, not modelled;
* `Adv_ML-DSA` is `simEuf`'s advantage (signing queries answered by `Sim_batch`, as after `H₅`),
  not `EUF-CMA^{+t₀}`'s; the run guess is the sum over slots (`KeyBias.guess_sum`);
* "no handover" and "no tree" as in `cor_depth0`; seats stand for validators;
* the dealt-key variant (`(1-2^{-37.99})^{-1}` in place of `(1+n_rec) R_key`) is not built;
  `W_adm = 1` is not built and `n_rec` is an assumption, as in the paper. -/
theorem minority_c (t : ℕ) (hn : n = 2 * t + 1) (x : Fin n → F) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0)
    (P : Sys Msg W C Z St AM Tv (Fin L → F) (Fin n) D₁ V₁ (Fin n → Fin L → F)
      (Fin n → Option (Fin L → F)) Opn Sig)
    (Wadm nrec Rkey : ℕ) (hQ : Q = Wadm * (1 + nrec) * Rkey) [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv (Fin L → F) (Fin n) V₁ (Fin n → Option (Fin L → F))
      Opn) (Fin Q × Msg × Sig))
    {Ωr : Type} (real : ProbComp Ωr) (valid launched : Ωr → Prop) (entered : Ωr → Fin n → Prop)
    (corR : Ωr → Finset (Fin n))
    (hagree : ∀ z ∈ support real, launched z → ∀ i, entered z i)
    (hcorR : ∀ z ∈ support real, #(corR z) ≤ t)
    (pIdeal εMPC ε p₀ AdvEUF : ℝ≥0∞) (qH Aall : ℕ)
    (hMPC : Pr{let z ← real}[valid z ∧ ¬ launched z] ≤ pIdeal + εMPC)
    (hsel : pIdeal ≤ Pr{let z ← game (depth0 (committee P x t)) (mH 0) adv}[forged z])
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
    Pr{let z ← real}[valid z ∧ ∀ i ∉ corR z, ¬ entered z i] ≤
      εMPC + 6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF := by
  have h₂ : PerfPriv (committee P x t).deal₂ (committee P x t).auth₂ (committee P x t).see₂ :=
    perfPriv_shamirV x hx h0 (by omega)
  have hauth : ∀ T d, #T ≤ t → (committee P x t).auth₂ T d = false := fun T d hT => by
    simp only [committee, authV, decide_eq_false_iff_not, not_lt]
    exact hT
  have hb := depth0_bound (committee P x t) adv ε p₀ AdvEUF qH Aall t h₂ hauth hcor hent hp₀ hp3
    hshift hq hA hEUF
  have hc : ((Q : ℕ) : ℝ≥0∞) = ((Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) := by rw [hQ]
  rw [hc] at hb
  have hwin : Pr{let z ← real}[valid z ∧ ∀ i ∉ corR z, ¬ entered z i] ≤
      Pr{let z ← real}[valid z ∧ ¬ launched z] :=
    prEvent_mono_of_support _ _ _ fun z hz h =>
      ⟨h.1, hagree_unlaunched hn (corR z) (hcorR z hz) (launched z) (entered z)
        (hagree z hz) h.2⟩
  calc Pr{let z ← real}[valid z ∧ ∀ i ∉ corR z, ¬ entered z i]
      ≤ pIdeal + εMPC := hwin.trans hMPC
    _ ≤ Pr{let z ← game (depth0 (committee P x t)) (mH 0) adv}[forged z] + εMPC :=
        add_le_add hsel le_rfl
    _ ≤ (6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
          ((Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF) + εMPC := add_le_add hb le_rfl
    _ = _ := by ring

/-- **`cor:depth0` with the Shamir committee.** `cor_depth0` for the whole validator set as one
committee of `n = 2t+1` seats holding the key vector by coefficientwise degree-`t` Shamir
(`committee P x t`): its perfect privacy (`perfPriv_shamirV`) and the absence of an authorized
view for at most `t` corrupt seats are proved, not assumed.

Named hypotheses and differences: as `cor_depth0`, without `h₂` and `hauth`. -/
theorem cor_depth0_shamir (t : ℕ) (hn : n = 2 * t + 1) (x : Fin n → F) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0)
    (P : Sys Msg W C Z St AM Tv (Fin L → F) (Fin n) D₁ V₁ (Fin n → Fin L → F)
      (Fin n → Option (Fin L → F)) Opn Sig)
    (QK Wadm nrec Rkey : ℕ) (hQ : Q = QK * Wadm * (1 + nrec) * Rkey) [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv (Fin L → F) (Fin n) V₁ (Fin n → Option (Fin L → F))
      Opn) (Fin Q × Msg × Sig))
    (pReal pIdeal εMPC ε p₀ AdvEUF : ℝ≥0∞) (qH Aall : ℕ)
    (hMPC : pReal ≤ pIdeal + εMPC)
    (hsel : pIdeal ≤ Pr{let z ← game (depth0 (committee P x t)) (mH 0) adv}[forged z])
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
  have h₂ : PerfPriv (committee P x t).deal₂ (committee P x t).auth₂ (committee P x t).see₂ :=
    perfPriv_shamirV x hx h0 (by omega)
  have hauth : ∀ T d, #T ≤ t → (committee P x t).auth₂ T d = false := fun T d hT => by
    simp only [committee, authV, decide_eq_false_iff_not, not_lt]
    exact hT
  exact cor_depth0 (committee P x t) QK Wadm nrec Rkey hQ adv pReal pIdeal εMPC ε p₀ AdvEUF qH
    Aall t hMPC hsel h₂ hauth hcor hent hp₀ hp3 hshift hq hA hEUF

end LeanGames.Red
