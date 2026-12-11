import LeanGames.CompH12

/-!
# `thm:comp`, hop `H₃` (shares)

* `PerfPriv`: an abstract perfect sharing scheme: for every corrupt set `T`, the view of `T`
  withheld when `T` is authorized (`none`), else `see T d`, has the same distribution for every
  secret.
* `hop_H3`: in `H₂` (both withholding switches on), dealing `0` in place of the key (custody and
  committee sharings alike) leaves the game's distribution unchanged.
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

/-- The view of a corrupt set `T` that the withholding hybrids give: `none` if `T` is
authorized, else `see T d`. -/
def wview {Vld D V : Type} (auth : Finset Vld → D → Bool) (see : Finset Vld → D → V)
    (T : Finset Vld) (d : D) : Option V :=
  if auth T d then none else some (see T d)

/-- **Perfect privacy (`lem:priv`, `thm:minority`(a)).** A sharing scheme `(deal, auth, see)` is
perfect if, for every corrupt set `T`, the withheld view of `T` has the same distribution for every
secret as for `0`. -/
def PerfPriv {Sec Vld D V : Type} [Zero Sec] (deal : Sec → ProbComp D)
    (auth : Finset Vld → D → Bool) (see : Finset Vld → D → V) : Prop :=
  ∀ (T : Finset Vld) (x : Sec), (wview auth see T <$> deal x) =ᵈ (wview auth see T <$> deal 0)

lemma evalDistEq_map {α β : Type} {mx my : ProbComp α} (h : mx =ᵈ my) (f : α → β) :
    f <$> mx =ᵈ f <$> my := by
  simp only [map_eq_bind_pure_comp]
  exact h.bind_left _

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

lemma wview_isNone {Vld D V : Type} (auth : Finset Vld → D → Bool) (see : Finset Vld → D → V)
    (T : Finset Vld) (d : D) : (wview auth see T d).isNone = auth T d := by
  unfold wview; cases auth T d <;> rfl

/-- A lifetime with withholding on is a function of the withheld view. -/
lemma custRun_w1 (md : Mode) (hw : md.w1 = true) (x : Sec) (s : CSt Q Msg W C Z Sec Vld) :
    custRun P md x s = if s.nT < P.LT then
      (fun o => (o, { s with
          nT := s.nT + 1
          b1 := if o.isNone then insert s.nT s.b1 else s.b1 })) <$>
        (wview P.auth₁ P.see₁ s.cor <$> P.deal₁ (if md.zero then 0 else x))
      else pure (none, s) := by
  unfold custRun
  by_cases hT : s.nT < P.LT
  · simp only [hT, ↓reduceIte]
    rw [Functor.map_map, map_eq_bind_pure_comp]
    refine bind_congr fun d => ?_
    simp only [Function.comp_apply, wview_isNone, hw, Bool.true_and]
    rfl
  · simp only [hT, ↓reduceIte]

/-- A handover with withholding on is a function of the withheld view. -/
lemma reshRun_w2 (md : Mode) (hw : md.w2 = true) (k : Fin Q) (key : Key AM Tv Sec) (Δ : Sec)
    (s : CSt Q Msg W C Z Sec Vld) :
    reshRun P md k key Δ s = if s.nC < P.LC then
      (fun o => (some (P.kopen key.1.1 Δ,
          if md.ideal then decide (Δ = 0) else P.kcheck key.1.1 key.2 Δ, o), { s with
          nC := s.nC + 1
          b2 := if o.isNone then insert s.nC s.b2 else s.b2
          b4 := if (md.ghost && P.kcheck key.1.1 key.2 Δ && decide (Δ ≠ 0) && (s.b4 k).isNone)
            = true then Function.update s.b4 k (some Δ) else s.b4 })) <$>
        (wview P.auth₂ P.see₂ s.cor <$> P.deal₂ (if md.zero then 0 else key.2 + Δ))
      else pure (none, s) := by
  unfold reshRun
  by_cases hT : s.nC < P.LC
  · simp only [hT, ↓reduceIte]
    rw [Functor.map_map, map_eq_bind_pure_comp]
    refine bind_congr fun d => ?_
    simp only [Function.comp_apply, wview_isNone, hw, Bool.true_and]
    rfl
  · simp only [hT, ↓reduceIte]

/-- **`H₃` (shares), `thm:comp`.** With both withholding switches on (`H₂`), replacing every dealt
secret (the key in custody dealings, the key plus the deviation in committee dealings) by `0`
leaves the game's distribution unchanged, given perfect privacy of both schemes.

Hypotheses `h₁`, `h₂` (`PerfPriv`): the abstract perfect-privacy property of `lem:priv` for the
tree sharing and of `thm:minority`(a) for the committee sharing; `perfPriv_shamir` instantiates it
for degree-`t` Shamir with at most `t` corrupt seats.

Differences from the paper:
* the view of each dealing is that of the validators corrupt when it is made, given in one piece
  (static per dealing, as `def:corr` makes committee shares); the paper's adaptive extension of
  `lem:priv` (a perfect scheme's view has the probability of the final unauthorized set's
  shares) is not needed and not proved;
* the replacement is by a sharing of `0` with the scheme's own randomness and placement law, as in
  the paper; `prop:churn`'s replacements are inside `deal₁`;
* no abort mid-game: an authorized set's view is withheld (`H₁`, `H₂`). -/
theorem hop_H3 (h₁ : PerfPriv P.deal₁ P.auth₁ P.see₁) (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    game P (mH 2) adv =ᵈ game P (mH 3) adv := by
  rw [game_eq, game_eq]
  refine EvalDistEq.bind_right _ fun keys => ?_
  have h := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (impl P (mH 2) keys) (impl P (mH 3) keys) id ?_ (advF P adv) CSt.init
  · simp only [Prod.map_id, id_map, id] at h
    simp only [StateT.run'_eq]
    exact evalDistEq_map h Prod.fst
  · intro t s
    simp only [Prod.map_id, id_map, id]
    cases t with
    | custody k =>
      rw [impl_custody, impl_custody, custRun_w1 P _ rfl, custRun_w1 P _ rfl]
      by_cases hT : s.nT < P.LT
      · simp only [hT, ↓reduceIte]
        exact evalDistEq_map (by simpa [mH] using h₁ s.cor (keys k).2) _
      · simp only [hT, ↓reduceIte]; exact EvalDistEq.rfl
    | reshare k Δ =>
      rw [impl_reshare, impl_reshare, reshRun_w2 P _ rfl, reshRun_w2 P _ rfl]
      by_cases hT : s.nC < P.LC
      · simp only [hT, ↓reduceIte, mH]
        exact evalDistEq_map (by simpa using h₂ s.cor ((keys k).2 + Δ)) _
      · simp only [hT, ↓reduceIte]; exact EvalDistEq.rfl
    | _ => exact EvalDistEq.rfl

end LeanGames.Comp
