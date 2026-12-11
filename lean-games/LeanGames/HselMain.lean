import LeanGames.HselGame
import LeanGames.RedMinority

/-!
# `cor:depth0` and `thm:minority`(c) without `hsel`

* `HQ.isCor`, `HQ.isHashAny`, `HQ.isLaunchAny`: the hybrid adversary's corruption, hash and launch
  queries; `selAdv_bound`: the wrapped adversary `selAdv bad advH` has the same budgets (the
  wrapper's `pub` queries count for none of them).
* `cor_depth0_nohsel`, `minority_c_nohsel`: `Red.cor_depth0` and `Red.minority_c` with `hsel`
  discharged by `Hsel.hsel_le`: the `ε_MPC` step now lands in the selective-abort hybrid
  `gameH`, and the corruption, hash and launch budgets are those of the hybrid adversary.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp Finset
open scoped ENNReal

namespace LeanGames.Hsel

open LeanGames.Comp LeanGames.Rej LeanGames.Batch LeanGames.Red

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}

/-- Corruption queries of the hybrid adversary. -/
def HQ.isCor : HQ Q Msg W Sec Vld → Prop
  | .corrupt _ => True
  | _ => False

/-- Hash queries of the hybrid adversary, on any key. -/
def HQ.isHashAny : HQ Q Msg W Sec Vld → Prop
  | .sig _ (.hash _ _) => True
  | _ => False

/-- Launches of the hybrid adversary, on any key. -/
def HQ.isLaunchAny : HQ Q Msg W Sec Vld → Prop
  | .sig _ (.launch _) => True
  | _ => False

instance : DecidablePred (HQ.isCor (Q := Q) (Msg := Msg) (W := W) (Sec := Sec) (Vld := Vld)) :=
  fun t => by cases t <;> simp only [HQ.isCor] <;> infer_instance

instance : DecidablePred (HQ.isHashAny (Q := Q) (Msg := Msg) (W := W) (Sec := Sec) (Vld := Vld)) :=
  fun t => by
    rcases t with _ | ⟨k, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp only [HQ.isHashAny] <;>
      infer_instance

instance : DecidablePred (HQ.isLaunchAny (Q := Q) (Msg := Msg) (W := W) (Sec := Sec) (Vld := Vld)) :=
  fun t => by
    rcases t with _ | ⟨k, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp only [HQ.isLaunchAny] <;>
      infer_instance

variable [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

/-- One wrapper step makes at most one query, to the same slot's oracle (or `pub`), so a model
predicate that agrees with a hybrid predicate on forwarded queries and ignores `pub` is charged at
most as the hybrid query is. -/
lemma wrap_step (bad : AM → Bool) (p : AQ Q Msg W Sec Vld → Prop) [DecidablePred p]
    (pH : HQ Q Msg W Sec Vld → Prop) [DecidablePred pH] (hpub : ∀ i, ¬ p (.pub i))
    (hcoin : ∀ n, p (.coin n) → pH (.coin n)) (hsig : ∀ k u, p (.sig k u) → pH (.sig k u))
    (hcor : ∀ v, p (.corrupt v) → pH (.corrupt v)) (hcust : ∀ k, p (.custody k) → pH (.custody k))
    (hresh : ∀ k Δ, p (.reshare k Δ) → pH (.reshare k Δ))
    (q : HQ Q Msg W Sec Vld) (h : HSt Q) :
    ((wrap (C := C) (Z := Z) (Tv := Tv) (V₁ := V₁) (V₂ := V₂) (Opn := Opn) bad q).run h).IsQueryBoundP p
      (if pH q then 1 else 0) := by
  cases q with
  | coin n =>
    simp only [wrap, aq, StateT.run_mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    intro hp; simp [hcoin n hp]
  | sig k u =>
    by_cases hk : h.installed k = true
    · simp only [wrap, aq, StateT.run_mk, hk, ite_true, isQueryBoundP_map_iff,
        isQueryBoundP_query_iff]
      intro hp; simp [hsig k u hp]
    · simp [wrap, hk]
  | corrupt v =>
    simp only [wrap, aq, StateT.run_mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    intro hp; simp [hcor v hp]
  | custody k =>
    simp only [wrap, aq, StateT.run_mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    intro hp; simp [hcust k hp]
  | reshare k Δ =>
    simp only [wrap, aq, StateT.run_mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    intro hp; simp [hresh k Δ hp]
  | openRun i =>
    simp only [wrap, aq, StateT.run_mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    intro hp; exact absurd hp (hpub i)
  | complete i =>
    simp only [wrap, aq, StateT.run_mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    intro hp; exact absurd hp (hpub i)
  | install i => simp [wrap]

/-- The wrapped adversary has the hybrid adversary's budget for any such predicate pair. -/
lemma selAdv_bound (bad : AM → Bool) (p : AQ Q Msg W Sec Vld → Prop) [DecidablePred p]
    (pH : HQ Q Msg W Sec Vld → Prop) [DecidablePred pH] (hpub : ∀ i, ¬ p (.pub i))
    (hcoin : ∀ n, p (.coin n) → pH (.coin n)) (hsig : ∀ k u, p (.sig k u) → pH (.sig k u))
    (hcor : ∀ v, p (.corrupt v) → pH (.corrupt v)) (hcust : ∀ k, p (.custody k) → pH (.custody k))
    (hresh : ∀ k Δ, p (.reshare k Δ) → pH (.reshare k Δ))
    (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {m : ℕ}
    (hm : advH.IsQueryBoundP pH m) : (selAdv bad advH).IsQueryBoundP p m :=
  (isQueryBoundP_map_iff _ _ _).2 (IsQueryBoundP.simulateQ_run_StateT_of_step hm
    (fun q h => wrap_step bad p pH hpub hcoin hsig hcor hcust hresh q h) _)

/-- Corruption budget transfers to the wrapped adversary. -/
lemma selAdv_cor (bad : AM → Bool)
    (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {m : ℕ}
    (hm : advH.IsQueryBoundP HQ.isCor m) : (selAdv bad advH).IsQueryBoundP AQ.isCor m :=
  selAdv_bound bad _ _ (fun _ => by simp [AQ.isCor]) (fun _ h => by simp [AQ.isCor] at h)
    (fun _ _ h => by simp [AQ.isCor] at h) (fun _ _ => by simp [HQ.isCor])
    (fun _ h => by simp [AQ.isCor] at h) (fun _ _ h => by simp [AQ.isCor] at h) advH hm

/-- Hash budget transfers to the wrapped adversary. -/
lemma selAdv_hash (bad : AM → Bool)
    (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {m : ℕ}
    (hm : advH.IsQueryBoundP HQ.isHashAny m) : (selAdv bad advH).IsQueryBoundP AQ.isHashAny m :=
  selAdv_bound bad _ _ (fun _ => by simp [AQ.isHashAny]) (fun _ h => by simp [AQ.isHashAny] at h)
    (fun _ u h => by cases u <;> simp_all [AQ.isHashAny, HQ.isHashAny])
    (fun _ h => by simp [AQ.isHashAny] at h) (fun _ h => by simp [AQ.isHashAny] at h)
    (fun _ _ h => by simp [AQ.isHashAny] at h) advH hm

/-- Launch budget transfers to the wrapped adversary. -/
lemma selAdv_launch (bad : AM → Bool)
    (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) {m : ℕ}
    (hm : advH.IsQueryBoundP HQ.isLaunchAny m) :
    (selAdv bad advH).IsQueryBoundP AQ.isLaunchAny m :=
  selAdv_bound bad _ _ (fun _ => by simp [AQ.isLaunchAny])
    (fun _ h => by simp [AQ.isLaunchAny] at h)
    (fun _ u h => by cases u <;> simp_all [AQ.isLaunchAny, HQ.isLaunchAny])
    (fun _ h => by simp [AQ.isLaunchAny] at h) (fun _ h => by simp [AQ.isLaunchAny] at h)
    (fun _ _ h => by simp [AQ.isLaunchAny] at h) advH hm

/-- **`cor:depth0` (paper.tex) without `hsel`.** As `Red.cor_depth0`, with the selection step of
`prop:keybias` proved: the adversary `advH` attacks the selective-abort hybrid `gameH` (one key-setup
run per slot, `Q = Q_K W_adm (1+n_rec) R_key` runs, opening, completion with the bad-seed rule
`bad`, installation, signing and forgery under installed runs only), the real system is within
`ε_MPC` of that hybrid (`hMPC`), and `advH` makes at most `t` corruption, `q_H` hash and `A_all`
launch queries. Then
`pReal ≤ ε_MPC + 6 (S A_all)(q_H + 1 + S A_all) ε + Q_K W_adm (1+n_rec) R_key · Adv_ML-DSA`.

Proof: `hsel_le` (hybrid ≤ model on `selAdv bad advH`), the budgets via `selAdv_cor`,
`selAdv_hash`, `selAdv_launch`, then `Red.cor_depth0`.

Named hypotheses: those of `Red.cor_depth0` except `hsel` and `pIdeal`; `hMPC` now names the
hybrid's forgery probability; the query budgets are on the hybrid adversary.

Differences from the paper: those of `Red.cor_depth0` (except that the selection is no longer a
hypothesis) and of `hsel_le`: keys from the conditioned `kgen` at time 0 (with `d > 0` as `bad`
the discards are vacuous; the unconditioned key and the conditioning factor are not built here),
any completed run installable, custody and committees not gated by installation, the run count
`hQ` an input (`Epoch.card_cands_le` derives it from the epoch structure, not composed here). -/
theorem cor_depth0_nohsel (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)
    (QK Wadm nrec Rkey : ℕ) (hQ : Q = QK * Wadm * (1 + nrec) * Rkey) [NeZero Q]
    (bad : AM → Bool)
    (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (pReal εMPC ε p₀ AdvEUF : ℝ≥0∞) (qH Aall t : ℕ)
    (hMPC : pReal ≤ Pr{let z ← gameH (depth0 P) (mH 0) bad advH}[forged z] + εMPC)
    (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hauth : ∀ T d, T.card ≤ t → P.auth₂ T d = false)
    (hcor : advH.IsQueryBoundP HQ.isCor t)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : advH.IsQueryBoundP HQ.isHashAny qH) (hA : advH.IsQueryBoundP HQ.isLaunchAny Aall)
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvEUF) :
    pReal ≤ εMPC + 6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
      ((QK * Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF :=
  cor_depth0 P QK Wadm nrec Rkey hQ (selAdv bad advH) pReal _ εMPC ε p₀ AdvEUF qH Aall t hMPC
    (hsel_le (depth0 P) (mH 0) bad advH) h₂ hauth (selAdv_cor bad advH hcor) hent hp₀ hp3 hshift
    (selAdv_hash bad advH hq) (selAdv_launch bad advH hA) hEUF

end LeanGames.Hsel

namespace LeanGames.Hsel

open LeanGames.Comp LeanGames.Rej LeanGames.Batch LeanGames.Red

variable {Q : ℕ} {Msg W C Z St AM Tv D₁ V₁ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] {n L : ℕ}

/-- **`thm:minority`(c) (paper.tex) without `hsel`.** As `Red.minority_c`, with the selection step
proved by `hsel_le`: the `ε_MPC` step lands in the selective-abort hybrid `gameH` of the Shamir
committee model at depth 0 (`depth0 (committee P x t)`, one key-setup run per slot,
`Q = W_adm (1+n_rec) R_key`), and the ideal adversary `advH` has at most `t` corruption, `q_H` hash
and `A_all` launch queries. Then a coalition of at most `t` of `n = 2t+1` seats outputs a valid
signature on a message no honest member entered with probability at most
`ε_MPC + 6 (S A_all)(q_H + 1 + S A_all) ε + W_adm (1+n_rec) R_key · Adv_ML-DSA`.

Named hypotheses: those of `Red.minority_c` except `hsel` and `pIdeal`; `hMPC` names the hybrid's
forgery probability; the budgets are on the hybrid adversary.

Differences from the paper: those of `Red.minority_c` (except the selection) and of `hsel_le`
(conditioned keys at time 0, `bad` vacuous for `d > 0`, any completed run installable, custody and
committees not gated by installation, the run count `hQ` an input). -/
theorem minority_c_nohsel (t : ℕ) (hn : n = 2 * t + 1) (x : Fin n → F)
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (P : Sys Msg W C Z St AM Tv (Fin L → F) (Fin n) D₁ V₁ (Fin n → Fin L → F)
      (Fin n → Option (Fin L → F)) Opn Sig)
    (Wadm nrec Rkey : ℕ) (hQ : Q = Wadm * (1 + nrec) * Rkey) [NeZero Q] (bad : AM → Bool)
    (advH : OracleComp (hspec Q Msg W C Z AM Tv (Fin L → F) (Fin n) V₁
      (Fin n → Option (Fin L → F)) Opn) (Fin Q × Msg × Sig))
    {Ωr : Type} (real : ProbComp Ωr) (valid launched : Ωr → Prop) (entered : Ωr → Fin n → Prop)
    (corR : Ωr → Finset (Fin n))
    (hagree : ∀ z ∈ support real, launched z → ∀ i, entered z i)
    (hcorR : ∀ z ∈ support real, #(corR z) ≤ t)
    (εMPC ε p₀ AdvEUF : ℝ≥0∞) (qH Aall : ℕ)
    (hMPC : Pr{let z ← real}[valid z ∧ ¬ launched z] ≤
      Pr{let z ← gameH (depth0 (committee P x t)) (mH 0) bad advH}[forged z] + εMPC)
    (hcor : advH.IsQueryBoundP HQ.isCor t)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : advH.IsQueryBoundP HQ.isHashAny qH) (hA : advH.IsQueryBoundP HQ.isLaunchAny Aall)
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvEUF) :
    Pr{let z ← real}[valid z ∧ ∀ i ∉ corR z, ¬ entered z i] ≤
      εMPC + 6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF :=
  minority_c t hn x hx h0 P Wadm nrec Rkey hQ (selAdv bad advH) real valid launched entered corR
    hagree hcorR _ εMPC ε p₀ AdvEUF qH Aall hMPC
    (hsel_le (depth0 (committee P x t)) (mH 0) bad advH) (selAdv_cor bad advH hcor) hent hp₀ hp3
    hshift (selAdv_hash bad advH hq) (selAdv_launch bad advH hA) hEUF

end LeanGames.Hsel
