import LeanGames.CompH6
import LeanGames.CompShamir
import LeanGames.CompKeyCheck

/-!
# `thm:comp` (sec-custody.tex): the composition bound

* `comp_bound`: `Pr_{H₀}[forgery] ≤ L_T P_leak + L_C p_comm + Q_K Adv_MSIS(msisBg)
  + Σ_j 6 (S A_j)(q_j + 1 + S A_j) ε + Σ_j Adv(redB j)`, `eq:comp`'s shape with the `H₅` and `H₆`
  terms per key.
* `comp_bound_adv`: with per-key launch bounds summing to at most `A_all`, per-key hash bounds at
  most `q_H`, and advantage bounds for every MSIS and simulated-EUF adversary:
  `L_T P_leak + L_C p_comm + Q_K Adv_MSIS + ε_sim + Q_K Adv_ML-DSA`, with
  `ε_sim = 6 (S A_all)(q_H + 1 + S A_all) ε` (`cor_batch_six`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-- **`thm:comp`, `eq:comp` (composition).** In the hybrid model of the abstract composition model
(`CompModel`), every adversary forges with probability at most
`L_T P_leak + L_C p_comm + Q_K Adv_MSIS(msisBg) + Σ_j 6 (S A_j)(q_j + 1 + S A_j) ε
+ Σ_j Adv_simEuf(redB j)`.

Named hypotheses, each standing for a paper result not proved here:
* `hleak` (`prop:leak` per lifetime, `def:leak`): `Pr_{H₀}[lifetime ℓ's dealing seen by an
  authorized set] ≤ P_leak(F, m)`;
* `hcomm` (`p_comm((F+m)/N)` of `thm:comp`, `def:corr`): `Pr_{H₁}[committee c out of its trust
  model] ≤ p_comm`;
* `h₁`, `h₂` (`lem:priv`, `thm:minority`(a)): the two sharing schemes are perfect (`PerfPriv`;
  `perfPriv_shamir` proves it for Shamir with at most `t` corrupt seats);
* `hhon`, `hsound` (`prop:keycheck`; `KeyCheck.lattice_hyps` proves them for the lattice check);
* `hent`, `hp₀`, `hp3`, `hshift` (the hypotheses of `cor_batch_six`: `lem:minent`, `thm:rej`).
`Adv_MSIS` and `Adv_ML-DSA` are the advantages of explicit reductions in the model's own games
(`msisExp`, `simEuf`).

Differences from the paper (each hop's docstring lists its own):
* the model is abstract: custody lifetimes and committees are single dealings of abstract sharing
  schemes seen by the validators corrupt when they are made; `prop:churn`, placements,
  `F_Beacon`, `F_Redeal` and the tree are inside `deal₁`, `auth₁` and `hleak`;
* `H₅` and `H₆` are applied per key after splitting the forgery by its key (`cor:batch` is for
  one signer), so their terms are sums over keys; `comp_bound_adv` recovers `ε_sim + Q_K Adv_ML-DSA`
  under per-key launch bounds fixed in advance;
* attempt counters are per `(key, μ)`; signing always uses the key drawn by `F_Key`;
* `ε_MPC` and the conditioning factor on `d = 0` are not modelled (`AD` is the conditioned law);
  `W_adm` and the key-setup selection of `prop:keybias` are not modelled (all `Q` keys installed). -/
theorem comp_bound [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    {Sol : Type} (isSol : AM → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ : ℝ≥0∞) (qj Aj : Fin Q → ℕ)
    (hleak : ∀ ℓ < P.LT, Pr{let z ← gameRun P (mH 0) adv}[ℓ ∈ z.2.b1] ≤ Pleak)
    (hcomm : ∀ c < P.LC, Pr{let z ← gameRun P (mH 1) adv}[c ∈ z.2.b2] ≤ pcomm)
    (h₁ : PerfPriv P.deal₁ P.auth₁ P.see₁) (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hhon : ∀ A s, s ∈ support P.SD → P.kcheck A s 0 = true)
    (hsound : ∀ A s Δ, s ∈ support P.SD → P.kcheck A s Δ = true → Δ ≠ 0 → isSol A (sol Δ) = true)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : ∀ j, adv.IsQueryBoundP (AQ.isHashAt j) (qj j))
    (hA : ∀ j, adv.IsQueryBoundP (AQ.isLaunchAt j) (Aj j)) :
    Pr{let z ← game P (mH 0) adv}[forged z] ≤
      P.LT * Pleak + P.LC * pcomm +
        (Q : ℝ≥0∞) * Pr{let b ← msisExp P isSol (msisBg P sol adv)}[b = true] +
        ∑ j, 6 * ((P.S * Aj j : ℕ) : ℝ≥0∞) * ((qj j + 1 + P.S * Aj j : ℕ) : ℝ≥0∞) * ε +
        ∑ j, Pr{let b ← simEuf P (redB P j adv)}[b = true] := by
  -- `H₀ → H₄`: the chain
  have hchain : Pr{let z ← game P (mH 0) adv}[forged z] ≤ Pr{let z ← game P (mH 4) adv}[forged z] +
      (tv (game P (mH 0) adv) (game P (mH 1) adv) + tv (game P (mH 1) adv) (game P (mH 2) adv) +
        tv (game P (mH 2) adv) (game P (mH 3) adv) + tv (game P (mH 3) adv) (game P (mH 4) adv)) := by
    have h := prEvent_chain (fun n => game P (mH n) adv) 4 forged
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    exact h
  have h01 := hop_H1 P adv Pleak hleak
  have h12 := hop_H2 P adv pcomm hcomm
  have h23 := tv_eq_zero_of_evalDistEq (hop_H3 P h₁ h₂ adv)
  have h34 := hop_H4 P isSol sol adv hhon hsound
  -- `H₄ = H₄'`, split by key
  rw [game_ghost] at hchain h34
  have hsplit := KeyBias.guess_sum (game P (mH 5) adv) forged Prod.fst
  -- per key: `H₅` then `H₆`
  have hkey : ∀ j, Pr{let z ← game P (mH 5) adv}[forged z ∧ z.1 = j] ≤
      6 * ((P.S * Aj j : ℕ) : ℝ≥0∞) * ((qj j + 1 + P.S * Aj j : ℕ) : ℝ≥0∞) * ε +
        Pr{let b ← simEuf P (redB P j adv)}[b = true] := by
    intro j
    rw [← (G5real_eq P j adv).prEvent_eq]
    let _ : MeasurableSpace (Fin Q × Msg × Sig × Bool) := ⊤
    refine (prEvent_le_prEvent_add_measureETVDist _ (G5sim P j adv) _ measurable_from_top).trans ?_
    rw [add_comm]
    exact add_le_add (hop_H5 P j adv hent hp₀ hp3 hshift (hq j) (hA j)) (hop_H6 P j adv)
  have h5 : Pr{let z ← game P (mH 5) adv}[forged z] ≤
      ∑ j, 6 * ((P.S * Aj j : ℕ) : ℝ≥0∞) * ((qj j + 1 + P.S * Aj j : ℕ) : ℝ≥0∞) * ε +
        ∑ j, Pr{let b ← simEuf P (redB P j adv)}[b = true] := by
    rw [← hsplit, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hkey j
  refine hchain.trans ?_
  rw [h23, add_zero]
  calc Pr{let z ← game P (mH 5) adv}[forged z] + (tv (game P (mH 0) adv) (game P (mH 1) adv) +
          tv (game P (mH 1) adv) (game P (mH 2) adv) + tv (game P (mH 3) adv) (game P (mH 5) adv))
      ≤ (∑ j, 6 * ((P.S * Aj j : ℕ) : ℝ≥0∞) * ((qj j + 1 + P.S * Aj j : ℕ) : ℝ≥0∞) * ε +
          ∑ j, Pr{let b ← simEuf P (redB P j adv)}[b = true]) + (P.LT * Pleak + P.LC * pcomm +
          (Q : ℝ≥0∞) * Pr{let b ← msisExp P isSol (msisBg P sol adv)}[b = true]) :=
        add_le_add h5 (add_le_add (add_le_add h01 h12) h34)
    _ = _ := by ring

/-- **`thm:comp`, `eq:comp`, with advantages.** Under per-key launch bounds summing to at most
`A_all` and per-key hash bounds at most `q_H`, and with `Adv_MSIS` and `Adv_ML-DSA` bounding every
adversary of `msisExp` and `simEuf`:
`Pr[forgery] ≤ L_T P_leak + L_C p_comm + Q_K Adv_MSIS + ε_sim + Q_K Adv_ML-DSA` with
`ε_sim = 6 (S A_all)(q_H + 1 + S A_all) ε`.

Hypotheses: as `comp_bound`; `hAall`, `hqH` (the adversary's budgets; the per-key split of
`A_all` fixed in advance is a restriction of the paper's adversary); `hMSIS`, `hEUF` (definitions
of `Adv_MSIS` and `Adv_ML-DSA` as bounds over all adversaries of the model's games).

Differences from the paper: as `comp_bound`. -/
theorem comp_bound_adv [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    {Sol : Type} (isSol : AM → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ AdvMSIS AdvMLDSA : ℝ≥0∞) (qj Aj : Fin Q → ℕ) (qH Aall : ℕ)
    (hleak : ∀ ℓ < P.LT, Pr{let z ← gameRun P (mH 0) adv}[ℓ ∈ z.2.b1] ≤ Pleak)
    (hcomm : ∀ c < P.LC, Pr{let z ← gameRun P (mH 1) adv}[c ∈ z.2.b2] ≤ pcomm)
    (h₁ : PerfPriv P.deal₁ P.auth₁ P.see₁) (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hhon : ∀ A s, s ∈ support P.SD → P.kcheck A s 0 = true)
    (hsound : ∀ A s Δ, s ∈ support P.SD → P.kcheck A s Δ = true → Δ ≠ 0 → isSol A (sol Δ) = true)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : ∀ j, adv.IsQueryBoundP (AQ.isHashAt j) (qj j))
    (hA : ∀ j, adv.IsQueryBoundP (AQ.isLaunchAt j) (Aj j))
    (hAall : ∑ j, Aj j ≤ Aall) (hqH : ∀ j, qj j ≤ qH)
    (hMSIS : ∀ B : AM → ProbComp Sol, Pr{let b ← msisExp P isSol B}[b = true] ≤ AdvMSIS)
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvMLDSA) :
    Pr{let z ← game P (mH 0) adv}[forged z] ≤
      P.LT * Pleak + P.LC * pcomm + (Q : ℝ≥0∞) * AdvMSIS +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        (Q : ℝ≥0∞) * AdvMLDSA := by
  refine (comp_bound P adv isSol sol Pleak pcomm ε p₀ qj Aj hleak hcomm h₁ h₂ hhon hsound hent
    hp₀ hp3 hshift hq hA).trans ?_
  refine add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (hMSIS _)))
    (sum_eps_le P.S qH Aall Aj qj ε hAall hqH)) ?_
  calc ∑ j, Pr{let b ← simEuf P (redB P j adv)}[b = true] ≤ ∑ _j : Fin Q, AdvMLDSA :=
        Finset.sum_le_sum fun j _ => hEUF _
    _ = (Q : ℝ≥0∞) * AdvMLDSA := by simp

end LeanGames.Comp
