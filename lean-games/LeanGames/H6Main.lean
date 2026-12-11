import LeanGames.H6Stmsis
import LeanGames.EpochMain

/-!
# `thm:comp` with `H₆` reduced to MLWE and SelfTargetMSIS

* `simEuf_le`: for every adversary `B` of `simEuf` (the game of `H₆` from the point where signing is
  simulated), `Pr[B wins] ≤ (1 − δ)⁻¹ (Adv_MLWE + Adv_STMSIS)`: lookup → query
  (`lookup_le_query`), `d = 0` (`cond_le_factor`), MLWE (`real_le_unif`), SelfTargetMSIS
  (`hop_stmsis`).
* `comp_bound_full`: `comp_bound_shared_adv` with `Adv_ML-DSA` replaced by `Adv_MLWE + Adv_STMSIS`
  and `Adv_MSIS` taken for FIPS 204's unconditioned `A`, both multiplied by the key-guess factor
  `Q_K` and the `d = 0` factor `(1 − 2^{-37.99})⁻¹`.
* `comp_bound_full_epochs`: the same on `Epoch.comp_bound_epochs`, with the factor
  `Q_K W_adm (1 + n_rec) R_key`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Zv Hn : Type} {short : Zv → Bool}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn (MLSig C Zv Hn short))

/-- **`Adv_ML-DSA` from MLWE and SelfTargetMSIS (`thm:comp`, `H₆`; [KLS18], [Barbosa et al. 2023,
Lemma 7]).** With ML-DSA-shaped verification (`hver`) and the game's `A` the conditioning of
`AD₀` on `d = 0` (`hc`, `Pr[d > 0] ≤ δ`), every adversary of `simEuf` wins with probability at
most `(1 − δ)⁻¹ (Adv_MLWE + Adv_STMSIS)`:
`simEuf` (lookup) `≤` verification by query (`lookup_le_query`) `≤ (1 − δ)⁻¹ Pr_{G_real}`
(`cond_le_factor`) `≤ (1 − δ)⁻¹ (Pr_{G_unif} + Adv_MLWE(B))` (`real_le_unif`, the game reads only
`(A, t)`) `≤ (1 − δ)⁻¹ (Adv_STMSIS(B') + Adv_MLWE(B))` (`hop_stmsis`).

Named hypotheses: `hMLWE`, `hST` (the definitions of `Adv_MLWE`, `Adv_STMSIS` as bounds over all
adversaries of `mlweAdv` and `stVf`; `stmsis_link` derives `hST` from the textbook form under the
named hypothesis `hlink`, [KLS18]).

Differences from the paper: Barbosa et al.'s no-message reduction is not needed (the game already
simulates signing from `(A, t)`; a forgery is at an unprogrammed point by `prog_inv`); `W` is
abstract; shortness is carried by the signature type. -/
theorem simEuf_le (Wf : AM × Tv → C → Zv → Hn → W) (hver : P.verPt = mlVerPt Wf)
    (AD₀ : ProbComp AM) (good : AM → Prop) [DecidablePred good] (hc : IsCond P.AD AD₀ good)
    (δ : ℝ≥0∞) (hδ : Pr{let A ← AD₀}[¬ good A] ≤ δ) (TU : ProbComp Tv)
    (AdvMLWE AdvSTMSIS : ℝ≥0∞)
    (hMLWE : ∀ D : AM × Tv → ProbComp Bool, mlweAdv AD₀ P.SD P.tOf TU D ≤ AdvMLWE)
    (hST : ∀ B' : AM × Tv → OracleComp (hspec Msg W C) (Msg × (C × Zv × Hn)),
      Pr{let b ← stVf AD₀ TU short Wf B'}[b = true] ≤ AdvSTMSIS)
    (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × MLSig C Zv Hn short)) :
    Pr{let b ← simEuf P B}[b = true] ≤ (1 - δ)⁻¹ * (AdvMLWE + AdvSTMSIS) := by
  have h1 : Pr{let b ← simEuf P B}[b = true] ≤
      Pr{let b ← pkReal P P.AD >>= eufQAt P B}[b = true] := by
    rw [simEuf_reads_pk]
    exact prEvent_bind_mono _ _ _ _ _ fun pk => lookup_le_query P B pk
  have h2 : Pr{let b ← pkReal P P.AD >>= eufQAt P B}[b = true] ≤
      (1 - δ)⁻¹ * Pr{let b ← gReal P AD₀ B}[b = true] := by
    have := cond_le_factor P.AD AD₀ good hc δ hδ
      (fun A => do let s ← P.SD; eufQAt P B (A, P.tOf A s)) (· = true)
    simpa only [pkReal, gReal, kgen, withAD, bind_assoc, pure_bind] using this
  refine h1.trans (h2.trans (mul_le_mul' le_rfl ((real_le_unif P AD₀ TU B).trans ?_)))
  rw [add_comm]
  exact add_le_add (hMLWE _) ((hop_stmsis P Wf hver AD₀ TU B).trans (hST _))

/-- **`thm:comp`, `eq:comp`, with `H₆` reduced to MLWE and SelfTargetMSIS.** In the composition
model with ML-DSA-shaped verification, every adversary making at most `q_H` hash queries and
`A_all` launches in total forges with probability at most
`L_T P_leak + L_C p_comm + Q_K (1 − 2^{-37.99})⁻¹ Adv_MSIS + ε_sim
  + Q_K (1 − 2^{-37.99})⁻¹ (Adv_MLWE + Adv_STMSIS)`,
`ε_sim = 6 (S A_all)(q_H + 1 + S A_all) ε`, the advantages taken for FIPS 204's unconditioned
`A ← AD₀` and uniform `t ← TU`.

Named hypotheses: those of `comp_bound_shared` (`hleak`: `prop:leak`; `hcomm`: `p_comm`; `h₁`,
`h₂`: `lem:priv`, `thm:minority`(a); `hhon`, `hsound`: `prop:keycheck`; `hent`, `hp₀`, `hp3`,
`hshift`: `lem:minent`, `thm:rej`); `hd0`: `Pr[d > 0] ≤ 2^{-37.99}` (`rem:badseeds`); `hMSIS`,
`hMLWE`, `hST`: the definitions of `Adv_MSIS`, `Adv_MLWE`, `Adv_STMSIS` (verification form; the
textbook link is `stmsis_link`, [KLS18]) as bounds over all adversaries.

Differences from the paper (`thm:comp`, `H₄`, `H₆`): as `comp_bound_shared`; `Adv_ML-DSA` is not a
hypothesis any more but `(1 − 2^{-37.99})⁻¹ (Adv_MLWE + Adv_STMSIS)` (`simEuf_le`); the `d = 0`
factor multiplies both advantage terms (the paper folds it into the definitions of `Adv_MSIS` and
`Adv_ML-DSA`); `W`, the encodings and `UseHint` are abstract; the textbook SelfTargetMSIS on
`[A | t₁·2^d | I]` enters only through `stmsis_link`'s named hypothesis. -/
theorem comp_bound_full [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
      (Fin Q × Msg × MLSig C Zv Hn short))
    {Sol : Type} (isSol : AM → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ AdvMSIS AdvMLWE AdvSTMSIS : ℝ≥0∞) (qH Aall : ℕ)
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
    (hq : adv.IsQueryBoundP AQ.isHashAny qH) (hA : adv.IsQueryBoundP AQ.isLaunchAny Aall)
    (Wf : AM × Tv → C → Zv → Hn → W) (hver : P.verPt = mlVerPt Wf)
    (AD₀ : ProbComp AM) (good : AM → Prop) [DecidablePred good] (hc : IsCond P.AD AD₀ good)
    (hd0 : Pr{let A ← AD₀}[¬ good A] ≤ (2 : ℝ≥0∞) ^ (-37.99 : ℝ)) (TU : ProbComp Tv)
    (hMSIS : ∀ B : AM → ProbComp Sol,
      Pr{let b ← msisExp (withAD P AD₀) isSol B}[b = true] ≤ AdvMSIS)
    (hMLWE : ∀ D : AM × Tv → ProbComp Bool, mlweAdv AD₀ P.SD P.tOf TU D ≤ AdvMLWE)
    (hST : ∀ B' : AM × Tv → OracleComp (hspec Msg W C) (Msg × (C × Zv × Hn)),
      Pr{let b ← stVf AD₀ TU short Wf B'}[b = true] ≤ AdvSTMSIS) :
    Pr{let z ← game P (mH 0) adv}[forged z] ≤
      P.LT * Pleak + P.LC * pcomm +
        (Q : ℝ≥0∞) * ((1 - (2 : ℝ≥0∞) ^ (-37.99 : ℝ))⁻¹ * AdvMSIS) +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        (Q : ℝ≥0∞) * ((1 - (2 : ℝ≥0∞) ^ (-37.99 : ℝ))⁻¹ * (AdvMLWE + AdvSTMSIS)) :=
  comp_bound_shared_adv P adv isSol sol Pleak pcomm ε p₀ _ _ qH Aall hleak hcomm h₁ h₂ hhon
    hsound hent hp₀ hp3 hshift hq hA
    (fun B => (msis_cond P isSol AD₀ good hc _ hd0 B).trans (mul_le_mul' le_rfl (hMSIS B)))
    (fun B => simEuf_le P Wf hver AD₀ good hc _ hd0 TU AdvMLWE AdvSTMSIS hMLWE hST B)

/-- **`thm:comp` with epochs (`Epoch.comp_bound_epochs`) and `H₆` reduced to MLWE and
SelfTargetMSIS.** As `comp_bound_full`, with key slots the candidate installed keys of the epoch
structure `X`: the factor on both advantage terms is `Q_K W_adm (1 + n_rec) R_key` times
`(1 − 2^{-37.99})⁻¹`, and `L_C ≤ (1 + n_rec) L_E`.

Named hypotheses and differences from the paper: as `Epoch.comp_bound_epochs` and
`comp_bound_full`. -/
theorem comp_bound_full_epochs (X : Epoch.EpochData)
    (adv : OracleComp (aspec X.nCand Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
      (Fin X.nCand × Msg × MLSig C Zv Hn short))
    {Sol : Type} (isSol : AM → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ AdvMSIS AdvMLWE AdvSTMSIS : ℝ≥0∞) (qH Aall : ℕ)
    (hleak : ∀ ℓ < P.LT, Pr{let z ← gameRun (X.sys P) (mH 0) adv}[ℓ ∈ z.2.b1] ≤ Pleak)
    (hcomm : ∀ c < X.LC, Pr{let z ← gameRun (X.sys P) (mH 1) adv}[c ∈ z.2.b2] ≤ pcomm)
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
    (hq : adv.IsQueryBoundP AQ.isHashAny qH) (hA : adv.IsQueryBoundP AQ.isLaunchAny Aall)
    (Wf : AM × Tv → C → Zv → Hn → W) (hver : P.verPt = mlVerPt Wf)
    (AD₀ : ProbComp AM) (good : AM → Prop) [DecidablePred good] (hc : IsCond P.AD AD₀ good)
    (hd0 : Pr{let A ← AD₀}[¬ good A] ≤ (2 : ℝ≥0∞) ^ (-37.99 : ℝ)) (TU : ProbComp Tv)
    (hMSIS : ∀ B : AM → ProbComp Sol,
      Pr{let b ← msisExp (withAD P AD₀) isSol B}[b = true] ≤ AdvMSIS)
    (hMLWE : ∀ D : AM × Tv → ProbComp Bool, mlweAdv AD₀ P.SD P.tOf TU D ≤ AdvMLWE)
    (hST : ∀ B' : AM × Tv → OracleComp (hspec Msg W C) (Msg × (C × Zv × Hn)),
      Pr{let b ← stVf AD₀ TU short Wf B'}[b = true] ≤ AdvSTMSIS) :
    Pr{let z ← game (X.sys P) (mH 0) adv}[forged z] ≤
      P.LT * Pleak + ((1 + X.nrec) * X.LE : ℕ) * pcomm +
        ((X.QK * X.Wadm * (1 + X.nrec) * X.Rkey : ℕ) : ℝ≥0∞) *
          ((1 - (2 : ℝ≥0∞) ^ (-37.99 : ℝ))⁻¹ * AdvMSIS) +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((X.QK * X.Wadm * (1 + X.nrec) * X.Rkey : ℕ) : ℝ≥0∞) *
          ((1 - (2 : ℝ≥0∞) ^ (-37.99 : ℝ))⁻¹ * (AdvMLWE + AdvSTMSIS)) :=
  Epoch.comp_bound_epochs X P adv isSol sol Pleak pcomm ε p₀ _ _ qH Aall hleak hcomm h₁ h₂ hhon
    hsound hent hp₀ hp3 hshift hq hA
    (fun B => (msis_cond P isSol AD₀ good hc _ hd0 B).trans (mul_le_mul' le_rfl (hMSIS B)))
    (fun B => simEuf_le P Wf hver AD₀ good hc _ hd0 TU AdvMLWE AdvSTMSIS hMLWE hST B)

end LeanGames.Comp
