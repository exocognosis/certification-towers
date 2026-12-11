import LeanGames.EpochModel
import LeanGames.MultiCompMain

/-!
# `thm:comp` with epochs, recovery committees, `W_adm` and `𝓔`: `Epoch.comp_bound_epochs`

The composition model (`CompModel`) is instantiated on the epoch structure of `EpochModel`:
* its key slots are the candidate installed keys, `Q = |cands|`, slot `j` being the run
  `lab j = (e, c, r)` (run `r` of committee `c` for an epoch index `e ∈ 𝓔`);
* its committee cap is the epoch structure's `L_C` (`EpochData.sys`).

`comp_bound_shared`'s hops `H₁`–`H₆` are reused unchanged; its guesses over key slots (`msisBg`
for `H₄`, `KeyBias.guess_sum` over `redBS j` for `H₆`) become guesses over the run labels
`(e, c, r)`, the guess of `prop:keybias`, so the factor on the MSIS and ML-DSA terms is the number
of candidates, at most `Q_K W_adm (1 + n_rec) R_key` (`card_cands_le`), and `L_C ≤ (1+n_rec) L_E`
(`LC_le`).
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Epoch

open LeanGames.Rej LeanGames.Batch LeanGames.Comp

variable {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

/-- **The guess over run labels (`prop:keybias`, `guess_sum` over `(e, c, r)`).** Splitting a
forgery event by the run label `lab (a z)` of the key slot it is claimed under: the sum over
candidate runs is the forgery probability. This is the split `comp_bound_shared` uses for `H₆`
(`KeyBias.guess_sum` over slots), read through the labelling `lab`.

Differences from the paper (`prop:keybias`): the labels are the model's candidates (`EpochModel`),
not the runs of the paper's `F^(R_key)`; abstract in the game. -/
theorem guess_runs (X : EpochData) [NeZero X.nCand] {Ω : Type} (real : ProbComp Ω)
    (fg : Ω → Prop) (a : Ω → Fin X.nCand) :
    ∑ x : X.cands, Pr{let z ← real}[fg z ∧ X.lab (a z) = x] = Pr{let z ← real}[fg z] := by
  rw [← KeyBias.guess_sum real fg a, ← Equiv.sum_comp X.lab]
  simp only [Equiv.apply_eq_iff_eq]

/-- **`thm:comp` with the epoch structure, `eq:comp` with the factor of `prop:keybias`.**
In the composition model whose key slots are the candidate installed keys of the epoch structure
`X` (runs `(e, c, r)` with `e ∈ 𝓔`, `c` among `e`'s committee and its `≤ n_rec` recovery
committees, `r < R_key`) and whose committee cap is `X`'s `L_C`, every adversary making at most
`q_H` hash queries and `A_all` launches in total forges with probability at most
`L_T P_leak + (1+n_rec) L_E p_comm + Q_K W_adm (1+n_rec) R_key Adv_MSIS + ε_sim
  + Q_K W_adm (1+n_rec) R_key Adv_ML-DSA`, with `ε_sim = 6 (S A_all)(q_H + 1 + S A_all) ε`.

Proof: `comp_bound_shared_adv` at `Q = |cands|` (its guesses over slots are the guess over run
labels), then `card_cands_le` and `LC_le`. If there are no candidates the adversary cannot name a
key, and the forgery probability is `0`.

Named hypotheses, each standing for a paper result not proved here (as `comp_bound_shared_adv`):
`hleak` (`prop:leak`, `P_leak`); `hcomm` (`p_comm`, `H₂`); `h₁`, `h₂` (`lem:priv`,
`thm:minority`(a)); `hhon`, `hsound` (`prop:keycheck`); `hent`, `hp₀`, `hp3`, `hshift`
(`lem:minent`, `thm:rej`, the hypotheses of `cor:batch`); `hMSIS`, `hEUF` (the definitions of
`Adv_MSIS` and `Adv_ML-DSA` as bounds over all adversaries of `msisExp` and `simEuf`).

Differences from the paper (`thm:comp`, `prop:keybias`, `def:corr`), beyond those of
`comp_bound_shared` and `EpochModel`:
* the adversary may sign under, and claim a forgery under, every candidate key, not only installed
  ones (an over-approximation in its favour; no reduction from a game with installation is
  proved); keys of epoch indices outside `𝓔` are not in the model (the paper keeps them, played by
  the reduction as in the real game, and its abort event is restricted to `𝓔`);
* the epoch structure acts on the game only through the number of key slots and `L_C`: which
  committee holds which key, and that key setup for `e` is run only by `e`'s committees, are not
  tracked by the game's `reshare` queries;
* the factor is on the advantages for the model's `AD`, still conditioned on `d = 0`; the paper's
  `prop:keybias` has an unconditioned FIPS 204 key with bad-seed discards (`KeyBias.keybias_msis`,
  `keybias_euf`, not composed here) and drops the conditioning factor; `ε_MPC^Key` is absent;
* the premises "every run needs all `n` members" and "an honest member in every committee for `e`"
  are not used: the run cap holds by the label types. -/
theorem comp_bound_epochs (X : EpochData) (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)
    (adv : OracleComp (aspec X.nCand Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin X.nCand × Msg × Sig))
    {Sol : Type} (isSol : AM → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ AdvMSIS AdvMLDSA : ℝ≥0∞) (qH Aall : ℕ)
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
    (hMSIS : ∀ B : AM → ProbComp Sol, Pr{let b ← msisExp P isSol B}[b = true] ≤ AdvMSIS)
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvMLDSA) :
    Pr{let z ← game (X.sys P) (mH 0) adv}[forged z] ≤
      P.LT * Pleak + ((1 + X.nrec) * X.LE : ℕ) * pcomm +
        ((X.QK * X.Wadm * (1 + X.nrec) * X.Rkey : ℕ) : ℝ≥0∞) * AdvMSIS +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((X.QK * X.Wadm * (1 + X.nrec) * X.Rkey : ℕ) : ℝ≥0∞) * AdvMLDSA := by
  rcases Nat.eq_zero_or_pos X.nCand with h0 | hpos
  · -- no candidate key: the adversary cannot name one
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z _ _ => by
      have := z.1.isLt; omega]
    exact bot_le
  have : NeZero X.nCand := ⟨Nat.pos_iff_ne_zero.1 hpos⟩
  have hb := comp_bound_shared_adv (X.sys P) adv isSol sol Pleak pcomm ε p₀ AdvMSIS AdvMLDSA qH Aall
    hleak hcomm h₁ h₂ hhon hsound hent hp₀ hp3 hshift hq hA hMSIS hEUF
  refine hb.trans ?_
  have hQ : (X.nCand : ℝ≥0∞) ≤ ((X.QK * X.Wadm * (1 + X.nrec) * X.Rkey : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.2 (card_cands_le X)
  have hL : ((X.sys P).LC : ℝ≥0∞) ≤ ((1 + X.nrec) * X.LE : ℕ) := Nat.cast_le.2 (LC_le X)
  gcongr
  all_goals exact le_rfl

end LeanGames.Epoch
