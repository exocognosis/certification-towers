import LeanGames.KeyBiasPlant
import LeanGames.RejMain

/-!
# `prop:keybias`: the run guess, abstract in the challenge game

A real game outputs `z : Ω` with a forgery event `forged z` and the label `a z : Fin M` of the
run whose key the forgery verifies under. A reduction guesses `j` uniformly and runs a planted
game `plant j` in which the challenge sits in run `j`. When every planted game is distributed
as the real game (`hplant`, discharged by `plant_core` in `KeyBiasGame`):

* `guess_sum`: `Σ_j Pr[forged ∧ a = j] = Pr[forged]` (the local form of `guess_sum` of
  `CertTowers.Conditioning`).
* `guess_view`: `(j, z)` in the planted game is distributed as an independent uniform `j` and
  the real `z`.
* `guess_eq`: `Pr[forged ∧ a = j]` in the reduction is exactly `Pr[forged] / M`.
* `guess_adv`: for any challenge win event implied by `forged ∧ a = j`,
  `Pr[forged] ≤ M · Adv_B`.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.KeyBias

variable {M : ℕ} [NeZero M] {Ω : Type}

/-- **`guess_sum` (`prop:keybias`).** Splitting the forgery event by the label of the run whose
key it verifies under.

Differences from the paper (`prop:keybias`): abstract in the games; the labels `(e, r)` are
`Fin M` with `M` standing for `Q_K W_adm (1+n_rec) R_key` (the epoch-index guess is folded into
the label); the ideal `F^(R_key)`, `ε_MPC^Key` and corruption (static or adaptive) live in the
games that discharge `hplant`, not here. -/
theorem guess_sum (real : ProbComp Ω) (forged : Ω → Prop) (a : Ω → Fin M) :
    ∑ j, Pr{let z ← real}[forged z ∧ a z = j] = Pr{let z ← real}[forged z] := by
  classical
  rw [Finset.sum_congr rfl fun j _ => prEvent_eq_tsum_ite real fun z => forged z ∧ a z = j,
    prEvent_eq_tsum_ite real forged,
    ← tsum_fintype (L := SummationFilter.unconditional (Fin M)), ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  by_cases hf : forged z
  · simp only [hf, true_and, if_true, eq_comm (a := a z)]
    exact tsum_ite_eq (a z) _
  · simp [hf]

/-- The reduction's guess and simulated outcome. -/
def guessed (plant : Fin M → ProbComp Ω) : ProbComp (Fin M × Ω) := do
  let j ← $ᵗ Fin M
  let z ← plant j
  pure (j, z)

/-- **The guess is independent of the view (`prop:keybias`).** If every planted game is
distributed as the real game, the pair `(j, z)` is distributed as an independent uniform `j`
and the real outcome `z`.

Differences from the paper (`prop:keybias`): abstract in the games; the labels `(e, r)` are
`Fin M` with `M` standing for `Q_K W_adm (1+n_rec) R_key` (the epoch-index guess is folded into
the label); the ideal `F^(R_key)`, `ε_MPC^Key` and corruption (static or adaptive) live in the
games that discharge `hplant`, not here. -/
theorem guess_view (real : ProbComp Ω) (plant : Fin M → ProbComp Ω)
    (hplant : ∀ j, plant j =ᵈ real) :
    guessed plant =ᵈ (do let j ← $ᵗ Fin M; let z ← real; pure (j, z)) :=
  EvalDistEq.bind_right _ fun j => EvalDistEq.bind_left (hplant j) _

/-- **The run guess for a fixed `j` (`prop:keybias`).** The reduction with guess `j` sees a
forgery under run `j`'s key with exactly the real `Pr[forged ∧ a = j]`.

Differences from the paper (`prop:keybias`): abstract in the games; the labels `(e, r)` are
`Fin M` with `M` standing for `Q_K W_adm (1+n_rec) R_key` (the epoch-index guess is folded into
the label); the ideal `F^(R_key)`, `ε_MPC^Key` and corruption (static or adaptive) live in the
games that discharge `hplant`, not here. -/
theorem guess_fixed (real : ProbComp Ω) (plant : Fin M → ProbComp Ω) (forged : Ω → Prop)
    (a : Ω → Fin M) (hplant : ∀ j, plant j =ᵈ real) (j : Fin M) :
    Pr{let z ← plant j}[forged z ∧ a z = j] = Pr{let z ← real}[forged z ∧ a z = j] :=
  (hplant j).prEvent_eq fun z => forged z ∧ a z = j

/-- **The run guess, exactly (`prop:keybias`).** If every planted game is distributed as the real
game, the probability that the forgery verifies under the guessed run's key is exactly
`Pr[forged] / M`, the paper's `Pr[a=(e,r) ∧ forgery] = Pr[forgery]/M`.

Differences from the paper (`prop:keybias`): abstract in the games; the labels `(e, r)` are
`Fin M` with `M` standing for `Q_K W_adm (1+n_rec) R_key` (the epoch-index guess is folded into
the label); the ideal `F^(R_key)`, `ε_MPC^Key` and corruption (static or adaptive) live in the
games that discharge `hplant`, not here. -/
theorem guess_eq (real : ProbComp Ω) (plant : Fin M → ProbComp Ω) (forged : Ω → Prop)
    (a : Ω → Fin M) (hplant : ∀ j, plant j =ᵈ real) :
    Pr{let w ← guessed plant}[forged w.2 ∧ a w.2 = w.1] =
      (M : ℝ≥0∞)⁻¹ * Pr{let z ← real}[forged z] := by
  unfold guessed
  rw [prEvent_bind_eq_tsum]
  have hj : ∀ j, Pr{let w ← (plant j >>= fun z => pure (j, z))}[forged w.2 ∧ a w.2 = w.1] =
      Pr{let z ← real}[forged z ∧ a z = j] := fun j => by
    rw [LeanGames.Rej.prEvent_bind_pure']
    exact guess_fixed real plant forged a hplant j
  simp only [hj, SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fin]
  rw [ENNReal.tsum_mul_left, tsum_fintype, guess_sum]

/-- **The reduction's advantage (`prop:keybias`).** For a challenge win event `win j z` of the
reduction with guess `j` and simulated outcome `z` that holds whenever the forgery verifies under
run `j`'s key, `Pr[forged] ≤ M · Pr[win]`, i.e. `Adv_B ≥ Pr[forged] / M`.

Differences from the paper (`prop:keybias`): abstract in the games; the labels `(e, r)` are
`Fin M` with `M` standing for `Q_K W_adm (1+n_rec) R_key` (the epoch-index guess is folded into
the label); the ideal `F^(R_key)`, `ε_MPC^Key` and corruption (static or adaptive) live in the
games that discharge `hplant`, not here.
The win event is on the simulated outcome only: linking it to the challenge game's own win
(an MSIS solution, a fresh EUF-CMA forgery) is the hypothesis `hemb`, so this adds nothing beyond
`guess_eq` until `hemb` is discharged (`H_1`–`H_6` of `thm:comp`, the forwarding argument). -/
theorem guess_adv (real : ProbComp Ω) (plant : Fin M → ProbComp Ω) (forged : Ω → Prop)
    (a : Ω → Fin M) (hplant : ∀ j, plant j =ᵈ real) (win : Fin M → Ω → Prop)
    (hemb : ∀ j z, forged z → a z = j → win j z) :
    Pr{let z ← real}[forged z] ≤ (M : ℝ≥0∞) * Pr{let w ← guessed plant}[win w.1 w.2] := by
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hMt : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  calc Pr{let z ← real}[forged z]
      = (M : ℝ≥0∞) * ((M : ℝ≥0∞)⁻¹ * Pr{let z ← real}[forged z]) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hM0 hMt, one_mul]
    _ = (M : ℝ≥0∞) * Pr{let w ← guessed plant}[forged w.2 ∧ a w.2 = w.1] := by
        rw [guess_eq real plant forged a hplant]
    _ ≤ (M : ℝ≥0∞) * Pr{let w ← guessed plant}[win w.1 w.2] :=
        mul_le_mul' le_rfl (prEvent_mono _ _ _ fun w h => hemb w.1 w.2 h.1 h.2)

end LeanGames.KeyBias
