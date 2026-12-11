import LeanGames.CompModel

/-!
# `thm:comp`, `prop:keybias`, `def:corr`: the epoch structure of the composition model

The composition model `CompModel` has `Q` key slots and a cap `L_C` on committees, but no epochs,
recovery committees, `W_adm` or `𝓔`. This file adds that structure, fixed in advance:

* **epoch indices** `Fin L_E`;
* **committees**: for each epoch index `e`, `e`'s own committee (`c = 0`) and recovery committees
  `c = 1, …, nRec e` with `nRec e : Fin (n_rec + 1)`, so at most `n_rec` recovery committees per `e`
  by the type (`def:corr`'s cap, structural here, no hypothesis); `comms` is the set of
  committee labels `(e, c)`, and `LC` its size;
* **key setup**: each committee for `e` runs key setup for `e` at most `R_key` times, runs
  labelled `Fin R_key`; only `e`'s committees run it for `e` (by the labels);
* **installation by rotation**: `Q_K` rotations; rotation `k` selects among the adopted keys of
  the epoch indices in its window `win k`, of at most `W_adm` indices (`installable k (e, c, r)`:
  `e ∈ win k` and `(e, c)` is a committee);
* **`𝓔`**: the union of the windows, fixed in advance (`Eset`).

Results (all hypothesis-free):
* `card_Eset`: `|𝓔| ≤ Q_K W_adm`;
* `installable_index_mem`: every installable key has its epoch index in `𝓔` (`prop:keybias`'s
  premise on installed keys, by construction);
* `mem_cands_iff`, `card_cands_le`: the candidate installed keys (labels `(e, c, r)` with `e ∈ 𝓔`
  and `(e, c)` a committee) are exactly those some rotation may install, and there are at most
  `Q_K W_adm (1 + n_rec) R_key` of them;
* `LC_le`: `L_C ≤ (1 + n_rec) L_E` (`thm:comp`, from `def:corr`'s cap).

Differences from the paper (`def:corr`, `prop:keybias`): the caps `n_rec` and `R_key` hold by the
index types, not derived from the premises that every run needs all `n` members and every
committee for `e` has an honest member, nor from members' ledgers; the windows are fixed in
advance (the paper fixes only `𝓔`; the coordinator's choice of the effective epoch is the choice
of `e` within the window); "adopted" is not modelled (any run of a committee for `e` is a
candidate, a superset of the first completed run).
-/

namespace LeanGames.Epoch

open Finset

/-- The epoch structure, fixed in advance. -/
structure EpochData where
  /-- Number of epochs (`L_E`); epoch indices are `Fin LE`. -/
  LE : ℕ
  /-- Cap on recovery committees per epoch index (`n_rec`, `def:corr`). -/
  nrec : ℕ
  /-- Cap on key-setup runs per committee for one epoch index (`R_key`, `prop:keybias`). -/
  Rkey : ℕ
  /-- Number of installed keys (`Q_K`): one per rotation, or `1` for a static key. -/
  QK : ℕ
  /-- Admission window (`W_adm`, `max_key_age_epochs`). -/
  Wadm : ℕ
  /-- Recovery committees sampled for each epoch index: `nRec e ≤ n_rec` by the type. -/
  nRec : Fin LE → Fin (nrec + 1)
  /-- The epoch indices among whose adopted keys rotation `k` may select. -/
  win : Fin QK → Finset (Fin LE)
  /-- Each window has at most `W_adm` indices. -/
  win_card : ∀ k, (win k).card ≤ Wadm

variable (X : EpochData)

/-- Committee labels `(e, c)`: `c = 0` is epoch `e`'s own committee, `1 ≤ c ≤ nRec e` its
recovery committees. -/
def EpochData.comms : Finset (Fin X.LE × Fin (X.nrec + 1)) :=
  univ.filter fun p => p.2 ≤ X.nRec p.1

/-- The number of committees sampled, recovery committees included (`L_C`). -/
def EpochData.LC : ℕ := X.comms.card

/-- **`L_C ≤ (1 + n_rec) L_E` (`thm:comp`, from `def:corr`'s cap on recovery committees).**
Hypothesis-free: the cap is in the type of `nRec`. -/
theorem LC_le : X.LC ≤ (1 + X.nrec) * X.LE := by
  unfold EpochData.LC EpochData.comms
  refine (card_filter_le _ _).trans ?_
  simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm, Nat.add_comm]

/-- `𝓔`: the epoch indices some rotation may select, fixed in advance (`prop:keybias`). -/
def EpochData.Eset : Finset (Fin X.LE) := univ.biUnion X.win

/-- **`|𝓔| ≤ Q_K W_adm` (`prop:keybias`'s premise on `𝓔`).** -/
theorem card_Eset : X.Eset.card ≤ X.QK * X.Wadm := by
  unfold EpochData.Eset
  refine card_biUnion_le.trans ?_
  calc ∑ k, (X.win k).card ≤ ∑ _k : Fin X.QK, X.Wadm := sum_le_sum fun k _ => X.win_card k
    _ = X.QK * X.Wadm := by simp

/-- A run label `(e, c, r)`: run `r` of committee `c` for epoch index `e`. -/
abbrev Run (X : EpochData) := Fin X.LE × Fin (X.nrec + 1) × Fin X.Rkey

/-- Rotation `k` may install the key of run `x = (e, c, r)`: `e` is in its window and `(e, c)` is
a committee for `e`. -/
def EpochData.installable (k : Fin X.QK) (x : Run X) : Prop :=
  x.1 ∈ X.win k ∧ x.2.1 ≤ X.nRec x.1

/-- The candidate installed keys: runs of committees for epoch indices in `𝓔`. -/
def EpochData.cands : Finset (Run X) :=
  (X.Eset ×ˢ (univ ×ˢ univ)).filter fun x => x.2.1 ≤ X.nRec x.1

/-- **Installed keys' indices lie in `𝓔` (`prop:keybias`'s premise, by construction).** -/
theorem installable_index_mem {k : Fin X.QK} {x : Run X} (h : X.installable k x) :
    x.1 ∈ X.Eset :=
  mem_biUnion.2 ⟨k, mem_univ _, h.1⟩

/-- **The candidates are exactly the keys some rotation may install.** -/
theorem mem_cands_iff (x : Run X) : x ∈ X.cands ↔ ∃ k, X.installable k x := by
  unfold EpochData.cands EpochData.installable EpochData.Eset
  simp only [mem_filter, mem_product, mem_biUnion, mem_univ, true_and, and_true]
  constructor
  · rintro ⟨⟨k, hk⟩, hc⟩; exact ⟨k, hk, hc⟩
  · rintro ⟨k, hk, hc⟩; exact ⟨⟨k, hk⟩, hc⟩

/-- **The number of candidate installed keys is at most `Q_K W_adm (1 + n_rec) R_key`**
(`prop:keybias`: at most `(1 + n_rec) R_key` runs for each `e`, `|𝓔| ≤ Q_K W_adm`). -/
theorem card_cands_le : X.cands.card ≤ X.QK * X.Wadm * (1 + X.nrec) * X.Rkey := by
  unfold EpochData.cands
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
    Nat.add_comm X.nrec 1, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_Eset X))

/-- The number of key slots of the composition model: one per candidate installed key. -/
def EpochData.nCand : ℕ := X.cands.card

/-- Key slot `j` of the composition model is the candidate run `lab j = (e, c, r)`. -/
noncomputable def EpochData.lab : Fin X.nCand ≃ X.cands := X.cands.equivFin.symm

/-- Every key slot is a key some rotation may install, with its epoch index in `𝓔`. -/
theorem lab_installable (j : Fin X.nCand) : ∃ k, X.installable k (X.lab j).1 :=
  (mem_cands_iff X _).1 (X.lab j).2

section Sys
open LeanGames.Comp

variable {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}

/-- The composition model's system with the committee cap set to the epoch structure's `L_C`. -/
def EpochData.sys (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig) :
    Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig :=
  { P with LC := X.LC }

end Sys

end LeanGames.Epoch
