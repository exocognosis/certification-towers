import LeanGames.QBranch

/-!
# The step schedule of the `G₀ / G₁` games as a reprogramming distinguisher

Pure index arithmetic for `LeanGames.QRejGhhm`. A schedule `σ : Sched` fixes the units' order
`uord` and slots, the number of hash queries `qH`, an enumeration `e` of the attempts and the
unit `uOf i` of each attempt. The steps `0, …, Tl` are laid out in blocks:

* slot block `n = 0, …, qH` (length `Bk`): for each unit `u` (position `j` in `uord`) a unit
  block of length `B1 = 4 nI + 2`, used only if `slot u = n`: `V u` (offset `0`), for each
  attempt `i` of `u` the four steps "sample, prepare query, query, finish" (offsets
  `1 + 4 e i + 0…3`), and the functionality's step (offset `4 nI + 1`); then `U n`, then hash
  query `n` (if `n < qH`);
* step `Tl`: the final rotation of the measurement.

`lay k` is the event at step `k`; `kI i`, `sI u`, `uS u`, `aI n` are the positions of attempt
`i`'s sampling, unit `u`'s functionality step, unit `u`'s block start, and `U n`.
-/

set_option linter.unusedSectionVars false

namespace QROM

namespace QRejG

/-- The events of the schedule. -/
inductive Ev (Un I : Type*) where
  | idle
  | vU (u : Un)
  | rep (i : I)
  | prp (i : I)
  | sq (i : I)
  | fin (i : I)
  | sgn (u : Un)
  | uA (n : ℕ)
  | aq (n : ℕ)
  | rot
  deriving DecidableEq

/-- A schedule. -/
structure Sched (Un I : Type*) [DecidableEq Un] where
  uord : List Un
  slot : Un → ℕ
  qH : ℕ
  nI : ℕ
  e : I ≃ Fin nI
  uOf : I → Un
  nodup : uord.Nodup
  mem : ∀ u, u ∈ uord
  slot_le : ∀ u, slot u ≤ qH

theorem lex2 {q n n' o o' : ℕ} (ho : o < q) (ho' : o' < q) :
    n * q + o < n' * q + o' ↔ n < n' ∨ n = n' ∧ o < o' := by
  constructor
  · intro h
    rcases lt_trichotomy n n' with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by subst h1; omega⟩
    · exfalso
      have : (n' + 1) * q ≤ n * q := Nat.mul_le_mul_right q h1
      rw [Nat.succ_mul] at this
      omega
  · rintro (h1 | ⟨rfl, h2⟩)
    · have : (n + 1) * q ≤ n' * q := Nat.mul_le_mul_right q h1
      rw [Nat.succ_mul] at this
      omega
    · omega

namespace Sched

variable {Un I : Type*} [DecidableEq Un] [DecidableEq I] (σ : Sched Un I)

def nU : ℕ := σ.uord.length
def B1 : ℕ := 4 * σ.nI + 2
def Bk : ℕ := σ.nU * σ.B1 + 2
def Tl : ℕ := (σ.qH + 1) * σ.Bk
def pos (n j r : ℕ) : ℕ := n * σ.Bk + j * σ.B1 + r
def idx (u : Un) : ℕ := σ.uord.idxOf u
def uS (u : Un) : ℕ := σ.pos (σ.slot u) (σ.idx u) 0
def kI (i : I) : ℕ := σ.pos (σ.slot (σ.uOf i)) (σ.idx (σ.uOf i)) (1 + 4 * σ.e i)
def sI (u : Un) : ℕ := σ.pos (σ.slot u) (σ.idx u) (4 * σ.nI + 1)
def aI (n : ℕ) : ℕ := σ.pos n σ.nU 0

/-- Valid offsets `(j, r)` inside a slot block. -/
def Valid (j r : ℕ) : Prop := (j < σ.nU ∧ r < σ.B1) ∨ (j = σ.nU ∧ r < 2)

theorem idx_lt (u : Un) : σ.idx u < σ.nU := List.idxOf_lt_length_of_mem (σ.mem u)

theorem off_lt {j r : ℕ} (h : σ.Valid j r) : j * σ.B1 + r < σ.Bk := by
  unfold Bk
  rcases h with ⟨hj, hr⟩ | ⟨rfl, hr⟩
  · have : (j + 1) * σ.B1 ≤ σ.nU * σ.B1 := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    omega
  · omega

theorem pos_eq (n j r : ℕ) : σ.pos n j r = n * σ.Bk + (j * σ.B1 + r) := by
  unfold pos; omega

theorem pos_lt_iff {n j r n' j' r' : ℕ} (h : σ.Valid j r) (h' : σ.Valid j' r') :
    σ.pos n j r < σ.pos n' j' r' ↔ n < n' ∨ n = n' ∧ (j < j' ∨ j = j' ∧ r < r') := by
  have hr : r < σ.B1 := by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · unfold B1; omega
  have hr' : r' < σ.B1 := by
    rcases h' with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · unfold B1; omega
  rw [σ.pos_eq, σ.pos_eq, lex2 (σ.off_lt h) (σ.off_lt h'), lex2 hr hr']

theorem pos_div {n j r : ℕ} (h : σ.Valid j r) : σ.pos n j r / σ.Bk = n := by
  have hB : 0 < σ.Bk := by unfold Bk; omega
  rw [σ.pos_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (σ.off_lt h)]
  simp

theorem pos_mod {n j r : ℕ} (h : σ.Valid j r) : σ.pos n j r % σ.Bk = j * σ.B1 + r := by
  rw [σ.pos_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (σ.off_lt h)]

theorem off_div {j r : ℕ} (hr : r < σ.B1) : (j * σ.B1 + r) / σ.B1 = j := by
  have hB : 0 < σ.B1 := by unfold B1; omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hr]; simp

theorem off_mod {j r : ℕ} (hr : r < σ.B1) : (j * σ.B1 + r) % σ.B1 = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem pos_lt_Tl {n j r : ℕ} (hn : n ≤ σ.qH) (h : σ.Valid j r) : σ.pos n j r < σ.Tl := by
  have h1 := σ.off_lt h
  have : (n + 1) * σ.Bk ≤ (σ.qH + 1) * σ.Bk := Nat.mul_le_mul_right _ (by omega)
  rw [σ.pos_eq, Tl]
  rw [Nat.succ_mul] at this
  omega

/-! ### Events -/

/-- Offset `ph` of attempt `i`'s four steps. -/
def attEv (i : I) (ph : ℕ) : Ev Un I :=
  if ph = 0 then .rep i else if ph = 1 then .prp i else if ph = 2 then .sq i else .fin i

/-- The event at offset `r` of unit `u`'s block (when the unit runs in this slot). -/
def unitEv (u : Un) (r : ℕ) : Ev Un I :=
  if r = 0 then .vU u else if r = 4 * σ.nI + 1 then .sgn u else
  if ha : (r - 1) / 4 < σ.nI then
    if σ.uOf (σ.e.symm ⟨(r - 1) / 4, ha⟩) = u then attEv (σ.e.symm ⟨(r - 1) / 4, ha⟩) ((r - 1) % 4)
    else .idle
  else .idle

/-- The event at step `k`. -/
def lay (k : ℕ) : Ev Un I :=
  if k = σ.Tl then .rot else if σ.Tl < k then .idle else
  if k % σ.Bk < σ.nU * σ.B1 then
    match σ.uord[k % σ.Bk / σ.B1]? with
    | none => .idle
    | some u => if σ.slot u = k / σ.Bk then σ.unitEv u (k % σ.Bk % σ.B1) else .idle
  else if k % σ.Bk = σ.nU * σ.B1 then .uA (k / σ.Bk)
  else if k / σ.Bk < σ.qH then .aq (k / σ.Bk) else .idle

theorem lay_pos {n j r : ℕ} (hn : n ≤ σ.qH) (hj : j < σ.nU) (hr : r < σ.B1) :
    σ.lay (σ.pos n j r) = if σ.slot (σ.uord[j]'hj) = n then σ.unitEv (σ.uord[j]'hj) r
      else .idle := by
  have hv : σ.Valid j r := Or.inl ⟨hj, hr⟩
  have hT := σ.pos_lt_Tl hn hv
  have hlt : j * σ.B1 + r < σ.nU * σ.B1 := by
    have : (j + 1) * σ.B1 ≤ σ.nU * σ.B1 := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this; omega
  unfold lay
  rw [if_neg hT.ne, if_neg (by omega), σ.pos_mod hv, if_pos hlt, σ.off_div hr, σ.off_mod hr,
    σ.pos_div hv, List.getElem?_eq_getElem hj]

theorem lay_aI {n : ℕ} (hn : n ≤ σ.qH) : σ.lay (σ.aI n) = .uA n := by
  have hv : σ.Valid σ.nU 0 := Or.inr ⟨rfl, by omega⟩
  have hT := σ.pos_lt_Tl hn hv
  unfold lay aI at *
  rw [if_neg hT.ne, if_neg (by omega), σ.pos_mod hv, σ.pos_div hv]
  simp

theorem lay_aI1 {n : ℕ} (hn : n ≤ σ.qH) :
    σ.lay (σ.aI n + 1) = if n < σ.qH then .aq n else .idle := by
  have hv : σ.Valid σ.nU 1 := Or.inr ⟨rfl, by omega⟩
  have hT := σ.pos_lt_Tl hn hv
  have e1 : σ.aI n + 1 = σ.pos n σ.nU 1 := by unfold aI pos; omega
  rw [e1]
  unfold lay
  rw [if_neg hT.ne, if_neg (by omega), σ.pos_mod hv, σ.pos_div hv]
  simp

theorem lay_Tl : σ.lay σ.Tl = .rot := by unfold lay; simp

theorem lay_gt {k : ℕ} (h : σ.Tl < k) : σ.lay k = .idle := by
  unfold lay; rw [if_neg (by omega), if_pos h]

theorem getElem_idx (u : Un) : σ.uord[σ.idx u]'(σ.idx_lt u) = u := List.getElem_idxOf _

theorem e_lt (i : I) : (σ.e i : ℕ) < σ.nI := (σ.e i).2

theorem lay_kI (i : I) (d : ℕ) (hd : d < 4) :
    σ.lay (σ.kI i + d) = attEv i d := by
  have hr : 1 + 4 * σ.e i + d < σ.B1 := by have := σ.e_lt i; unfold B1; omega
  have e1 : σ.kI i + d = σ.pos (σ.slot (σ.uOf i)) (σ.idx (σ.uOf i)) (1 + 4 * σ.e i + d) := by
    unfold kI pos; omega
  rw [e1, σ.lay_pos (σ.slot_le _) (σ.idx_lt _) hr]
  simp only [getElem_idx, if_true]
  unfold unitEv
  have h1 : (1 + 4 * ↑(σ.e i) + d - 1) / 4 = σ.e i := by omega
  have h2 : (1 + 4 * ↑(σ.e i) + d - 1) % 4 = d := by omega
  have hne : 1 + 4 * ↑(σ.e i) + d ≠ 4 * σ.nI + 1 := by have := σ.e_lt i; omega
  rw [if_neg (by omega), if_neg hne, dif_pos (by rw [h1]; exact σ.e_lt i)]
  simp only [h1, h2, Fin.eta, Equiv.symm_apply_apply, if_true]

theorem lay_sI (u : Un) : σ.lay (σ.sI u) = .sgn u := by
  have hr : 4 * σ.nI + 1 < σ.B1 := by unfold B1; omega
  unfold sI
  rw [σ.lay_pos (σ.slot_le _) (σ.idx_lt _) hr]
  simp only [getElem_idx, if_true]
  unfold unitEv
  simp

theorem lay_uS (u : Un) : σ.lay (σ.uS u) = .vU u := by
  have hr : 0 < σ.B1 := by unfold B1; omega
  unfold uS
  rw [σ.lay_pos (σ.slot_le _) (σ.idx_lt _) hr]
  simp only [getElem_idx, if_true]
  unfold unitEv
  simp

/-- Decomposition of a step index. -/
theorem lay_cases (k : ℕ) :
    (k = σ.Tl ∧ σ.lay k = .rot) ∨ σ.lay k = .idle ∨
    (∃ n j r, n ≤ σ.qH ∧ ∃ hj : j < σ.nU, r < σ.B1 ∧ k = σ.pos n j r ∧
      σ.lay k = if σ.slot (σ.uord[j]'hj) = n then σ.unitEv (σ.uord[j]'hj) r else .idle) ∨
    (∃ n, n ≤ σ.qH ∧ k = σ.aI n ∧ σ.lay k = .uA n) ∨
    (∃ n, n < σ.qH ∧ k = σ.aI n + 1 ∧ σ.lay k = .aq n) := by
  by_cases hT : k = σ.Tl
  · exact Or.inl ⟨hT, hT ▸ σ.lay_Tl⟩
  by_cases hT' : σ.Tl < k
  · exact Or.inr (Or.inl (σ.lay_gt hT'))
  have hB : 0 < σ.Bk := by unfold Bk; omega
  have hB1 : 0 < σ.B1 := by unfold B1; omega
  have hBk : σ.Bk = σ.nU * σ.B1 + 2 := rfl
  obtain ⟨n, hn⟩ : ∃ n, k / σ.Bk = n := ⟨_, rfl⟩
  have hk : k = n * σ.Bk + k % σ.Bk := by
    rw [← hn, Nat.mul_comm]; exact (Nat.div_add_mod k _).symm
  have hnq : n ≤ σ.qH := by
    by_contra h
    have : (σ.qH + 1) * σ.Bk ≤ n * σ.Bk := Nat.mul_le_mul_right _ (by omega)
    unfold Tl at hT hT'
    omega
  have hmod := Nat.mod_lt k hB
  by_cases h1 : k % σ.Bk < σ.nU * σ.B1
  · right; right; left
    obtain ⟨j, hjd⟩ : ∃ j, k % σ.Bk / σ.B1 = j := ⟨_, rfl⟩
    obtain ⟨r, hrd⟩ : ∃ r, k % σ.Bk % σ.B1 = r := ⟨_, rfl⟩
    have hdm : j * σ.B1 + r = k % σ.Bk := by
      rw [← hjd, ← hrd, Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hj : j < σ.nU := hjd ▸ (Nat.div_lt_iff_lt_mul hB1).2 h1
    have hr : r < σ.B1 := hrd ▸ Nat.mod_lt _ hB1
    have hk2 : k = σ.pos n j r := by unfold pos; omega
    refine ⟨n, j, r, hnq, hj, hr, hk2, ?_⟩
    rw [hk2, σ.lay_pos hnq hj hr]
  · by_cases h2 : k % σ.Bk = σ.nU * σ.B1
    · right; right; right; left
      refine ⟨n, hnq, ?_, ?_⟩
      · unfold aI pos; omega
      · unfold lay; rw [if_neg hT, if_neg hT', if_neg h1, if_pos h2, hn]
    · have h3 : k % σ.Bk = σ.nU * σ.B1 + 1 := by omega
      have hk3 : k = σ.aI n + 1 := by unfold aI pos; omega
      by_cases h4 : n < σ.qH
      · right; right; right; right
        exact ⟨n, h4, hk3, by rw [hk3, σ.lay_aI1 hnq, if_pos h4]⟩
      · right; left
        rw [hk3, σ.lay_aI1 hnq, if_neg h4]

theorem idx_getElem {j : ℕ} (hj : j < σ.nU) : σ.idx (σ.uord[j]'hj) = j :=
  σ.nodup.idxOf_getElem j hj

theorem attEv_ne_idle (i : I) (ph : ℕ) : (attEv i ph : Ev Un I) ≠ .idle := by
  unfold attEv; split_ifs <;> simp

theorem unitEv_cases (u : Un) (r : ℕ) :
    (r = 0 ∧ σ.unitEv u r = .vU u) ∨ (r = 4 * σ.nI + 1 ∧ σ.unitEv u r = .sgn u) ∨
    σ.unitEv u r = .idle ∨
    (∃ i d, d < 4 ∧ σ.uOf i = u ∧ r = 1 + 4 * σ.e i + d ∧ σ.unitEv u r = attEv i d) := by
  unfold unitEv
  by_cases h0 : r = 0
  · exact Or.inl ⟨h0, by rw [if_pos h0]⟩
  rw [if_neg h0]
  by_cases h4 : r = 4 * σ.nI + 1
  · exact Or.inr (Or.inl ⟨h4, by rw [if_pos h4]⟩)
  rw [if_neg h4]
  by_cases ha : (r - 1) / 4 < σ.nI
  · rw [dif_pos ha]
    by_cases hu : σ.uOf (σ.e.symm ⟨(r - 1) / 4, ha⟩) = u
    · rw [if_pos hu]
      refine Or.inr (Or.inr (Or.inr ⟨_, (r - 1) % 4, by omega, hu, ?_, rfl⟩))
      simp only [Equiv.apply_symm_apply]
      omega
    · rw [if_neg hu]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [dif_neg ha]; exact Or.inr (Or.inr (Or.inl rfl))

/-- Every step is the encoding of its event. -/
theorem lay_inv (k : ℕ) :
    (σ.lay k = .rot ∧ k = σ.Tl) ∨ σ.lay k = .idle ∨
    (∃ u, σ.lay k = .vU u ∧ k = σ.uS u) ∨ (∃ u, σ.lay k = .sgn u ∧ k = σ.sI u) ∨
    (∃ i d, d < 4 ∧ σ.lay k = attEv i d ∧ k = σ.kI i + d) ∨
    (∃ n, n ≤ σ.qH ∧ σ.lay k = .uA n ∧ k = σ.aI n) ∨
    (∃ n, n < σ.qH ∧ σ.lay k = .aq n ∧ k = σ.aI n + 1) := by
  rcases σ.lay_cases k with ⟨h0, h1⟩ | h1 | ⟨n, j, r, hn, hj, hr, rfl, h1⟩ | ⟨n, hn, rfl, h1⟩ |
      ⟨n, hn, rfl, h1⟩
  · exact Or.inl ⟨h1, h0⟩
  · exact Or.inr (Or.inl h1)
  · by_cases hs : σ.slot (σ.uord[j]'hj) = n
    · rw [if_pos hs] at h1
      rcases σ.unitEv_cases (σ.uord[j]'hj) r with ⟨hr0, h2⟩ | ⟨hr4, h2⟩ | h2 | ⟨i, d, hd, hu, hri, h2⟩
      · refine Or.inr (Or.inr (Or.inl ⟨_, h1.trans h2, ?_⟩))
        unfold uS pos; rw [idx_getElem, hs, hr0]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h1.trans h2, ?_⟩)))
        unfold sI pos; rw [idx_getElem, hs, hr4]
      · exact Or.inr (Or.inl (h1.trans h2))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, d, hd, h1.trans h2, ?_⟩))))
        unfold kI pos; rw [hu, idx_getElem, hs, hri]; omega
    · rw [if_neg hs] at h1; exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, h1, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, hn, h1, rfl⟩)))))

theorem attEv_inj {i i' : I} {d d' : ℕ} (hd : d < 4) (hd' : d' < 4)
    (h : (attEv i d : Ev Un I) = attEv i' d') : i = i' ∧ d = d' := by
  unfold attEv at h
  split_ifs at h <;> simp_all <;> omega

theorem lay_eq_att {k : ℕ} {i : I} {d : ℕ} (hd : d < 4) (h : σ.lay k = attEv i d) :
    k = σ.kI i + d := by
  rcases σ.lay_inv k with ⟨h1, _⟩ | h1 | ⟨u, h1, _⟩ | ⟨u, h1, _⟩ | ⟨i', d', hd', h1, rfl⟩ |
      ⟨n, _, h1, _⟩ | ⟨n, _, h1, _⟩ <;> rw [h1] at h
  · unfold attEv at h; split_ifs at h <;> simp at h
  · exact absurd h.symm (attEv_ne_idle i d)
  · unfold attEv at h; split_ifs at h <;> simp at h
  · unfold attEv at h; split_ifs at h <;> simp at h
  · obtain ⟨rfl, rfl⟩ := attEv_inj hd' hd h; rfl
  · unfold attEv at h; split_ifs at h <;> simp at h
  · unfold attEv at h; split_ifs at h <;> simp at h

theorem lay_eq_rep {k : ℕ} {i : I} (h : σ.lay k = .rep i) : k = σ.kI i := by
  have := σ.lay_eq_att (d := 0) (by omega) (by rw [h]; rfl); simpa using this

theorem lay_eq_sgn {k : ℕ} {u : Un} (h : σ.lay k = .sgn u) : k = σ.sI u := by
  rcases σ.lay_inv k with ⟨h1, _⟩ | h1 | ⟨u', h1, _⟩ | ⟨u', h1, rfl⟩ | ⟨i', d', hd', h1, rfl⟩ |
      ⟨n, _, h1, _⟩ | ⟨n, _, h1, _⟩ <;> rw [h1] at h <;> try simp at h
  · rw [h]
  · unfold attEv at h; split_ifs at h <;> simp at h

theorem lay_eq_vU {k : ℕ} {u : Un} (h : σ.lay k = .vU u) : k = σ.uS u := by
  rcases σ.lay_inv k with ⟨h1, _⟩ | h1 | ⟨u', h1, rfl⟩ | ⟨u', h1, _⟩ | ⟨i', d', hd', h1, rfl⟩ |
      ⟨n, _, h1, _⟩ | ⟨n, _, h1, _⟩ <;> rw [h1] at h <;> try simp at h
  · rw [h]
  · unfold attEv at h; split_ifs at h <;> simp at h

theorem lay_eq_uA {k n : ℕ} (h : σ.lay k = .uA n) : k = σ.aI n ∧ n ≤ σ.qH := by
  rcases σ.lay_inv k with ⟨h1, _⟩ | h1 | ⟨u', h1, _⟩ | ⟨u', h1, _⟩ | ⟨i', d', hd', h1, rfl⟩ |
      ⟨n', hn, h1, rfl⟩ | ⟨n', _, h1, _⟩ <;> rw [h1] at h <;> try simp at h
  · unfold attEv at h; split_ifs at h <;> simp at h
  · subst h; exact ⟨rfl, hn⟩

theorem lay_eq_aq {k n : ℕ} (h : σ.lay k = .aq n) : k = σ.aI n + 1 ∧ n < σ.qH := by
  rcases σ.lay_inv k with ⟨h1, _⟩ | h1 | ⟨u', h1, _⟩ | ⟨u', h1, _⟩ | ⟨i', d', hd', h1, rfl⟩ |
      ⟨n', _, h1, _⟩ | ⟨n', hn, h1, rfl⟩ <;> rw [h1] at h <;> try simp at h
  · unfold attEv at h; split_ifs at h <;> simp at h
  · subst h; exact ⟨rfl, hn⟩

theorem lay_eq_rot {k : ℕ} (h : σ.lay k = .rot) : k = σ.Tl := by
  rcases σ.lay_inv k with ⟨h1, h0⟩ | h1 | ⟨u', h1, _⟩ | ⟨u', h1, _⟩ | ⟨i', d', hd', h1, rfl⟩ |
      ⟨n', _, h1, _⟩ | ⟨n', _, h1, _⟩ <;> rw [h1] at h <;> try simp at h
  · exact h0
  · unfold attEv at h; split_ifs at h <;> simp at h

/-! ### Order of the positions -/

theorem valid_u (u : Un) {r : ℕ} (hr : r < σ.B1) : σ.Valid (σ.idx u) r := Or.inl ⟨σ.idx_lt u, hr⟩

theorem valid_a {r : ℕ} (hr : r < 2) : σ.Valid σ.nU r := Or.inr ⟨rfl, hr⟩

theorem hB1 : σ.B1 = 4 * σ.nI + 2 := rfl

theorem r_kI (i : I) : 1 + 4 * (σ.e i : ℕ) < σ.B1 := by have := σ.e_lt i; rw [hB1]; omega

theorem r_sI : 4 * σ.nI + 1 < σ.B1 := by rw [hB1]; omega

theorem r_uS : 0 < σ.B1 := by rw [hB1]; omega

theorem kI_add_le_sI (i : I) : σ.kI i + 4 ≤ σ.sI (σ.uOf i) := by
  have := σ.e_lt i; unfold kI sI pos; omega

theorem uS_lt_kI (i : I) : σ.uS (σ.uOf i) < σ.kI i := by unfold kI uS pos; omega

theorem uS_lt_sI (u : Un) : σ.uS u < σ.sI u := by unfold sI uS pos; omega

theorem sI_lt_of_kI_lt_uS {i : I} {u : Un} (h : σ.kI i < σ.uS u) : σ.sI (σ.uOf i) < σ.uS u := by
  unfold kI uS at h; unfold sI uS
  rw [σ.pos_lt_iff (σ.valid_u _ (σ.r_kI i)) (σ.valid_u _ σ.r_uS)] at h
  rw [σ.pos_lt_iff (σ.valid_u _ σ.r_sI) (σ.valid_u _ σ.r_uS)]
  omega

theorem sI_lt_of_kI_lt_aI {i : I} {n : ℕ} (h : σ.kI i < σ.aI n) : σ.sI (σ.uOf i) < σ.aI n := by
  unfold kI aI at h; unfold sI aI
  have := σ.idx_lt (σ.uOf i)
  rw [σ.pos_lt_iff (σ.valid_u _ (σ.r_kI i)) (σ.valid_a (by omega))] at h
  rw [σ.pos_lt_iff (σ.valid_u _ σ.r_sI) (σ.valid_a (by omega))]
  omega

theorem kI_lt_aI_iff (i : I) (n : ℕ) : σ.kI i < σ.aI n ↔ σ.slot (σ.uOf i) ≤ n := by
  unfold kI aI
  have := σ.idx_lt (σ.uOf i)
  rw [σ.pos_lt_iff (σ.valid_u _ (σ.r_kI i)) (σ.valid_a (by omega))]
  omega

theorem uOf_eq_of_pending {i : I} {u : Un} (h1 : σ.kI i < σ.sI u)
    (h2 : σ.sI u ≤ σ.sI (σ.uOf i)) : σ.uOf i = u := by
  unfold kI sI at h1; unfold sI at h2
  rw [σ.pos_lt_iff (σ.valid_u _ (σ.r_kI i)) (σ.valid_u _ σ.r_sI)] at h1
  have h3 := (σ.pos_lt_iff (σ.valid_u (σ.uOf i) σ.r_sI) (σ.valid_u u σ.r_sI)
    (n := σ.slot (σ.uOf i)) (n' := σ.slot u)).not.1 (by omega)
  have hidx : σ.idx (σ.uOf i) = σ.idx u := by omega
  exact (List.idxOf_inj (σ.mem _)).1 hidx

theorem pos_lt_Tl' (u : Un) {r : ℕ} (hr : r < σ.B1) :
    σ.pos (σ.slot u) (σ.idx u) r < σ.Tl :=
  σ.pos_lt_Tl (σ.slot_le u) (σ.valid_u u hr)

theorem sI_lt_Tl (u : Un) : σ.sI u < σ.Tl := σ.pos_lt_Tl' u σ.r_sI

theorem kI_lt_Tl (i : I) : σ.kI i + 4 < σ.Tl :=
  lt_of_le_of_lt (σ.kI_add_le_sI i) (σ.sI_lt_Tl _)

theorem kI_injective : Function.Injective σ.kI := by
  intro i j h
  have := σ.lay_kI i 0 (by omega)
  rw [show σ.kI i + 0 = σ.kI j + 0 by rw [h], σ.lay_kI j 0 (by omega)] at this
  exact (attEv_inj (by omega) (by omega) this).1.symm

theorem aI_lt_Tl {n : ℕ} (hn : n ≤ σ.qH) : σ.aI n + 1 < σ.Tl := by
  have := σ.pos_lt_Tl hn (σ.valid_a (r := 1) (by omega)); unfold aI; unfold pos at this ⊢; omega

end Sched

end QRejG

end QROM
