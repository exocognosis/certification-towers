import Mathlib

/-!
# Weighted quorums: intersection, accountable safety, seat apportionment

`quorum_intersection`: two sets each holding more than two thirds of the voting
power share more than one third of it.

`accountable_safety`: if two vote sets certify different messages in one slot
(for checkpoint votes, one height), every validator in their intersection
produced valid votes for both. Validity of an honest validator's vote is an
explicit hypothesis (`hunf`, ML-DSA unforgeability of that validator's key), and
honest validators do not sign two different messages in one slot (`hhon`); they
may sign any number of messages in different slots. The conclusion is that the corrupt set holds
more than a third of the power, so equivocators with that much power are
identified by their own signatures.

`corrupt_seats_lt_half`: seats of an MPC committee apportioned to stake, each
validator receiving at most its proportional share plus one seat. If corrupt
stake and the number of corrupt validators are small enough relative to the seat
count, corrupt seats are a strict minority: the committee is honest-majority by
seats although corruption is bounded by stake.
-/

namespace CertTowers

open Finset

variable {V : Type*} [DecidableEq V]

/-- Weight of a set. -/
def wt (w : V → ℕ) (A : Finset V) : ℕ := ∑ v ∈ A, w v

theorem quorum_intersection (w : V → ℕ) {U A B : Finset V}
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hA3 : 2 * wt w U < 3 * wt w A) (hB3 : 2 * wt w U < 3 * wt w B) :
    wt w U < 3 * wt w (A ∩ B) := by
  have hui : wt w (A ∪ B) + wt w (A ∩ B) = wt w A + wt w B := by
    unfold wt; exact sum_union_inter
  have hle : wt w (A ∪ B) ≤ wt w U := by
    unfold wt; exact sum_le_sum_of_subset (union_subset hA hB)
  omega

/-- A *certificate* for message `m`: a vote set inside `U` holding more than two
thirds of `U`'s power, every member of which has a valid vote on `m`. -/
def Certifies {M : Type*} (w : V → ℕ) (U : Finset V) (valid : V → M → Prop)
    (A : Finset V) (m : M) : Prop :=
  A ⊆ U ∧ 2 * wt w U < 3 * wt w A ∧ ∀ v ∈ A, valid v m

theorem accountable_safety {M Sl : Type*} (w : V → ℕ) (U C : Finset V)
    (valid signed : V → M → Prop)
    (hunf : ∀ v, v ∉ C → ∀ m, valid v m → signed v m)
    (slot : M → Sl)
    (hhon : ∀ v, v ∉ C → ∀ m m', slot m = slot m' → signed v m → signed v m' → m = m')
    {A B : Finset V} {m m' : M} (hslot : slot m = slot m') (hmm : m ≠ m')
    (hA : Certifies w U valid A m) (hB : Certifies w U valid B m') :
    (∀ v ∈ A ∩ B, v ∈ C ∧ valid v m ∧ valid v m') ∧
      wt w U < 3 * wt w (C ∩ U) := by
  obtain ⟨hAU, hA3, hAv⟩ := hA
  obtain ⟨hBU, hB3, hBv⟩ := hB
  have hmem : ∀ v ∈ A ∩ B, v ∈ C ∧ valid v m ∧ valid v m' := by
    intro v hv
    rw [mem_inter] at hv
    refine ⟨?_, hAv v hv.1, hBv v hv.2⟩
    by_contra hc
    exact hmm (hhon v hc m m' hslot (hunf v hc m (hAv v hv.1)) (hunf v hc m' (hBv v hv.2)))
  refine ⟨hmem, ?_⟩
  have hint := quorum_intersection w hAU hBU hA3 hB3
  have hsub : A ∩ B ⊆ C ∩ U := by
    intro v hv
    exact mem_inter.2 ⟨(hmem v hv).1, hAU (mem_inter.1 hv).1⟩
  have : wt w (A ∩ B) ≤ wt w (C ∩ U) := by
    unfold wt; exact sum_le_sum_of_subset hsub
  omega

/-- Safety: with corrupt power at most a third, no two certificates for different
messages in one slot exist. -/
theorem no_conflicting_certificates {M Sl : Type*} (w : V → ℕ) (U C : Finset V)
    (valid signed : V → M → Prop)
    (hunf : ∀ v, v ∉ C → ∀ m, valid v m → signed v m)
    (slot : M → Sl)
    (hhon : ∀ v, v ∉ C → ∀ m m', slot m = slot m' → signed v m → signed v m' → m = m')
    (hC : 3 * wt w (C ∩ U) ≤ wt w U)
    {A B : Finset V} {m m' : M} (hslot : slot m = slot m')
    (hA : Certifies w U valid A m) (hB : Certifies w U valid B m') : m = m' := by
  by_contra hmm
  have := (accountable_safety w U C valid signed hunf slot hhon hslot hmm hA hB).2
  omega

/-- Validity under pruning: if honest validators vote only for valid messages, a
certificate for an invalid message needs more than two thirds of the power to be
corrupt. This is what a node relies on when it accepts a certified block whose
witnesses have been pruned. -/
theorem invalid_needs_two_thirds {M : Type*} (w : V → ℕ) (U C : Finset V)
    (valid : V → M → Prop) (good : M → Prop)
    (hhonest : ∀ v, v ∉ C → ∀ m, valid v m → good m)
    {A : Finset V} {m : M} (hA : Certifies w U valid A m) (hbad : ¬ good m) :
    2 * wt w U < 3 * wt w (C ∩ U) := by
  obtain ⟨hAU, hA3, hAv⟩ := hA
  have hsub : A ⊆ C ∩ U := by
    intro v hv
    refine mem_inter.2 ⟨?_, hAU hv⟩
    by_contra hc
    exact hbad (hhonest v hc m (hAv v hv))
  have : wt w A ≤ wt w (C ∩ U) := by
    unfold wt; exact sum_le_sum_of_subset hsub
  omega

omit [DecidableEq V] in
/-- Seat apportionment. `W` is the total stake of `U`, `S` the number of seats.
Each validator's seats are at most its proportional share plus one:
`W * seats v ≤ w v * S + W`. -/
theorem corrupt_seats_lt_half (w seats : V → ℕ) (C : Finset V) (W S : ℕ)
    (hseat : ∀ v ∈ C, W * seats v ≤ w v * S + W)
    (hsmall : 2 * (S * wt w C) + 2 * (W * C.card) < W * S) :
    2 * ∑ v ∈ C, seats v < S := by
  have h1 : W * ∑ v ∈ C, seats v ≤ ∑ v ∈ C, (w v * S + W) := by
    rw [mul_sum]; exact sum_le_sum hseat
  have h2 : ∑ v ∈ C, (w v * S + W) = S * wt w C + W * C.card := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, wt, ← sum_mul]; ring
  have h3 : W * (2 * ∑ v ∈ C, seats v) < W * S := by nlinarith
  exact lt_of_mul_lt_mul_left h3 (Nat.zero_le W)

omit [DecidableEq V] in
/-- Floor apportionment: no validator gets more than its proportional share,
`W * seats v ≤ w v * S`, and at most one seat per validator is lost to rounding,
so the seats actually assigned number `T ≥ S - N`. Then corrupt stake at most a
third and `S > 3N` give a corrupt seat minority of the assigned seats, with no
bound on how the corrupt stake is split among validators. -/
theorem corrupt_seats_floor (w seats : V → ℕ) (C : Finset V) (W S T N : ℕ) (hW : 0 < W)
    (hseat : ∀ v ∈ C, W * seats v ≤ w v * S)
    (hT : S ≤ T + N) (hC : 3 * wt w C ≤ W) (hS : 3 * N < S) :
    2 * ∑ v ∈ C, seats v < T := by
  have h1 : W * ∑ v ∈ C, seats v ≤ S * wt w C := by
    rw [mul_sum, wt, mul_sum]
    exact sum_le_sum fun v hv => by linarith [hseat v hv]
  have h2 : W * (2 * ∑ v ∈ C, seats v) < W * T := by nlinarith
  exact lt_of_mul_lt_mul_left h2 (Nat.zero_le W)

omit [DecidableEq V] in
/-- Instance used in the paper: corrupt stake below 3/10 and at most 33 corrupt
validators give an honest seat majority with 166 seats. -/
example (w seats : V → ℕ) (C : Finset V) (W : ℕ) (hW : 0 < W)
    (hseat : ∀ v ∈ C, W * seats v ≤ w v * 166 + W)
    (hstake : 10 * wt w C ≤ 3 * W) (hcard : C.card ≤ 33) :
    2 * ∑ v ∈ C, seats v < 166 := by
  apply corrupt_seats_lt_half w seats C W 166 hseat
  nlinarith

omit [DecidableEq V] in
/-- **Distinct signers.** A quorum is a set, so each validator counts once. If every
weight in `U` is at most `wmax`, a quorum holding more than two thirds of `U`'s power has
more than `2 wt(U) / (3 wmax)` distinct members; with unit weights, more than two thirds
of `U`'s members. -/
theorem quorum_card (w : V → ℕ) {U A : Finset V} (wmax : ℕ) (hA : A ⊆ U)
    (hw : ∀ v ∈ U, w v ≤ wmax) (h : 2 * wt w U < 3 * wt w A) :
    2 * wt w U < 3 * (A.card * wmax) := by
  have : wt w A ≤ A.card * wmax := by
    unfold wt
    simpa using Finset.sum_le_card_nsmul A w wmax (fun v hv => hw v (hA hv))
  omega

/-- Repeating a voter adds nothing: the weight of the voters of a list is at most the
sum of the list's weights, with the repeats counted once. -/
theorem wt_toFinset_le (w : V → ℕ) : ∀ l : List V, wt w l.toFinset ≤ (l.map w).sum
  | [] => by simp [wt]
  | a :: l => by
    have ih := wt_toFinset_le w l
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · unfold wt at ih ⊢
      rw [Finset.sum_insert ha]; omega

end CertTowers
