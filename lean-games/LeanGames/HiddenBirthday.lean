import LeanGames.HiddenCollision
import LeanGames.BatchMain

/-!
# `thm:hidden(b)`: the birthday form of the collision bound

`collision_birthday_le`: a computation making at most `n` evaluations of a lazily sampled hash
`H : P → C` makes two distinct inputs collide with probability at most `C(n, 2) / |C|`. The proof
charges the `j`-th fresh evaluation `j / |C|` (the number of answers already cached), by
induction over the computation with a state-dependent budget `L·m + C(m, 2)`.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Hidden

variable {P C : Type} [DecidableEq P] [DecidableEq C] [SampleableType C] [Fintype C]

/-- Probability that the collision flag is raised, from cache `l` with the flag down. -/
noncomputable def colF {α : Type} (oa : OracleComp (hspec P C) α) (l : List (P × C)) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ (colImpl true) oa).run (l, false)}[z.2.2 = true]

lemma nat_birthday_step (L m : ℕ) (hm : 0 < m) :
    L + ((L + 1) * (m - 1) + (m - 1).choose 2) = L * m + m.choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.choose_one_right]
  ring

lemma nat_birthday_mono (L m : ℕ) : L * (m - 1) + (m - 1).choose 2 ≤ L * m + m.choose 2 :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.choose_le_choose _ (Nat.sub_le _ _))

/-- Budgeted collision bound: from a cache of `L` entries, at most `m` further evaluations
collide with probability at most `(L·m + C(m, 2)) / |C|`. -/
theorem colF_le {α : Type} (oa : OracleComp (hspec P C) α) :
    ∀ (m : ℕ), oa.IsQueryBoundP HIdx.isHash m → ∀ l : List (P × C),
      colF oa l ≤ ((l.length * m + m.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro m _ l; simp [colF]
  | query_bind t k ih =>
    intro m hm l
    rw [isQueryBoundP_query_bind_iff] at hm
    unfold colF
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    cases t with
    | coin n =>
      simp only [colImpl, StateT.run_mk, bind_assoc, pure_bind]
      rw [prEvent_bind_eq_tsum]
      calc ∑' i, Pr{let z ← ($ᵗ Fin (n + 1))}[z = i] * colF (k i) l
          ≤ ∑' i, Pr{let z ← ($ᵗ Fin (n + 1))}[z = i] *
              (((l.length * m + m.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) :=
            tsum_le_tsum fun i => mul_le_mul' le_rfl (by simpa [HIdx.isHash] using ih i m (hm.2 i) l)
        _ = _ := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    | hash x =>
      have hpos : 0 < m := hm.1.resolve_left (by simp [HIdx.isHash])
      have hk : ∀ c, (k c).IsQueryBoundP HIdx.isHash (m - 1) := fun c => by
        simpa [HIdx.isHash] using hm.2 c
      simp only [colImpl, StateT.run_mk]
      split
      · rename_i c hc
        simp only [pure_bind]
        exact (ih c (m - 1) (hk c) l).trans
          (mul_le_mul' (Nat.cast_le.2 (nat_birthday_mono _ _)) le_rfl)
      · simp only [bind_assoc, pure_bind, Bool.false_or]
        rw [prEvent_bind_eq_tsum]
        have key : ∀ (c : C) (b : Bool),
            Pr{let z ← ((simulateQ (colImpl true) (k c)).run ((x, c) :: l, b))}[z.2.2 = true] ≤
            (if b = true then 1 else 0) + colF (k c) ((x, c) :: l) := by
          intro c b
          cases b
          · simp [colF]
          · simp only [ite_true]
            exact (prEvent_le_one _).trans le_self_add
        calc _ ≤ ∑' c, (Pr{let z ← ($ᵗ C)}[z = c] *
                (if (l.any fun e => decide (e.2 = c)) = true then 1 else 0) +
                Pr{let z ← ($ᵗ C)}[z = c] * colF (k c) ((x, c) :: l)) :=
              tsum_le_tsum fun c => by rw [← mul_add]; exact mul_le_mul' le_rfl (key c _)
          _ = Pr{let z ← ($ᵗ C)}[(l.any fun e => decide (e.2 = z)) = true] * 1 +
                ∑' c, Pr{let z ← ($ᵗ C)}[z = c] * colF (k c) ((x, c) :: l) := by
              rw [tsum_add, LeanGames.Batch.tsum_mul_ite_const]
          _ ≤ (l.length : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ +
                (((l.length + 1) * (m - 1) + (m - 1).choose 2 : ℕ) : ℝ≥0∞) *
                  (Fintype.card C : ℝ≥0∞)⁻¹ := by
              refine add_le_add ?_ ?_
              · rw [mul_one]
                simp only [List.any_eq_true, decide_eq_true_eq]
                refine (prEvent_exists_list_le ($ᵗ C) l (fun e c => e.2 = c)).trans ?_
                exact list_sum_map_le l _ fun e _ =>
                  (SampleableType.prEvent_uniformSample_eq_singleton' e.2).le
              · calc ∑' c, Pr{let z ← ($ᵗ C)}[z = c] * colF (k c) ((x, c) :: l)
                    ≤ ∑' c, Pr{let z ← ($ᵗ C)}[z = c] *
                      (((l.length + 1) * (m - 1) + (m - 1).choose 2 : ℕ) : ℝ≥0∞) *
                        (Fintype.card C : ℝ≥0∞)⁻¹ :=
                      tsum_le_tsum fun c => by
                        rw [mul_assoc]
                        exact mul_le_mul' le_rfl (by
                          simpa using ih c (m - 1) (hk c) ((x, c) :: l))
                  _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
                      tsum_prEvent_eq_one, one_mul]
          _ = _ := by
              rw [← add_mul, ← nat_birthday_step l.length m hpos]
              push_cast; ring

/-- **Collision bound, birthday form (`thm:hidden(b)`, the collision event).** At most `n`
evaluations of a lazily sampled `H : P → C` (the verifier's `q_H` queries and the challenger's
`D` tree digests, counted together) collide with probability at most `C(n, 2) / |C|`. -/
theorem collision_birthday_le {α : Type} (oa : OracleComp (hspec P C) α) {n : ℕ}
    (hn : oa.IsQueryBoundP HIdx.isHash n) :
    Pr{let z ← (simulateQ (colImpl true) oa).run ([], false)}[z.2.2 = true] ≤
      (n.choose 2 : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  simpa [colF] using colF_le oa n hn []

end LeanGames.Hidden
