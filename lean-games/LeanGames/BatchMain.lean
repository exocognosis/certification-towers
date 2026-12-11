import LeanGames.BatchHopA

/-!
# `cor:batch` (sec-minent.tex): batches are simulatable, classical ROM

* `tv_bG2_bG1_le_flag`: `G₁ → G₂` is identical until a hash query hits a hidden entry.
* `ubatch_count_le`: the expected number of a batch's hidden entries at any fixed point, on any
  event of the batch's visible outcome, is at most `k δ` times the event's probability (attempts
  before `i*` are conditioned on rejection, `δ = ε/p₀`; attempts after `i*` are unconditioned,
  `ε ≤ δ`).
* `cor_batch`, `cor_batch_six`: the assembled bounds.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Batch

open LeanGames.Rej

variable {M W C Z : Type} [DecidableEq M] [DecidableEq W] [SampleableType C] {St : Type}
variable (S κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)

/-! ## `G₁ → G₂` -/

lemma any_probeB_of_lk (h : List (List ((M × W) × C))) (x : M × W) (hx : lk h.flatten x ≠ none) :
    h.any (probeB (.hash x.1 x.2)) = true := by
  obtain ⟨e, he, hex⟩ := exists_of_lk_ne_none hx
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
  simp only [List.any_eq_true, probeB, decide_eq_true_eq]
  exact ⟨l, hl, e, hel, by simpa using hex⟩

lemma buImpl_flag_mono (readHid prog : Bool) (t : Idx M W)
    (s : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) (hs : s.2.2 = true)
    (z) (hz : z ∈ support ((buImpl S κ commit wOf respond readHid prog t).run s)) :
    z.2.2.2 = true := by
  obtain ⟨v, h, f⟩ := s
  simp only at hs
  subst hs
  cases t with
  | coin n =>
    simp only [buImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz; rfl
  | hash μ w =>
    simp only [buImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨y, _, rfl⟩ := hz
      simp
  | launch μ =>
    simp only [buImpl, StateT.run_mk] at hz
    split_ifs at hz
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨r, _, rfl⟩ := hz; rfl
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
  | reveal =>
    simp only [buImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl

theorem tv_bG2_bG1_le_flag {α : Type} [MeasurableSpace α] (oa : OracleComp (bspec M W C Z) α)
    (u₀ : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool) :
    measureETVDist ((simulateQ (buImpl S κ commit wOf respond false true) oa).run' u₀)
      ((simulateQ (buImpl S κ commit wOf respond true true) oa).run' u₀) ≤
      Pr{let z ← (simulateQ (buImpl S κ commit wOf respond false true) oa).run u₀}[
        z.2.2.2 = true] := by
  refine measureETVDist_simulateQ_run'_le_prEvent_bad _ _ (fun s => s.2.2 = true) ?_
    (fun t s hs z hz => buImpl_flag_mono S κ commit wOf respond false true t s hs z hz)
    (fun t s hs z hz => buImpl_flag_mono S κ commit wOf respond true true t s hs z hz) oa u₀
  intro t s hs Q
  obtain ⟨v, h, f⟩ := s
  cases t with
  | coin n => rfl
  | launch μ => rfl
  | reveal => rfl
  | hash μ w =>
    by_cases hh : lk h.flatten (μ, w) = none
    · congr 1
      simp [buImpl, hh]
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hh
      have hany := any_probeB_of_lk h (μ, w) hh
      rw [prEvent_eq_zero_of_forall_mem_support, prEvent_eq_zero_of_forall_mem_support]
      · intro z hz
        simp only [buImpl, StateT.run_mk, ite_true, hc, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp
      · intro z hz
        simp only [buImpl, StateT.run_mk, Bool.false_eq_true, ite_false, support_map,
          Set.mem_image] at hz
        obtain ⟨y, _, rfl⟩ := hz
        simp [hany]

/-! ## The spread of a batch's hidden entries -/

lemma bnext_hid (acc : Option (ℕ × Z)) (i : ℕ) (r : Bool × Z) (x : M × W) (c : C)
    (vis hidB : List ((M × W) × C)) :
    (bnext acc i r x c vis hidB).2.2 = (bnext acc i r x c vis []).2.2 ++ hidB ∧
      (bnext acc i r x c vis hidB).2.1 = (bnext acc i r x c vis []).2.1 := by
  cases acc <;> simp only [bnext] <;> (try split_ifs) <;> simp

/-- With programming, a batch's hidden entries only accumulate onto the initial ones. -/
lemma ubatch_true_hidB (μ : M) (k : ℕ) : ∀ (i : ℕ) (acc : Option (ℕ × Z)) (vis hidB),
    ubatch commit wOf respond true μ k i acc vis hidB [] =
      (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2 ++ hidB)) <$>
        ubatch commit wOf respond true μ k i acc vis [] [] := by
  induction k with
  | zero => intro i acc vis hidB; simp [ubatch]
  | succ k ih =>
    intro i acc vis hidB
    simp only [ubatch, chalU, ite_true, map_bind, map_pure]
    refine bind_congr fun y => bind_congr fun c => ?_
    obtain ⟨h1, h2⟩ := bnext_hid acc i (respond y c) (μ, wOf y) c vis hidB
    rw [h1, h2, bnext_fst acc i (respond y c) (μ, wOf y) c vis hidB vis [],
      ih _ _ _ ((bnext acc i (respond y c) (μ, wOf y) c vis []).2.2 ++ hidB),
      ih _ _ _ (bnext acc i (respond y c) (μ, wOf y) c vis []).2.2]
    simp [bind_map_left, List.append_assoc]

lemma prEvent_ubatch_vis (μ : M) (k i : ℕ) (acc : Option (ℕ × Z)) (vis hidB)
    (E : List C × Option (ℕ × Z) × List ((M × W) × C) → Prop) :
    Pr{let r ← ubatch commit wOf respond true μ k i acc vis hidB []}[E (r.1, r.2.1, r.2.2.1)] =
      Pr{let r ← ubatch commit wOf respond true μ k i acc vis [] []}[E (r.1, r.2.1, r.2.2.1)] := by
  rw [ubatch_true_hidB]
  simp

/-- Count of entries at a point. -/
noncomputable def cntP (x₀ : M × W) (l : List ((M × W) × C)) : ℝ≥0∞ :=
  ((l.countP fun g => decide (g.1 = x₀) : ℕ) : ℝ≥0∞)

lemma tsum_mul_ite_const {β : Type} (mx : ProbComp β) (p : β → Prop) [DecidablePred p] (K : ℝ≥0∞) :
    ∑' y, Pr{let z ← mx}[z = y] * (if p y then K else 0) = Pr{let z ← mx}[p z] * K := by
  rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  split_ifs <;> simp

/-- **Expected hidden entries of a batch at a point.** On any event `E` of the visible outcome,
the expected number of hidden entries at `x₀` is at most `(cnt(hidB) + k δ) · Pr[E]`. -/
theorem ubatch_count_le {ε δ : ℝ≥0∞} (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε)
    (hεδ : ε ≤ δ)
    (hδ : ∀ c w₀, Pr{let y ← commit}[(respond y c).1 = false ∧ wOf y = w₀] ≤
      δ * Pr{let y ← commit}[(respond y c).1 = false])
    (μ : M) (x₀ : M × W) (k : ℕ) :
    ∀ (i : ℕ) (acc : Option (ℕ × Z)) (vis hidB : List ((M × W) × C))
      (E : List C × Option (ℕ × Z) × List ((M × W) × C) → Prop),
      ∑' r, Pr{let z ← ubatch commit wOf respond true μ k i acc vis hidB []}[z = r] *
        (by classical exact if E (r.1, r.2.1, r.2.2.1) then cntP x₀ r.2.2.2 else 0) ≤
      (cntP x₀ hidB + k * δ) *
        Pr{let r ← ubatch commit wOf respond true μ k i acc vis hidB []}[E (r.1, r.2.1, r.2.2.1)] := by
  classical
  induction k with
  | zero =>
    intro i acc vis hidB E
    simp only [ubatch, tsum_prEvent_pure_mul, CharP.cast_eq_zero, zero_mul, add_zero]
    by_cases hE : E ([], acc, vis) <;> simp [hE]
  | succ k ih =>
    intro i acc vis hidB E
    -- notation
    let b : St → C → Option (ℕ × Z) × List ((M × W) × C) × List ((M × W) × C) := fun y c =>
      bnext acc i (respond y c) (μ, wOf y) c vis hidB
    let Ec : C → List C × Option (ℕ × Z) × List ((M × W) × C) → Prop :=
      fun c v => E (c :: v.1, v.2.1, v.2.2)
    let R : St → C → ℝ≥0∞ := fun y c =>
      Pr{let r ← ubatch commit wOf respond true μ k (i + 1) (b y c).1 (b y c).2.1 (b y c).2.2 []}[
        Ec c (r.1, r.2.1, r.2.2.1)]
    let h : St → C → ℝ≥0∞ := fun y c =>
      cntP x₀ (bnext acc i (respond y c) (μ, wOf y) c vis []).2.2
    have hcnt : ∀ y c, cntP x₀ (b y c).2.2 = cntP x₀ hidB + h y c := by
      intro y c
      obtain ⟨h1, -⟩ := bnext_hid acc i (respond y c) (μ, wOf y) c vis hidB
      simp only [b, h, h1, cntP, List.countP_append, Nat.cast_add]
      rw [add_comm]
    have hPr : Pr{let r ← ubatch commit wOf respond true μ (k + 1) i acc vis hidB []}[
        E (r.1, r.2.1, r.2.2.1)] =
        ∑' y, Pr{let z ← commit}[z = y] * ∑' c, Pr{let z ← ($ᵗ C)}[z = c] * R y c := by
      simp only [ubatch, chalU, ite_true]
      rw [prEvent_bind_eq_tsum]
      refine tsum_congr fun y => ?_
      rw [prEvent_bind_eq_tsum]
      refine congrArg _ (tsum_congr fun c => ?_)
      rw [prEvent_bind_pure']
    -- the expectation, unfolded through the binds
    have hEx : ∑' r, Pr{let z ← ubatch commit wOf respond true μ (k + 1) i acc vis hidB []}[z = r] *
        (if E (r.1, r.2.1, r.2.2.1) then cntP x₀ r.2.2.2 else 0) ≤
        ∑' y, Pr{let z ← commit}[z = y] * ∑' c, Pr{let z ← ($ᵗ C)}[z = c] *
          ((cntP x₀ hidB + h y c + k * δ) * R y c) := by
      simp only [ubatch, chalU, ite_true]
      rw [tsum_prEvent_bind_mul]
      refine tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
      rw [tsum_prEvent_bind_mul]
      refine tsum_le_tsum fun c => mul_le_mul' le_rfl ?_
      rw [tsum_prEvent_bind_mul]
      simp only [tsum_prEvent_pure_mul]
      have := ih (i + 1) (b y c).1 (b y c).2.1 (b y c).2.2 (Ec c)
      rw [hcnt y c] at this
      exact this
    -- the new hidden entry costs at most `δ` per unit of probability
    have hnew : ∀ c, ∑' y, Pr{let z ← commit}[z = y] * (h y c * R y c) ≤
        δ * ∑' y, Pr{let z ← commit}[z = y] * R y c := by
      intro c
      cases acc with
      | some a =>
        let R₀ := Pr{let r ← ubatch commit wOf respond true μ k (i + 1) (some a) vis [] []}[
          Ec c (r.1, r.2.1, r.2.2.1)]
        have hR : ∀ y, R y c = R₀ := fun y => by
          simp only [R, b, bnext]; exact prEvent_ubatch_vis commit wOf respond μ _ _ _ _ _ _
        have hh : ∀ y, h y c ≤ if wOf y = x₀.2 then 1 else 0 := fun y => by
          simp only [h, bnext, cntP]
          by_cases h1 : (μ, wOf y) = x₀
          · subst h1; simp
          · simp [h1]
        calc ∑' y, Pr{let z ← commit}[z = y] * (h y c * R y c)
            ≤ ∑' y, Pr{let z ← commit}[z = y] * (if wOf y = x₀.2 then R₀ else 0) :=
              tsum_le_tsum fun y => mul_le_mul' le_rfl (by
                rw [hR y]; split_ifs with hw
                · exact mul_le_of_le_one_left' (by simpa [hw] using hh y)
                · have := hh y; simp only [hw, ite_false, nonpos_iff_eq_zero] at this
                  simp [this])
          _ = Pr{let z ← commit}[wOf z = x₀.2] * R₀ := tsum_mul_ite_const _ _ _
          _ ≤ δ * R₀ := mul_le_mul' ((hent _).trans hεδ) le_rfl
          _ = δ * ∑' y, Pr{let z ← commit}[z = y] * R y c := by
              simp only [hR, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      | none =>
        let R₀ := Pr{let r ← ubatch commit wOf respond true μ k (i + 1) none vis [] []}[
          Ec c (r.1, r.2.1, r.2.2.1)]
        have hR : ∀ y, (respond y c).1 = false → R y c = R₀ := fun y hr => by
          simp only [R, b, bnext, hr, Bool.false_eq_true, ite_false]
          exact prEvent_ubatch_vis commit wOf respond μ _ _ _ _ _ _
        have hh : ∀ y, h y c ≤ if (respond y c).1 = false ∧ wOf y = x₀.2 then 1 else 0 := fun y => by
          simp only [h, bnext]
          cases hr : (respond y c).1
          · simp only [Bool.false_eq_true, ite_false, cntP]
            by_cases h1 : (μ, wOf y) = x₀
            · subst h1; simp
            · simp [h1]
          · simp [cntP]
        calc ∑' y, Pr{let z ← commit}[z = y] * (h y c * R y c)
            ≤ ∑' y, Pr{let z ← commit}[z = y] *
                (if (respond y c).1 = false ∧ wOf y = x₀.2 then R₀ else 0) :=
              tsum_le_tsum fun y => mul_le_mul' le_rfl (by
                split_ifs with hw
                · rw [hR y hw.1]
                  exact mul_le_of_le_one_left' (by simpa [hw] using hh y)
                · have := hh y; simp only [hw, ite_false, nonpos_iff_eq_zero] at this
                  simp [this])
          _ = Pr{let z ← commit}[(respond z c).1 = false ∧ wOf z = x₀.2] * R₀ :=
              tsum_mul_ite_const _ _ _
          _ ≤ δ * Pr{let z ← commit}[(respond z c).1 = false] * R₀ :=
              mul_le_mul' (hδ c x₀.2) le_rfl
          _ = δ * ∑' y, Pr{let z ← commit}[z = y] *
                (if (respond y c).1 = false then R₀ else 0) := by
              rw [tsum_mul_ite_const, mul_assoc]
          _ ≤ δ * ∑' y, Pr{let z ← commit}[z = y] * R y c := by
              refine mul_le_mul' le_rfl (tsum_le_tsum fun y => mul_le_mul' le_rfl ?_)
              split_ifs with hr
              · rw [hR y hr]
              · exact zero_le
    -- assemble
    refine hEx.trans ?_
    rw [hPr]
    set T := ∑' y, Pr{let z ← commit}[z = y] * ∑' c, Pr{let z ← ($ᵗ C)}[z = c] * R y c with hT
    have hsplit : ∑' y, Pr{let z ← commit}[z = y] * ∑' c, Pr{let z ← ($ᵗ C)}[z = c] *
        ((cntP x₀ hidB + h y c + k * δ) * R y c) =
        (cntP x₀ hidB + k * δ) * T + ∑' y, Pr{let z ← commit}[z = y] *
          ∑' c, Pr{let z ← ($ᵗ C)}[z = c] * (h y c * R y c) := by
      rw [hT, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_congr fun y => ?_
      have hc : ∀ c, Pr{let z ← ($ᵗ C)}[z = c] * ((cntP x₀ hidB + h y c + k * δ) * R y c) =
          (cntP x₀ hidB + k * δ) * (Pr{let z ← ($ᵗ C)}[z = c] * R y c) +
            Pr{let z ← ($ᵗ C)}[z = c] * (h y c * R y c) := fun c => by ring
      simp_rw [hc]
      rw [tsum_add, ENNReal.tsum_mul_left]
      ring
    rw [hsplit]
    have hswap : ∑' y, Pr{let z ← commit}[z = y] * ∑' c, Pr{let z ← ($ᵗ C)}[z = c] * (h y c * R y c) ≤
        δ * ∑' y, Pr{let z ← commit}[z = y] * ∑' c, Pr{let z ← ($ᵗ C)}[z = c] * R y c := by
      simp only [← ENNReal.tsum_mul_left]
      rw [tsum_comm, tsum_comm (f := fun y c => δ * (Pr{let z ← commit}[z = y] *
        (Pr{let z ← ($ᵗ C)}[z = c] * R y c)))]
      refine tsum_le_tsum fun c => ?_
      have := mul_le_mul' (le_refl (Pr{let z ← ($ᵗ C)}[z = c])) (hnew c)
      simp only [← ENNReal.tsum_mul_left] at this
      calc ∑' y, Pr{let z ← commit}[z = y] * (Pr{let z ← ($ᵗ C)}[z = c] * (h y c * R y c))
          = ∑' y, Pr{let z ← ($ᵗ C)}[z = c] * (Pr{let z ← commit}[z = y] * (h y c * R y c)) :=
            tsum_congr fun y => by ring
        _ ≤ ∑' y, Pr{let z ← ($ᵗ C)}[z = c] * (δ * (Pr{let z ← commit}[z = y] * R y c)) := this
        _ = ∑' y, δ * (Pr{let z ← commit}[z = y] * (Pr{let z ← ($ᵗ C)}[z = c] * R y c)) :=
            tsum_congr fun y => by ring
    calc (cntP x₀ hidB + k * δ) * T + ∑' y, Pr{let z ← commit}[z = y] *
          ∑' c, Pr{let z ← ($ᵗ C)}[z = c] * (h y c * R y c)
        ≤ (cntP x₀ hidB + k * δ) * T + δ * T := add_le_add le_rfl hswap
      _ = (cntP x₀ hidB + ((k + 1 : ℕ) : ℝ≥0∞) * δ) * T := by push_cast; ring

lemma bstep2_ghost_none (t : Idx M W) (ht : ¬ t.isLaunch) (v : VS M W C (ℕ × Z))
    (z) (hz : z ∈ support (bstep2 S κ commit wOf respond t v)) : z.2.2 = none := by
  cases t with
  | coin n =>
    simp only [bstep2, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz; rfl
  | hash μ w =>
    simp only [bstep2, support_map, Set.mem_image] at hz
    obtain ⟨y, _, rfl⟩ := hz; rfl
  | launch μ => exact absurd trivial ht
  | reveal =>
    simp only [bstep2, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl

lemma probeB_eq_false (t : Idx M W) (ht : ¬ t.isHash) (g : List ((M × W) × C)) :
    probeB t g = false := by
  cases t with
  | hash μ w => exact absurd trivial ht
  | _ => rfl

/-- The spread of a launch's hidden entries: at most `S δ` per unit of probability of the
launch's visible outcome. -/
lemma bstep2_spread {ε δ : ℝ≥0∞} (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε) (hεδ : ε ≤ δ)
    (hδ : ∀ c w₀, Pr{let y ← commit}[(respond y c).1 = false ∧ wOf y = w₀] ≤
      δ * Pr{let y ← commit}[(respond y c).1 = false])
    (t : Idx M W) (v : VS M W C (ℕ × Z)) (u : (bspec M W C Z).Range t) (v' : VS M W C (ℕ × Z))
    (t₀ : Idx M W) :
    Pr{let z ← bstep2 S κ commit wOf respond t v}[z.1 = u ∧ z.2.1 = v' ∧
        ∃ g, z.2.2 = some g ∧ probeB t₀ g = true] ≤
      (S * δ) * Pr{let z ← bstep2 S κ commit wOf respond t v}[z.1 = u ∧ z.2.1 = v'] := by
  classical
  have hzero : (∀ z ∈ support (bstep2 S κ commit wOf respond t v), z.2.2 = none) →
      Pr{let z ← bstep2 S κ commit wOf respond t v}[z.1 = u ∧ z.2.1 = v' ∧
        ∃ g, z.2.2 = some g ∧ probeB t₀ g = true] = 0 := fun hn =>
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨_, _, g, hg, _⟩ => by
      rw [hn z hz] at hg; exact absurd hg (by simp)
  by_cases hl : t.isLaunch
  swap
  · rw [hzero (bstep2_ghost_none S κ commit wOf respond t hl v)]; exact zero_le
  cases t with
  | coin n => exact absurd hl (by simp [Idx.isLaunch])
  | hash μ w => exact absurd hl (by simp [Idx.isLaunch])
  | reveal => exact absurd hl (by simp [Idx.isLaunch])
  | launch μ =>
    by_cases hc : v.ctr μ + S ≤ κ
    swap
    · rw [hzero (fun z hz => by
        simp only [bstep2, hc, ite_false, support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl)]
      exact zero_le
    cases t₀ with
    | hash μ₀ w₀ =>
      simp only [bstep2, hc, ite_true, prEvent_map]
      let E : List C × Option (ℕ × Z) × List ((M × W) × C) → Prop := fun r =>
        (some r.1 : Option (List C)) = u ∧
          (⟨r.2.2, addS v.ctr μ S, some r.2.1⟩ : VS M W C (ℕ × Z)) = v'
      have hle := ubatch_count_le commit wOf respond hent hεδ hδ μ (μ₀, w₀) S 0 none v.vis [] E
      simp only [cntP, List.countP_nil, CharP.cast_eq_zero, zero_add] at hle
      refine le_trans ?_ hle
      refine prEvent_le_tsum_prEvent_mul_cost _ _ _ fun r hr => ?_
      obtain ⟨h1, h2, g, hg, hp⟩ := hr
      simp only [Option.some.injEq] at hg
      subst hg
      have hE : E (r.1, r.2.1, r.2.2.1) := ⟨h1, h2⟩
      simp only [hE, ite_true]
      simp only [probeB, List.any_eq_true, decide_eq_true_eq] at hp
      obtain ⟨g, hg, hgx⟩ := hp
      have : 0 < r.2.2.2.countP (fun g => decide (g.1 = (μ₀, w₀))) :=
        List.countP_pos_iff.2 ⟨g, hg, by simpa using hgx⟩
      exact_mod_cast this
    | _ =>
      rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · rintro z ⟨_, _, g, _, hp⟩
        simp [probeB] at hp

/-! ## The assembled bound -/

/-- The initial batch hybrid state. -/
def buInit : VS M W C (ℕ × Z) × List (List ((M × W) × C)) × Bool :=
  (⟨[], fun _ => 0, none⟩, [], false)

variable (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)

/-- **`cor:batch`** (sec-minent.tex), classical ROM, exact form of the bound.

Batched signing with `S` attempts per launch: a launch on `μ` is allowed only if
`ctr μ + S ≤ κ` and charges `S` at launch; it draws all `S` masks, sets and leaks every
`c̃_i = H(μ ‖ w_i)`; `reveal` opens `i*` (first accepted attempt) with its `z`, or that none was
accepted. `Sim_batch` (`bsimImpl`) samples each `c̃_i` uniformly, runs the simulated attempt only
while none is accepted, and programs `H` at the accepted attempt only. For any adaptive
adversary with at most `q` hash queries and at most `Ab` launches (so `A = S · Ab` attempts), the
views are within `Ab · S (q + A + S) ε + Ab · q · S (ε / p₀)`, i.e.
`A (q + A + S) ε + A q ε / p₀`.

Hypotheses as in `thm_rej` (`hent` = `lem:minent`, `hp₀`, `hshift` = `lem:shift`). Differences
from the paper: as in `thm_rej` (abstract attempt, `Ab` a bound on launch queries, aborts as
unread leaks, one pending batch); the `c̃` list is leaked at once and `(i*, z)` together (an abort
between them is the adversary ignoring `z`, which is drawn at launch anyway). -/
theorem cor_batch {α : Type} [MeasurableSpace α] {ε p₀ : ℝ≥0∞}
    (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ Pr{let y ← commit}[(respond y c).1 = false]) (hp0 : p₀ ≠ 0)
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    (oa : OracleComp (bspec M W C Z) α) {q Ab : ℕ}
    (hq : oa.IsQueryBoundP Idx.isHash q) (hA : oa.IsQueryBoundP Idx.isLaunch Ab) :
    measureETVDist ((simulateQ (brealImpl S κ commit wOf respond) oa).run' rInit)
      ((simulateQ (bsimImpl S κ simAtt simPoint) oa).run' rInit) ≤
      Ab * (S * ((q + S * Ab + S : ℕ) * ε)) + (Ab * q : ℝ≥0∞) * (S * (ε / p₀)) := by
  have htop : p₀ ≠ ⊤ := by
    obtain c := (inferInstance : Nonempty C).some
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((hp₀ c).trans (prEvent_le_one _))
  have hεδ : ε ≤ ε / p₀ := by
    obtain c := (inferInstance : Nonempty C).some
    have hp1 : p₀ ≤ 1 := (hp₀ c).trans (prEvent_le_one _)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp0) (Or.inl htop)]
    exact mul_le_of_le_one_right' hp1
  have e0 : proj0B (buInit (M := M) (W := W) (C := C) (Z := Z)) = rInit := rfl
  have e2 : proj2B (buInit (M := M) (W := W) (C := C) (Z := Z)) = rInit := rfl
  have hreal : (simulateQ (brealImpl S κ commit wOf respond) oa).run' rInit =
      (simulateQ (buImpl S κ commit wOf respond true false) oa).run' buInit := by
    rw [run'_bG0_eq_real, e0]
  rw [hreal]
  have hsim := run'_bG2_evalDistEq_sim S κ commit wOf respond simAtt simPoint hshift oa buInit
  rw [e2] at hsim
  rw [← tv_congr_right _ _ _ hsim]
  have hA' := tv_bG0_bG1_le S κ commit wOf respond hent oa hq hA buInit rfl
  have hB := tv_bG2_bG1_le_flag S κ commit wOf respond oa buInit
  rw [measureETVDist_comm] at hB
  have hflag : Pr{let z ← ((simulateQ (buImpl S κ commit wOf respond false true) oa).run buInit)}[
      z.2.2.2 = true] ≤ (Ab * q : ℝ≥0∞) * (S * (ε / p₀)) := by
    rw [buImpl_G2_eq_ghost]
    exact prEvent_ghost_flag_le (bstep2 S κ commit wOf respond) probeB Idx.isHash Idx.isLaunch
      (fun t ht g => probeB_eq_false t ht g)
      (fun t ht v z hz => bstep2_ghost_none S κ commit wOf respond t ht v z hz)
      (bstep2_spread S κ commit wOf respond hent hεδ
        (delta_of_entropy commit wOf respond hent hp₀ hp0))
      oa hq hA _
  calc _ ≤ _ := measureETVDist_triangle _
        ((simulateQ (buImpl S κ commit wOf respond true true) oa).run' buInit) _
    _ ≤ _ := add_le_add hA' (hB.trans hflag)

lemma nat_batch_six (S Ab q : ℕ) :
    Ab * (S * (q + S * Ab + S)) + 3 * (Ab * q * S) ≤ 6 * (S * Ab) * (q + S * Ab) := by
  rcases Nat.eq_zero_or_pos Ab with h | h
  · subst h; simp
  · have hS : S ≤ S * Ab := Nat.le_mul_of_pos_right S h
    have : Ab * (S * S) ≤ Ab * (S * (S * Ab)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS)
    nlinarith

/-- **`cor:batch`** with the paper's constant: under `p₀ > 1/3`, the views are within
`6 A (q + A) ε` with `A = S · Ab` attempts. -/
theorem cor_batch_six {α : Type} [MeasurableSpace α] {ε p₀ : ℝ≥0∞}
    (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ Pr{let y ← commit}[(respond y c).1 = false]) (hp3 : 1 / 3 < p₀)
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    (oa : OracleComp (bspec M W C Z) α) {q Ab : ℕ}
    (hq : oa.IsQueryBoundP Idx.isHash q) (hA : oa.IsQueryBoundP Idx.isLaunch Ab) :
    measureETVDist ((simulateQ (brealImpl S κ commit wOf respond) oa).run' rInit)
      ((simulateQ (bsimImpl S κ simAtt simPoint) oa).run' rInit) ≤
      6 * ((S * Ab : ℕ) : ℝ≥0∞) * ((q + S * Ab : ℕ) : ℝ≥0∞) * ε := by
  have hp0 : p₀ ≠ 0 := (lt_of_le_of_lt (zero_le) hp3).ne'
  refine (cor_batch S κ commit wOf respond simAtt simPoint hent hp₀ hp0 hshift oa hq hA).trans ?_
  have h3 : ε / p₀ ≤ 3 * ε := by
    calc ε / p₀ ≤ ε / (1 / 3) := ENNReal.div_le_div_left hp3.le ε
      _ = 3 * ε := by rw [one_div, ENNReal.div_eq_inv_mul, inv_inv]
  calc (Ab : ℝ≥0∞) * (S * ((q + S * Ab + S : ℕ) * ε)) + (Ab * q : ℝ≥0∞) * (S * (ε / p₀))
      ≤ (Ab : ℝ≥0∞) * (S * ((q + S * Ab + S : ℕ) * ε)) + (Ab * q : ℝ≥0∞) * (S * (3 * ε)) := by
        gcongr
    _ = ((Ab * (S * (q + S * Ab + S)) + 3 * (Ab * q * S) : ℕ) : ℝ≥0∞) * ε := by push_cast; ring
    _ ≤ ((6 * (S * Ab) * (q + S * Ab) : ℕ) : ℝ≥0∞) * ε := by
        gcongr; exact nat_batch_six S Ab q
    _ = 6 * ((S * Ab : ℕ) : ℝ≥0∞) * ((q + S * Ab : ℕ) : ℝ≥0∞) * ε := by push_cast; ring

end LeanGames.Batch
