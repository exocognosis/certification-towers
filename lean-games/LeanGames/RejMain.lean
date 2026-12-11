import LeanGames.RejHops

/-!
# `thm:rej` (sec-minent.tex): rejected attempts are simulatable, classical ROM

`thm_rej` assembles `G₀ = F^leak`, `G₀ → G₁`, `G₁ → G₂` (with the ghost lemma) and `G₂ = Sim`.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Rej

variable {M W C Z : Type} [DecidableEq M] [DecidableEq W] [SampleableType C] {St : Type}
variable (κ : ℕ) (commit : ProbComp St) (wOf : St → W) (respond : St → C → Bool × Z)

lemma prEvent_bind_pure' {β γ : Type} (mx : ProbComp β) (f : β → γ) (P : γ → Prop) :
    Pr{let z ← (mx >>= fun a => pure (f a))}[P z] = Pr{let a ← mx}[P (f a)] := by
  rw [bind_pure_comp]
  simp

lemma step2_ghost_none (t : Idx M W) (ht : ¬ t.isLaunch) (v : VS M W C Z)
    (z) (hz : z ∈ support (step2 κ commit wOf respond t v)) : z.2.2 = none := by
  cases t with
  | coin n =>
    simp only [step2, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz; rfl
  | hash μ w =>
    simp only [step2, support_map, Set.mem_image] at hz
    obtain ⟨y, _, rfl⟩ := hz; rfl
  | launch μ => exact absurd trivial ht
  | reveal =>
    simp only [step2, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl

lemma probe_eq_false (t : Idx M W) (ht : ¬ t.isHash) (g : (M × W) × C) : probe t g = false := by
  cases t with
  | hash μ w => exact absurd trivial ht
  | _ => rfl

/-- The conditional spread of a rejected attempt's point, for the ghost lemma. -/
lemma step2_spread {δ : ℝ≥0∞}
    (hδ : ∀ c w₀, Pr{let y ← commit}[(respond y c).1 = false ∧ wOf y = w₀] ≤
      δ * Pr{let y ← commit}[(respond y c).1 = false])
    (t : Idx M W) (v : VS M W C Z) (u : (spec M W C Z).Range t) (v' : VS M W C Z) (t₀ : Idx M W) :
    Pr{let z ← step2 κ commit wOf respond t v}[z.1 = u ∧ z.2.1 = v' ∧
        ∃ g, z.2.2 = some g ∧ probe t₀ g = true] ≤
      δ * Pr{let z ← step2 κ commit wOf respond t v}[z.1 = u ∧ z.2.1 = v'] := by
  classical
  have hzero : (∀ z ∈ support (step2 κ commit wOf respond t v), z.2.2 = none) →
      Pr{let z ← step2 κ commit wOf respond t v}[z.1 = u ∧ z.2.1 = v' ∧
        ∃ g, z.2.2 = some g ∧ probe t₀ g = true] = 0 := fun hn =>
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨_, _, g, hg, _⟩ => by
      rw [hn z hz] at hg; exact absurd hg (by simp)
  by_cases hl : t.isLaunch
  swap
  · rw [hzero (step2_ghost_none κ commit wOf respond t hl v)]; exact zero_le
  cases t with
  | coin n => exact absurd hl (by simp [Idx.isLaunch])
  | hash μ w => exact absurd hl (by simp [Idx.isLaunch])
  | reveal => exact absurd hl (by simp [Idx.isLaunch])
  | launch μ =>
    by_cases hc : v.ctr μ < κ
    swap
    · rw [hzero (fun z hz => by
        simp only [step2, hc, ite_false, support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl)]
      exact zero_le
    simp only [step2, hc, ite_true]
    let F : St → C → (spec M W C Z).Range (.launch μ) × VS M W C Z × Option ((M × W) × C) :=
      fun y c => (some c, recState v μ (μ, wOf y) c (respond y c), recGhost (μ, wOf y) c (respond y c))
    have hswap := EvalDistEq.bind_bind_swap commit ($ᵗ C) (fun y c => (pure (F y c) : ProbComp _))
    change Pr{let z ← (commit >>= fun y => ($ᵗ C) >>= fun c => (pure (F y c) : ProbComp _))}[_] ≤
      δ * Pr{let z ← (commit >>= fun y => ($ᵗ C) >>= fun c => (pure (F y c) : ProbComp _))}[_]
    rw [hswap.prEvent_eq, hswap.prEvent_eq, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun c => ?_
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [prEvent_bind_pure', prEvent_bind_pure']
    let rej : VS M W C Z := ⟨v.vis, incr v.ctr μ, some none⟩
    by_cases hcond : (some c : Option C) = u ∧ rej = v'
    swap
    · rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · rintro y ⟨h1, h2, g, hg, _⟩
        cases hr : (respond y c).1
        · apply hcond
          refine ⟨h1, ?_⟩
          rw [← h2]
          simp [F, rej, recState, hr, outcome]
        · simp [F, recGhost, hr] at hg
    · cases t₀ with
      | hash μ₀ w₀ =>
        calc Pr{let y ← commit}[(F y c).1 = u ∧ (F y c).2.1 = v' ∧
              ∃ g, (F y c).2.2 = some g ∧ probe (Idx.hash μ₀ w₀) g = true]
            ≤ Pr{let y ← commit}[(respond y c).1 = false ∧ wOf y = w₀] :=
              prEvent_mono _ _ _ fun y ⟨_, _, g, hg, hp⟩ => by
                cases hr : (respond y c).1
                · simp only [F, recGhost, hr, Bool.false_eq_true, ite_false,
                    Option.some.injEq] at hg
                  subst hg
                  simp only [probe, decide_eq_true_eq, Prod.mk.injEq] at hp
                  exact ⟨rfl, hp.2⟩
                · simp [F, recGhost, hr] at hg
          _ ≤ δ * Pr{let y ← commit}[(respond y c).1 = false] := hδ c w₀
          _ ≤ δ * Pr{let y ← commit}[(F y c).1 = u ∧ (F y c).2.1 = v'] := by
              refine mul_le_mul' le_rfl (prEvent_mono _ _ _ fun y hr => ?_)
              refine ⟨hcond.1, ?_⟩
              rw [← hcond.2]
              simp [F, rej, recState, hr, outcome]
      | _ =>
        rw [prEvent_eq_zero_of_forall_not]
        · exact zero_le
        · rintro y ⟨_, _, g, _, hp⟩
          simp [probe] at hp

/-- The conditional point probability given rejection is at most `ε / p₀`. -/
lemma delta_of_entropy {ε p₀ : ℝ≥0∞} (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ Pr{let y ← commit}[(respond y c).1 = false]) (hp0 : p₀ ≠ 0) (c : C) (w₀ : W) :
    Pr{let y ← commit}[(respond y c).1 = false ∧ wOf y = w₀] ≤
      ε / p₀ * Pr{let y ← commit}[(respond y c).1 = false] := by
  have htop : p₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((hp₀ c).trans (prEvent_le_one _))
  calc Pr{let y ← commit}[(respond y c).1 = false ∧ wOf y = w₀]
      ≤ Pr{let y ← commit}[wOf y = w₀] := prEvent_mono _ _ _ fun _ h => h.2
    _ ≤ ε := hent w₀
    _ = ε / p₀ * p₀ := (ENNReal.div_mul_cancel hp0 htop).symm
    _ ≤ ε / p₀ * Pr{let y ← commit}[(respond y c).1 = false] := mul_le_mul' le_rfl (hp₀ c)

/-- The initial state of `F^leak` and `Sim`: empty oracle, zero counters, nothing pending. -/
def rInit : RState M W C Z := ⟨fun _ _ => none, fun _ => 0, none⟩

/-- The initial hybrid state. -/
def uInit : VS M W C Z × List ((M × W) × C) × Bool := (⟨[], fun _ => 0, none⟩, [], false)

lemma tv_congr_right {β : Type} [MeasurableSpace β] (mx my my' : ProbComp β) (h : my =ᵈ my') :
    measureETVDist mx my = measureETVDist mx my' := by
  unfold measureETVDist
  rw [h.evalDist_eq]

variable (simAtt : C → ProbComp (Option Z)) (simPoint : Z → C → W)

/-- **`thm:rej`** (sec-minent.tex), classical ROM, exact form of the bound.

Model. An attempt is an abstract commit–challenge–response: mask `y ← commit`, commitment
`wOf y : W`, response `respond y c̃ = (b, z)`. Hypotheses:
* `hent` (`lem:minent`): `Pr[wOf y = w] ≤ ε` for every `w` (`ε = 2^{-H∞}`);
* `hp₀`: `Pr[b = 0 | c̃] ≥ p₀ > 0` for every challenge seed;
* `hshift` (`lem:shift`): for every `c̃`, the real `(b, z, point)` — `some (z, wOf y)` if accepted,
  `none` if rejected — has the distribution of `Sim`'s `(b, z, simPoint z c̃)`.

The adversary is any `OracleComp` over `spec` (own coins, `H`, launch, reveal), adaptive, making
at most `q` hash queries and at most `A` launches (refused launches count too). `F^leak`
(`realImpl`) and `Sim` (`simImpl`) both keep one counter per `μ` charged at launch and refuse at
`κ`; the adversary's output (its whole view if it wishes) is compared in total variation:
`A (q + A) ε + A q (ε / p₀)`.

Differences from the paper: types are arbitrary except that `C` has a uniform sampler; the attempt is abstract (HighBits, SampleInBall,
w1Encode, the FIPS 204 checks and the key are folded into `commit`, `wOf`, `respond`, and
`lem:shift` is a hypothesis); `A` is a bound on launch queries rather than the realized
`A_all ≤ κ Q_S`; aborts are modelled by the adversary not calling `reveal` and ignoring
answers; sequential (one pending attempt). The bound is tighter than the paper's
`A (4 q + 5A/2) ε`: the `G₀ → G₁` collision check runs over hidden and visible entries together,
so every attempt hitting an earlier attempt's point is already paid there at `ε`; `G₁` and `G₂`
then differ only when a hash query hits a hidden key, so only the `q A` hash-query pairs pay the
`1/p₀` factor. -/
theorem thm_rej {α : Type} [MeasurableSpace α] {ε p₀ : ℝ≥0∞}
    (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ Pr{let y ← commit}[(respond y c).1 = false]) (hp0 : p₀ ≠ 0)
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    (oa : OracleComp (spec M W C Z) α) {q A : ℕ}
    (hq : oa.IsQueryBoundP Idx.isHash q) (hA : oa.IsQueryBoundP Idx.isLaunch A) :
    measureETVDist ((simulateQ (realImpl κ commit wOf respond) oa).run' rInit)
      ((simulateQ (simImpl κ simAtt simPoint) oa).run' rInit) ≤
      A * ((q + A) * ε) + (A * q : ℝ≥0∞) * (ε / p₀) := by
  have e0 : proj0 (uInit (M := M) (W := W) (C := C) (Z := Z)) = rInit := rfl
  have e2 : proj2 (uInit (M := M) (W := W) (C := C) (Z := Z)) = rInit := rfl
  have hreal : (simulateQ (realImpl κ commit wOf respond) oa).run' rInit =
      (simulateQ (uImpl κ commit wOf respond true false) oa).run' uInit := by
    rw [run'_G0_eq_real, e0]
  rw [hreal]
  have hsim := run'_G2_evalDistEq_sim κ commit wOf respond simAtt simPoint hshift oa uInit
  rw [e2] at hsim
  rw [← tv_congr_right _ _ _ hsim]
  have hA' := tv_G0_G1_le κ commit wOf respond hent oa hq hA uInit rfl
  have hB := tv_G2_G1_le_flag κ commit wOf respond oa uInit
  rw [measureETVDist_comm] at hB
  have hflag : Pr{let z ← ((simulateQ (uImpl κ commit wOf respond false true) oa).run uInit)}[
      z.2.2.2 = true] ≤ (A * q : ℝ≥0∞) * (ε / p₀) := by
    rw [uImpl_G2_eq_ghost]
    exact prEvent_ghost_flag_le (step2 κ commit wOf respond) probe Idx.isHash Idx.isLaunch
      (fun t ht g => probe_eq_false t ht g)
      (fun t ht v z hz => step2_ghost_none κ commit wOf respond t ht v z hz)
      (step2_spread κ commit wOf respond (delta_of_entropy commit wOf respond hent hp₀ hp0))
      oa hq hA _
  calc _ ≤ _ := measureETVDist_triangle _
        ((simulateQ (uImpl κ commit wOf respond true true) oa).run' uInit) _
    _ ≤ _ := add_le_add hA' (hB.trans hflag)

/-- **`thm:rej`** with the paper's constant: under `p₀ > 1/3`, the views differ by at most
`5 A (q + A) ε` (the proof gives `4 A (q + A) ε`, `thm_rej_four`). -/
theorem thm_rej_four {α : Type} [MeasurableSpace α] {ε p₀ : ℝ≥0∞}
    (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ Pr{let y ← commit}[(respond y c).1 = false]) (hp3 : 1 / 3 < p₀)
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    (oa : OracleComp (spec M W C Z) α) {q A : ℕ}
    (hq : oa.IsQueryBoundP Idx.isHash q) (hA : oa.IsQueryBoundP Idx.isLaunch A) :
    measureETVDist ((simulateQ (realImpl κ commit wOf respond) oa).run' rInit)
      ((simulateQ (simImpl κ simAtt simPoint) oa).run' rInit) ≤ 4 * A * (q + A) * ε := by
  have hp0 : p₀ ≠ 0 := (lt_of_le_of_lt (zero_le) hp3).ne'
  refine (thm_rej κ commit wOf respond simAtt simPoint hent hp₀ hp0 hshift oa hq hA).trans ?_
  have h3 : ε / p₀ ≤ 3 * ε := by
    calc ε / p₀ ≤ ε / (1 / 3) := ENNReal.div_le_div_left hp3.le ε
      _ = 3 * ε := by rw [one_div, ENNReal.div_eq_inv_mul, inv_inv]
  calc (A : ℝ≥0∞) * ((q + A) * ε) + (A * q : ℝ≥0∞) * (ε / p₀)
      ≤ A * ((q + A) * ε) + (A * q : ℝ≥0∞) * (3 * ε) := by gcongr
    _ ≤ A * ((q + A) * ε) + 3 * (A * ((q + A) * ε)) := by
        gcongr ?_ + ?_
        · exact le_rfl
        · calc (A * q : ℝ≥0∞) * (3 * ε) = 3 * (A * (q * ε)) := by ring
            _ ≤ 3 * (A * ((q + A) * ε)) := by gcongr; exact le_self_add
    _ = 4 * A * (q + A) * ε := by ring

/-- **`thm:rej`** with the paper's constant `5 A (q_H + A_all) 2^{-H∞}` under `p₀ > 1/3`. -/
theorem thm_rej_five {α : Type} [MeasurableSpace α] {ε p₀ : ℝ≥0∞}
    (hent : ∀ w, Pr{let y ← commit}[wOf y = w] ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ Pr{let y ← commit}[(respond y c).1 = false]) (hp3 : 1 / 3 < p₀)
    (hshift : ∀ c, ((fun y => realOut wOf respond y c) <$> commit) =ᵈ
      ((fun o => o.map fun z => (z, simPoint z c)) <$> simAtt c))
    (oa : OracleComp (spec M W C Z) α) {q A : ℕ}
    (hq : oa.IsQueryBoundP Idx.isHash q) (hA : oa.IsQueryBoundP Idx.isLaunch A) :
    measureETVDist ((simulateQ (realImpl κ commit wOf respond) oa).run' rInit)
      ((simulateQ (simImpl κ simAtt simPoint) oa).run' rInit) ≤ 5 * A * (q + A) * ε :=
  (thm_rej_four κ commit wOf respond simAtt simPoint hent hp₀ hp3 hshift oa hq hA).trans
    (by gcongr; norm_num)

end LeanGames.Rej
