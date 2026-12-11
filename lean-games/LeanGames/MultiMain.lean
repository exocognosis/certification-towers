import LeanGames.MultiProj

/-!
# `cor:batch` for many keys on one shared oracle: the bound

* `tv_mG0_mG1_le`: `G₀ → G₁` (collision hop over the shared cache): `Ab · S (q + A + S) ε`, every
  batch's collisions counted against every key's entries.
* `tv_mG2_mG1_le_flag`, `mstep2_spread`: `G₁ → G₂` (ghost hop) with `δ = ε / p₀` per attempt, a
  hash query on any key probing the hidden entries of every key's batches.
* `cor_batch_multi_exact`, `cor_batch_multi`, `cor_batch_multi_six`: the assembled bounds, with
  `A = S · Ab` the total over all keys of attempts launched, the launches split adaptively.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.MultiBatch

open LeanGames.Rej LeanGames.Batch

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {K M W C Z : Type} [DecidableEq K] [DecidableEq M] [DecidableEq W] [SampleableType C]
  {St : Type}
variable (S κ : ℕ) (commit : K → ProbComp St) (wOf : K → St → W)
  (respond : K → St → C → Bool × Z)

/-! ## `G₀ → G₁` -/

/-- Size of the defined part of the shared oracle in the hybrids. -/
def msize (s : HS K M W C Z) : ℕ := s.1.vis.length + s.2.1.flatten.length

lemma muImpl_size_le (readHid prog : Bool) (t : MIdx K M W) (s : HS K M W C Z)
    (z) (hz : z ∈ support ((muImpl S κ commit wOf respond readHid prog t).run s)) :
    msize s ≤ msize z.2 ∧
      msize z.2 ≤ msize s + (if t.isHash then 1 else 0) + (if t.isLaunch then S else 0) := by
  obtain ⟨v, h, f⟩ := s
  rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
  · simp only [muImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz
    simp [MIdx.isHash, MIdx.isLaunch]
  · simp only [muImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz
    simp [MIdx.isHash, MIdx.isLaunch]
  · simp only [muImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [msize, MIdx.isHash, MIdx.isLaunch]
    · simp only [mvisHash] at hz
      split at hz
      · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp [msize, MIdx.isHash, MIdx.isLaunch]
      · simp only [map_bind, map_pure, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hz
        obtain ⟨c, _, rfl⟩ := hz
        simp [msize, MIdx.isHash, MIdx.isLaunch]; omega
  · simp only [muImpl, StateT.run_mk] at hz
    split_ifs at hz
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      have := ubatch_length (commit k) (wOf k) (respond k) _ (k, μ) S 0 none v.vis [] h.flatten r hr
      simp only [List.length_nil, add_zero] at this
      simp only [msize, List.flatten_cons, List.length_append, MIdx.isHash, MIdx.isLaunch]
      simp; omega
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [MIdx.isHash, MIdx.isLaunch]
  · simp only [muImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp [msize, MIdx.isHash, MIdx.isLaunch]

/-- **Hop `G₀ → G₁` for many keys.** With at most `q` hash queries and at most `Ab` launches over
all keys (`A = S · Ab`), `G₀` and `G₁` are within `Ab · S (q + A + S) ε`: each batch's collisions
are counted against the whole shared oracle. -/
theorem tv_mG0_mG1_le {α : Type} [MeasurableSpace α] {ε : ℝ≥0∞}
    (hent : ∀ k w, Pr{let y ← commit k}[wOf k y = w] ≤ ε)
    (oa : OracleComp (mspec K M W C Z) α) {q Ab : ℕ}
    (hq : oa.IsQueryBoundP MIdx.isHash q) (hA : oa.IsQueryBoundP MIdx.isLaunch Ab)
    (u₀ : HS K M W C Z) (hu₀ : msize u₀ = 0) :
    measureETVDist ((simulateQ (muImpl S κ commit wOf respond true false) oa).run' u₀)
      ((simulateQ (muImpl S κ commit wOf respond true true) oa).run' u₀) ≤
      Ab * (S * ((q + S * Ab + S : ℕ) * ε)) := by
  have h := measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad
    (muImpl S κ commit wOf respond true false) (muImpl S κ commit wOf respond true true)
    (fun s => q + S * Ab < msize s) MIdx.isLaunch (ε := S * ((q + S * Ab + S : ℕ) * ε))
    ?_ ?_ ?_ oa hA u₀
  · have h0 : Pr{let z ← ((simulateQ (muImpl S κ commit wOf respond true false) oa).run u₀)}[
        q + S * Ab < msize z.2] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
        have := size_le_of_queryBound_w (muImpl S κ commit wOf respond true false) msize
          MIdx.isHash MIdx.isLaunch S
          (fun t s z hz => (muImpl_size_le S κ commit wOf respond true false t s z hz).2)
          oa hq hA u₀ z hz
        omega
    rwa [h0, add_zero] at h
  · intro t ht s hs
    rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
    · exact absurd ht (by simp [MIdx.isLaunch])
    · exact absurd ht (by simp [MIdx.isLaunch])
    · exact absurd ht (by simp [MIdx.isLaunch])
    · let : MeasurableSpace ((mspec K M W C Z).Range (MIdx.sig k (.launch μ)) × HS K M W C Z) := ⊤
      let : MeasurableSpace (List C × Option (ℕ × Z) × List (((K × M) × W) × C) ×
        List (((K × M) × W) × C)) := ⊤
      obtain ⟨v, h, f⟩ := s
      simp only [muImpl, StateT.run_mk]
      split_ifs with hc
      · simp only [map_eq_bind_pure_comp]
        refine (measureETVDist_bind_right_le _ _ _).trans ?_
        refine (tv_ubatch_le (commit k) (wOf k) (respond k) (hent k) (k, μ) S 0 none v.vis []
          h.flatten).trans ?_
        simp only [msize, not_lt] at hs
        simp only [List.length_nil, add_zero]
        exact mul_le_mul' le_rfl (mul_le_mul' (Nat.cast_le.2 (by omega)) le_rfl)
      · simp
    · exact absurd ht (by simp [MIdx.isLaunch])
  · intro t ht s _
    rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
    · rfl
    · rfl
    · rfl
    · exact absurd trivial ht
    · rfl
  · intro t s hs z hz
    exact lt_of_lt_of_le hs (muImpl_size_le S κ commit wOf respond true false t s z hz).1

/-! ## `G₁ → G₂` -/

lemma muImpl_flag_mono (readHid prog : Bool) (t : MIdx K M W) (s : HS K M W C Z)
    (hs : s.2.2 = true)
    (z) (hz : z ∈ support ((muImpl S κ commit wOf respond readHid prog t).run s)) :
    z.2.2.2 = true := by
  obtain ⟨v, h, f⟩ := s
  simp only at hs
  subst hs
  rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
  · simp only [muImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz; rfl
  · simp only [muImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz; rfl
  · simp only [muImpl, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨y, _, rfl⟩ := hz
      simp
  · simp only [muImpl, StateT.run_mk] at hz
    split_ifs at hz
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨r, _, rfl⟩ := hz; rfl
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
  · simp only [muImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl

theorem tv_mG2_mG1_le_flag {α : Type} [MeasurableSpace α] (oa : OracleComp (mspec K M W C Z) α)
    (u₀ : HS K M W C Z) :
    measureETVDist ((simulateQ (muImpl S κ commit wOf respond false true) oa).run' u₀)
      ((simulateQ (muImpl S κ commit wOf respond true true) oa).run' u₀) ≤
      Pr{let z ← (simulateQ (muImpl S κ commit wOf respond false true) oa).run u₀}[
        z.2.2.2 = true] := by
  refine measureETVDist_simulateQ_run'_le_prEvent_bad _ _ (fun s => s.2.2 = true) ?_
    (fun t s hs z hz => muImpl_flag_mono S κ commit wOf respond false true t s hs z hz)
    (fun t s hs z hz => muImpl_flag_mono S κ commit wOf respond true true t s hs z hz) oa u₀
  intro t s hs Q
  obtain ⟨v, h, f⟩ := s
  rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
  · rfl
  · rfl
  · by_cases hh : lk h.flatten ((k, μ), w) = none
    · congr 1
      simp [muImpl, hh]
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hh
      have hany : h.any (probeM (.sig k (.hash μ w))) = true :=
        any_probeB_of_lk h ((k, μ), w) hh
      rw [prEvent_eq_zero_of_forall_mem_support, prEvent_eq_zero_of_forall_mem_support]
      · intro z hz
        simp only [muImpl, StateT.run_mk, ite_true, hc, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp
      · intro z hz
        simp only [muImpl, StateT.run_mk, Bool.false_eq_true, ite_false, support_map,
          Set.mem_image] at hz
        obtain ⟨y, _, rfl⟩ := hz
        simp [hany]
  · rfl
  · rfl

/-! ## The spread of a batch's hidden entries -/

lemma mstep2_ghost_none (t : MIdx K M W) (ht : ¬ t.isLaunch) (v : MVS K M W C (ℕ × Z))
    (z) (hz : z ∈ support (mstep2 S κ commit wOf respond t v)) : z.2.2 = none := by
  rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
  · simp only [mstep2, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz; rfl
  · simp only [mstep2, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz; rfl
  · simp only [mstep2, support_map, Set.mem_image] at hz
    obtain ⟨y, _, rfl⟩ := hz; rfl
  · exact absurd trivial ht
  · simp only [mstep2, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl

lemma probeM_eq_false (t : MIdx K M W) (ht : ¬ t.isHash) (g : List (((K × M) × W) × C)) :
    probeM t g = false := by
  rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
  · rfl
  · rfl
  · exact absurd trivial ht
  · rfl
  · rfl

/-- The spread of a launch's hidden entries (any key): at most `S δ` per unit of probability of
the launch's visible outcome, for any fixed hash query on any key. -/
lemma mstep2_spread {ε δ : ℝ≥0∞} (hent : ∀ k w, Pr{let y ← commit k}[wOf k y = w] ≤ ε)
    (hεδ : ε ≤ δ)
    (hδ : ∀ k c w₀, Pr{let y ← commit k}[(respond k y c).1 = false ∧ wOf k y = w₀] ≤
      δ * Pr{let y ← commit k}[(respond k y c).1 = false])
    (t : MIdx K M W) (v : MVS K M W C (ℕ × Z)) (u : (mspec K M W C Z).Range t)
    (v' : MVS K M W C (ℕ × Z)) (t₀ : MIdx K M W) :
    Pr{let z ← mstep2 S κ commit wOf respond t v}[z.1 = u ∧ z.2.1 = v' ∧
        ∃ g, z.2.2 = some g ∧ probeM t₀ g = true] ≤
      (S * δ) * Pr{let z ← mstep2 S κ commit wOf respond t v}[z.1 = u ∧ z.2.1 = v'] := by
  classical
  have hzero : (∀ z ∈ support (mstep2 S κ commit wOf respond t v), z.2.2 = none) →
      Pr{let z ← mstep2 S κ commit wOf respond t v}[z.1 = u ∧ z.2.1 = v' ∧
        ∃ g, z.2.2 = some g ∧ probeM t₀ g = true] = 0 := fun hn =>
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨_, _, g, hg, _⟩ => by
      rw [hn z hz] at hg; exact absurd hg (by simp)
  by_cases hl : t.isLaunch
  swap
  · rw [hzero (mstep2_ghost_none S κ commit wOf respond t hl v)]; exact zero_le
  rcases t with n | ⟨k, n | ⟨μ, w⟩ | μ | _⟩
  · exact absurd hl (by simp [MIdx.isLaunch])
  · exact absurd hl (by simp [MIdx.isLaunch])
  · exact absurd hl (by simp [MIdx.isLaunch])
  swap
  · exact absurd hl (by simp [MIdx.isLaunch])
  by_cases hc : v.ctr k μ + S ≤ κ
  swap
  · rw [hzero (fun z hz => by
      simp only [mstep2, hc, ite_false, support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl)]
    exact zero_le
  rcases t₀ with n₀ | ⟨k₀, n₀ | ⟨μ₀, w₀⟩ | μ₀ | _⟩
  rotate_left 2
  · simp only [mstep2, hc, ite_true, prEvent_map]
    let E : List C × Option (ℕ × Z) × List (((K × M) × W) × C) → Prop := fun r =>
      (some r.1 : Option (List C)) = u ∧
        (⟨r.2.2, addK v.ctr k μ S, Function.update v.pend k (some r.2.1)⟩ :
          MVS K M W C (ℕ × Z)) = v'
    have hle := ubatch_count_le (commit k) (wOf k) (respond k) (hent k) hεδ (hδ k) (k, μ)
      ((k₀, μ₀), w₀) S 0 none v.vis [] E
    simp only [cntP, List.countP_nil, CharP.cast_eq_zero, zero_add] at hle
    refine le_trans ?_ hle
    refine prEvent_le_tsum_prEvent_mul_cost _ _ _ fun r hr => ?_
    obtain ⟨h1, h2, g, hg, hp⟩ := hr
    simp only [Option.some.injEq] at hg
    subst hg
    have hE : E (r.1, r.2.1, r.2.2.1) := ⟨h1, h2⟩
    simp only [hE, ite_true]
    simp only [probeM, probeB, List.any_eq_true, decide_eq_true_eq] at hp
    obtain ⟨g, hg, hgx⟩ := hp
    have : 0 < r.2.2.2.countP (fun g => decide (g.1 = ((k₀, μ₀), w₀))) :=
      List.countP_pos_iff.2 ⟨g, hg, by simpa using hgx⟩
    exact_mod_cast this
  all_goals
    rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · rintro z ⟨_, _, g, _, hp⟩
      simp [probeM] at hp

/-! ## The assembled bound -/

/-- The initial hybrid state. -/
def muInit : HS K M W C Z := (⟨[], fun _ _ => 0, fun _ => none⟩, [], false)

variable (simAtt : K → C → ProbComp (Option Z)) (simPoint : K → Z → C → W)

/-- **`cor:batch` for many keys on one shared oracle**, classical ROM, exact form.

`Q` signers (keys `k : K`), each with its own attempt (`commit k`, `wOf k`, `respond k`, i.e. its
own `(A, t)` and secret) and its own public simulator (`simAtt k`, `simPoint k`), share one lazily
sampled random oracle on `((k, μ), w)`. A launch names a key `k` and a `μ`; counters are per
`(k, μ)`, charged `S` at launch, a launch refused at `κ`. For any adaptive adversary with at most
`q` hash queries and at most `Ab` launches **in total over all keys** (so `A = S · Ab` attempts),
the real functionality (`mrealImpl`) and `Sim_batch` (`msimImpl`) are within
`Ab · S (q + A + S) ε + Ab · q · S (ε / p₀)`, i.e. `A (q + A + S) ε + A q ε / p₀`.

Hypotheses, uniform in `k`: `hent` (`lem:minent`), `hp₀` (rejection probability), `hshift`
(`lem:shift`, `thm:rej`).

Differences from the paper: those of `Batch.cor_batch`; the oracle is keyed on `(k, μ)` (the
key-binding of `μ = H(tr ‖ M)` is idealized as domain separation, collisions of `μ` across keys
excluded); `Ab` bounds launch queries, refused ones included. -/
theorem cor_batch_multi_exact [Nonempty K] {α : Type} [MeasurableSpace α] {ε p₀ : ℝ≥0∞}
    (hent : ∀ k w, Pr{let y ← commit k}[wOf k y = w] ≤ ε)
    (hp₀ : ∀ k c, p₀ ≤ Pr{let y ← commit k}[(respond k y c).1 = false]) (hp0 : p₀ ≠ 0)
    (hshift : ∀ k c, ((fun y => realOut (wOf k) (respond k) y c) <$> commit k) =ᵈ
      ((fun o => o.map fun z => (z, simPoint k z c)) <$> simAtt k c))
    (oa : OracleComp (mspec K M W C Z) α) {q Ab : ℕ}
    (hq : oa.IsQueryBoundP MIdx.isHash q) (hA : oa.IsQueryBoundP MIdx.isLaunch Ab) :
    measureETVDist ((simulateQ (mrealImpl S κ commit wOf respond) oa).run' mInit)
      ((simulateQ (msimImpl S κ simAtt simPoint) oa).run' mInit) ≤
      Ab * (S * ((q + S * Ab + S : ℕ) * ε)) + (Ab * q : ℝ≥0∞) * (S * (ε / p₀)) := by
  obtain k₁ := (inferInstance : Nonempty K).some
  obtain c₁ := (inferInstance : Nonempty C).some
  have hp1 : p₀ ≤ 1 := (hp₀ k₁ c₁).trans (prEvent_le_one _)
  have htop : p₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hεδ : ε ≤ ε / p₀ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp0) (Or.inl htop)]
    exact mul_le_of_le_one_right' hp1
  have e0 : mproj0 (muInit (K := K) (M := M) (W := W) (C := C) (Z := Z)) = mInit := rfl
  have e2 : mproj2 (muInit (K := K) (M := M) (W := W) (C := C) (Z := Z)) = mInit := rfl
  have hreal : (simulateQ (mrealImpl S κ commit wOf respond) oa).run' mInit =
      (simulateQ (muImpl S κ commit wOf respond true false) oa).run' muInit := by
    rw [run'_mG0_eq_real, e0]
  rw [hreal]
  have hsim := run'_mG2_evalDistEq_sim S κ commit wOf respond simAtt simPoint hshift oa muInit
  rw [e2] at hsim
  rw [← tv_congr_right _ _ _ hsim]
  have hA' := tv_mG0_mG1_le S κ commit wOf respond hent oa hq hA muInit rfl
  have hB := tv_mG2_mG1_le_flag S κ commit wOf respond oa muInit
  rw [measureETVDist_comm] at hB
  have hflag : Pr{let z ← ((simulateQ (muImpl S κ commit wOf respond false true) oa).run muInit)}[
      z.2.2.2 = true] ≤ (Ab * q : ℝ≥0∞) * (S * (ε / p₀)) := by
    rw [muImpl_G2_eq_ghost]
    exact prEvent_ghost_flag_le (mstep2 S κ commit wOf respond) probeM MIdx.isHash MIdx.isLaunch
      (fun t ht g => probeM_eq_false t ht g)
      (fun t ht v z hz => mstep2_ghost_none S κ commit wOf respond t ht v z hz)
      (mstep2_spread S κ commit wOf respond hent hεδ
        (fun k => delta_of_entropy (commit k) (wOf k) (respond k) (hent k) (hp₀ k) hp0))
      oa hq hA _
  calc _ ≤ _ := measureETVDist_triangle _
        ((simulateQ (muImpl S κ commit wOf respond true true) oa).run' muInit) _
    _ ≤ _ := add_le_add hA' (hB.trans hflag)

lemma nat_batch_multi (S Ab q : ℕ) :
    Ab * (S * (q + S * Ab + S)) + 3 * (Ab * q * S) ≤ (S * Ab) * (4 * q + 2 * (S * Ab)) := by
  rcases Nat.eq_zero_or_pos Ab with h | h
  · subst h; simp
  · have hS : S ≤ S * Ab := Nat.le_mul_of_pos_right S h
    have : Ab * (S * S) ≤ Ab * (S * (S * Ab)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS)
    nlinarith

/-- **`cor:batch` for many keys on one shared oracle**, under `p₀ > 1/3`: the views are within
`A (4 q + 2 A) ε`, `A = S · Ab` the total attempts launched over all keys, split adaptively.

Hypotheses and differences from the paper: as `cor_batch_multi_exact`. -/
theorem cor_batch_multi [Nonempty K] {α : Type} [MeasurableSpace α] {ε p₀ : ℝ≥0∞}
    (hent : ∀ k w, Pr{let y ← commit k}[wOf k y = w] ≤ ε)
    (hp₀ : ∀ k c, p₀ ≤ Pr{let y ← commit k}[(respond k y c).1 = false]) (hp3 : 1 / 3 < p₀)
    (hshift : ∀ k c, ((fun y => realOut (wOf k) (respond k) y c) <$> commit k) =ᵈ
      ((fun o => o.map fun z => (z, simPoint k z c)) <$> simAtt k c))
    (oa : OracleComp (mspec K M W C Z) α) {q Ab : ℕ}
    (hq : oa.IsQueryBoundP MIdx.isHash q) (hA : oa.IsQueryBoundP MIdx.isLaunch Ab) :
    measureETVDist ((simulateQ (mrealImpl S κ commit wOf respond) oa).run' mInit)
      ((simulateQ (msimImpl S κ simAtt simPoint) oa).run' mInit) ≤
      ((S * Ab : ℕ) : ℝ≥0∞) * ((4 * q + 2 * (S * Ab) : ℕ) : ℝ≥0∞) * ε := by
  have hp0 : p₀ ≠ 0 := (lt_of_le_of_lt (zero_le) hp3).ne'
  refine (cor_batch_multi_exact S κ commit wOf respond simAtt simPoint hent hp₀ hp0 hshift oa hq
    hA).trans ?_
  have h3 : ε / p₀ ≤ 3 * ε := by
    calc ε / p₀ ≤ ε / (1 / 3) := ENNReal.div_le_div_left hp3.le ε
      _ = 3 * ε := by rw [one_div, ENNReal.div_eq_inv_mul, inv_inv]
  calc (Ab : ℝ≥0∞) * (S * ((q + S * Ab + S : ℕ) * ε)) + (Ab * q : ℝ≥0∞) * (S * (ε / p₀))
      ≤ (Ab : ℝ≥0∞) * (S * ((q + S * Ab + S : ℕ) * ε)) + (Ab * q : ℝ≥0∞) * (S * (3 * ε)) := by
        gcongr
    _ = ((Ab * (S * (q + S * Ab + S)) + 3 * (Ab * q * S) : ℕ) : ℝ≥0∞) * ε := by push_cast; ring
    _ ≤ (((S * Ab) * (4 * q + 2 * (S * Ab)) : ℕ) : ℝ≥0∞) * ε := by
        gcongr; exact nat_batch_multi S Ab q
    _ = _ := by push_cast; ring

/-- **`cor:batch` for many keys on one shared oracle**, with the paper's constant: within
`6 A (q + A) ε`, `A = S · Ab` the total attempts over all keys. This is `ε_sim` of `thm:comp`
for adaptive launch budgets. -/
theorem cor_batch_multi_six [Nonempty K] {α : Type} [MeasurableSpace α] {ε p₀ : ℝ≥0∞}
    (hent : ∀ k w, Pr{let y ← commit k}[wOf k y = w] ≤ ε)
    (hp₀ : ∀ k c, p₀ ≤ Pr{let y ← commit k}[(respond k y c).1 = false]) (hp3 : 1 / 3 < p₀)
    (hshift : ∀ k c, ((fun y => realOut (wOf k) (respond k) y c) <$> commit k) =ᵈ
      ((fun o => o.map fun z => (z, simPoint k z c)) <$> simAtt k c))
    (oa : OracleComp (mspec K M W C Z) α) {q Ab : ℕ}
    (hq : oa.IsQueryBoundP MIdx.isHash q) (hA : oa.IsQueryBoundP MIdx.isLaunch Ab) :
    measureETVDist ((simulateQ (mrealImpl S κ commit wOf respond) oa).run' mInit)
      ((simulateQ (msimImpl S κ simAtt simPoint) oa).run' mInit) ≤
      6 * ((S * Ab : ℕ) : ℝ≥0∞) * ((q + S * Ab : ℕ) : ℝ≥0∞) * ε := by
  refine (cor_batch_multi S κ commit wOf respond simAtt simPoint hent hp₀ hp3 hshift oa hq
    hA).trans ?_
  have h : ((4 * q + 2 * (S * Ab) : ℕ) : ℝ≥0∞) ≤ 6 * ((q + S * Ab : ℕ) : ℝ≥0∞) := by
    have : 4 * q + 2 * (S * Ab) ≤ 6 * (q + S * Ab) := by omega
    exact_mod_cast this
  calc ((S * Ab : ℕ) : ℝ≥0∞) * ((4 * q + 2 * (S * Ab) : ℕ) : ℝ≥0∞) * ε
      ≤ ((S * Ab : ℕ) : ℝ≥0∞) * (6 * ((q + S * Ab : ℕ) : ℝ≥0∞)) * ε := by gcongr
    _ = _ := by ring

end LeanGames.MultiBatch
