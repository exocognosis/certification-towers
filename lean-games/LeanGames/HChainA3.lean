import LeanGames.HChainA2

/-!
# `thm:hidden(b)`, hop `G₁ → G₂`: the guess event

`guess_le`: in the game with ghost certification and `idealF` after it, the flag (a hash query at
a ghost preimage, before or after the certificate) is raised with probability at most
`(q₁ + q₂) · H / |C|`. The ghost preimages are independent of the root `R` (the root's digest is
the last draw and is in no preimage) and of everything the adversary sees, and each fixed point
is one of them with probability at most `H / |C|` (`spread_TS`).
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

section Tools

variable {α β : Type}

lemma prEvent_bind_le_bind {γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (P : β → Prop) (Q : γ → Prop)
    (h : ∀ a ∈ support mx, Pr{let z ← f a}[P z] ≤ Pr{let z ← g a}[Q z]) :
    Pr{let z ← (mx >>= f)}[P z] ≤ Pr{let z ← (mx >>= g)}[Q z] := by
  rw [prEvent_bind_eq_tsum mx g]
  exact prEvent_bind_le_tsum mx f P _ h

/-- An event of two independent draws, bounded for every outcome of the second. -/
lemma tsum_prEvent_indep_le (mx : ProbComp α) (my : ProbComp β) (E : α → β → Prop) (B : ℝ≥0∞)
    (h : ∀ b ∈ support my, Pr{let a ← mx}[E a b] ≤ B) :
    ∑' a, Pr{let z ← mx}[z = a] * Pr{let b ← my}[E a b] ≤ B := by
  classical
  calc ∑' a, Pr{let z ← mx}[z = a] * Pr{let b ← my}[E a b]
      = ∑' a, ∑' b, Pr{let z ← mx}[z = a] * (if E a b then Pr{let z ← my}[z = b] else 0) :=
        tsum_congr fun a => by rw [prEvent_eq_tsum_ite my (E a), ENNReal.tsum_mul_left]
    _ = ∑' b, ∑' a, Pr{let z ← mx}[z = a] * (if E a b then Pr{let z ← my}[z = b] else 0) :=
        tsum_comm
    _ = ∑' b, Pr{let z ← my}[z = b] * Pr{let a ← mx}[E a b] := by
        refine tsum_congr fun b => ?_
        rw [prEvent_eq_tsum_ite mx (fun a => E a b), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun a => ?_
        split_ifs <;> simp [mul_comm]
    _ ≤ ∑' b, Pr{let z ← my}[z = b] * B := by
        refine tsum_le_tsum fun b => ?_
        by_cases hb : b ∈ support my
        · exact mul_le_mul' le_rfl (h b hb)
        · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz (e : z = b) => hb (e ▸ hz),
            zero_mul, zero_mul]
    _ = B := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

end Tools

variable {U S C M X : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C] [Inhabited C]

variable (l : ℕ → Option U) (pt : ℕ → ℕ → C)

/-- The ghost phase of a hidden node before the node's own draw. -/
def preG (k i : ℕ) (p : St U S C × Bool) : ProbComp (TP U S C × (St U S C × Bool)) := do
  let z₁ ← ghostP l pt k (2 * i) p
  let z₂ ← ghostP l pt k (2 * i + 1) z₁.2
  pure (TP.node z₁.1 z₂.1, z₂.2)

omit [DecidableEq M] [Inhabited C] in
lemma ghostP_succ (k i : ℕ) (p : St U S C × Bool) (hh : hidden l (k + 1) i = true) :
    ghostP l pt (k + 1) i p = preG l pt k i p >>= fun w => ghostNodeF w.1 w.2 := by
  simp [ghostP, hidP, hh, preG]

omit [DecidableEq M] [Inhabited C] in
/-- The spread before the node's own draw. -/
lemma preG_spread [Fintype C] (k i : ℕ) (p : St U S C × Bool) (y : TP U S C)
    (hh : hidden l (k + 1) i = true) (hy : lk p.1.hid y = none) :
    Pr{let w ← preG l pt k i p}[w.1 = y ∨ lk w.2.1.hid y ≠ none] ≤
      (nh l (k + 1) i : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  classical
  refine le_trans ?_ ((spread_TS l pt (k + 1) i p y hh hy).1)
  rw [prEvent_eq_tsum_ite (preG l pt k i p) (fun w => w.1 = y ∨ lk w.2.1.hid y ≠ none),
    ghostP_succ l pt k i p hh, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun w => ?_
  split_ifs with hw
  · rw [prEvent_eq_one_of_forall_mem_support (ghostNodeF w.1 w.2)
      (fun z => lk z.2.1.hid y ≠ none) fun z hz => ?_, mul_one]
    simp only [ghostNodeF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨d, _, rfl⟩ := hz
    exact (lk_cons_ne_none_iff _ _ _ _).2 hw
  · exact zero_le

variable (sg : U → M → ProbComp S) (mstar : M) (k₀ : ℕ) (certX : C → ProbComp X)

/-- **The guess event.** With at most `q₁` hash queries before the certificate and `q₂` after it,
the adversary queries a ghost preimage with probability at most `(q₁ + q₂) · H / |C|`. -/
theorem guess_le [Fintype C] {Ta : Type} (A₁ : OracleComp (aspec U S C M) Ta)
    (A₂ : Ta → X → OracleComp (aspec U S C M) Bool) {q₁ q₂ : ℕ}
    (hq₁ : A₁.IsQueryBoundP AIdx.isHash q₁) (hq₂ : ∀ a x, (A₂ a x).IsQueryBoundP AIdx.isHash q₂)
    (hroot : hidden l k₀ 0 = true) :
    Pr{let r ← (do
        let z ← (simulateQ (cImpl sg mstar) A₁).run St.init
        let w ← certF l k₀ certX ghostNodeF z.2
        (simulateQ (idealF sg mstar) (A₂ z.1 w.1)).run w.2.1)}[r.2.flag = true] ≤
      (((q₁ + q₂) * nh l k₀ 0 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  classical
  refine prEvent_bind_le_const _ _ _ _ fun z hz => ?_
  obtain ⟨hlv, hhid, hfl⟩ := cImpl_fixed sg mstar A₁ St.init z hz
  have hlog₁ : z.2.log.length ≤ q₁ := by
    simpa [St.init] using log_length_le sg mstar vAll (fun _ _ => false) A₁ hq₁ St.init z hz
  simp only [certF, bind_assoc, pure_bind]
  refine prEvent_bind_le_const _ _ _ _ fun zp hzp => ?_
  obtain ⟨ezp, _⟩ := pubPhase_state l k₀ 0 z.2 zp hzp
  have zhid : zp.2.hid = [] := by rw [ezp]; exact hhid
  have zfl : zp.2.flag = false := by rw [ezp]; exact hfl
  have zlog : zp.2.log = z.2.log := by rw [ezp]
  set p : St U S C × Bool := (zp.2, false)
  set gp := ghostP l (ptOf zp.1) k₀ 0 p
  -- the log generator after the certificate, from the visible state
  set G : C → ProbComp (List (TP U S C)) := fun R => do
    let x ← certX R
    let r ← (simulateQ (cImpl sg mstar) (A₂ z.1 x)).run zp.2
    pure r.2.log
  have hG : ∀ R, ∀ L ∈ support (G R), L.length ≤ q₁ + q₂ := by
    intro R L hL
    simp only [G, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hL
    obtain ⟨x, _, r, hr, rfl⟩ := hL
    have := log_length_le sg mstar vAll (fun _ _ => false) (A₂ z.1 x) (hq₂ z.1 x) zp.2 r hr
    have e := congrArg List.length zlog
    omega
  -- a guess is a hit of the log on the ghost preimages, and the log does not see them
  have step : ∀ w ∈ support gp,
      Pr{let r ← (do
          let x ← certX w.1
          (simulateQ (idealF sg mstar) (A₂ z.1 x)).run w.2.1)}[r.2.flag = true] ≤
        Pr{let L ← G w.1}[∃ y ∈ L, lk w.2.1.hid y ≠ none] := by
    intro w hw
    obtain ⟨ew, _⟩ := ghostP_state l (ptOf zp.1) k₀ 0 p w hw
    have hreset : ∀ s : St U S C, s.hid = [] → s.flag = false →
        ({ s with hid := [], flag := false } : St U S C) = s := by
      rintro ⟨m, a, b, c, d⟩ h1 h2
      simp only at h1 h2
      subst h1 h2
      rfl
    have hproj : ({ w.2.1 with hid := [], flag := false } : St U S C) = zp.2 := by
      rw [ew]; exact hreset zp.2 zhid zfl
    simp only [G]
    refine prEvent_bind_le_bind _ _ _ _ _ fun x _ => ?_
    have hwfl : w.2.1.flag = false := by rw [ew]; exact zfl
    refine (prEvent_mono_of_support _ _ (fun r => ∃ y ∈ r.2.log, lk w.2.1.hid y ≠ none)
      fun r hr hf => ?_).trans (le_of_eq ?_)
    · rcases idealF_flag sg mstar (A₂ z.1 x) w.2.1 r hr hf with h | h
      · simp [hwfl] at h
      · exact h
    · have hm := map_run_simulateQ_eq_of_query_map_eq (idealF sg mstar) (cImpl sg mstar)
        (fun s : St U S C => { s with hid := [], flag := false }) (idealF_proj sg mstar)
        (A₂ z.1 x) w.2.1
      rw [hproj] at hm
      rw [← hm, LeanGames.Rej.prEvent_bind_pure', prEvent_map]
      rfl
  refine (prEvent_bind_le_tsum gp _ _ _ step).trans ?_
  -- the root
  cases k₀ with
  | zero =>
    have : ∀ w ∈ support gp, w.2.1.hid = [] := by
      intro w hw
      obtain ⟨ew, lw⟩ := ghostP_state l (ptOf zp.1) 0 0 p w hw
      simpa [nh, p, zhid] using lw
    calc _ ≤ ∑' w, Pr{let z ← gp}[z = w] * 0 := by
          refine tsum_le_tsum fun w => ?_
          by_cases hw : w ∈ support gp
          · rw [prEvent_eq_zero_of_forall_not (G w.1) (fun L => ∃ y ∈ L, lk w.2.1.hid y ≠ none)
              fun L ⟨y, _, hy⟩ => hy (by simp [this w hw, lk])]
          · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz (e : z = w) => hw (e ▸ hz),
              zero_mul, zero_mul]
      _ ≤ _ := by simp
  | succ k =>
    rw [show gp = preG l (ptOf zp.1) k 0 p >>= fun w => ghostNodeF w.1 w.2 from
      ghostP_succ l _ k 0 p hroot]
    -- the ghost keys after the root's draw are those before it, plus the root's preimage
    have hsum : ∑' w, Pr{let z ← (preG l (ptOf zp.1) k 0 p >>= fun w => ghostNodeF w.1 w.2)}[
        z = w] * Pr{let L ← G w.1}[∃ y ∈ L, lk w.2.1.hid y ≠ none] =
        ∑' w', Pr{let z ← preG l (ptOf zp.1) k 0 p}[z = w'] *
          Pr{let L ← (($ᵗ C) >>= G)}[∃ y ∈ L, w'.1 = y ∨ lk w'.2.1.hid y ≠ none] := by
      set pre := preG l (ptOf zp.1) k 0 p
      set K : C × (St U S C × Bool) → ProbComp ((C × (St U S C × Bool)) × List (TP U S C)) :=
        fun w => G w.1 >>= fun L => pure (w, L)
      have h1 : ∀ w : C × (St U S C × Bool),
          Pr{let L ← G w.1}[∃ y ∈ L, lk w.2.1.hid y ≠ none] =
            Pr{let u ← K w}[∃ y ∈ u.2, lk u.1.2.1.hid y ≠ none] := by
        intro w; simp only [K]; rw [LeanGames.Rej.prEvent_bind_pure']
      simp only [h1]
      rw [← prEvent_bind_eq_tsum (pre >>= fun w => ghostNodeF w.1 w.2) K
        (fun u => ∃ y ∈ u.2, lk u.1.2.1.hid y ≠ none), bind_assoc, prEvent_bind_eq_tsum]
      refine tsum_congr fun w' => ?_
      congr 1
      simp only [K, ghostNodeF, bind_assoc, pure_bind]
      rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
      refine tsum_congr fun d => ?_
      congr 1
      rw [LeanGames.Rej.prEvent_bind_pure']
      simp only [lk_cons_ne_none_iff]
    rw [hsum]
    refine tsum_prEvent_indep_le _ _ _ _ fun L hL => ?_
    obtain ⟨R, _, hRL⟩ := (mem_support_bind_iff _ _ _).1 hL
    refine (prEvent_exists_list_le (preG l (ptOf zp.1) k 0 p) L
      (fun y (w' : TP U S C × (St U S C × Bool)) => w'.1 = y ∨ lk w'.2.1.hid y ≠ none)).trans ?_
    refine (list_sum_map_le L _ fun y _ =>
      preG_spread l (ptOf zp.1) k 0 p y hroot (by simp [p, zhid, lk])).trans ?_
    calc (L.length : ℝ≥0∞) * ((nh l (k + 1) 0 : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹)
        ≤ ((q₁ + q₂ : ℕ) : ℝ≥0∞) * ((nh l (k + 1) 0 : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) := by
          gcongr; exact_mod_cast hG R L hRL
      _ = _ := by push_cast; ring

end LeanGames.HChain
