import LeanGames.CompChain

/-!
# `thm:comp`, hops `H₁` (custody) and `H₂` (committees)

* `impl_step`: every step keeps the bad sets (`b1`, `b2`, the recorded `b4` entries), and adds to
  `b1`/`b2` only indices below the caps `L_T`/`L_C`.
* `hop_H1`: `TV(H₀, H₁) ≤ L_T · P_leak` from the per-lifetime hypothesis `hleak` (`prop:leak`).
* `hop_H2`: `TV(H₁, H₂) ≤ L_C · p_comm` from the per-committee hypothesis `hcomm` (`def:corr`).
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-- The step invariant of the bad sets. -/
def StepOK (s s' : CSt Q Msg W C Z Sec Vld) : Prop :=
  s.b1 ⊆ s'.b1 ∧ (∀ ℓ ∈ s'.b1, ℓ ∈ s.b1 ∨ ℓ < P.LT) ∧
  s.b2 ⊆ s'.b2 ∧ (∀ c ∈ s'.b2, c ∈ s.b2 ∨ c < P.LC) ∧
  (∀ k, s.b4 k ≠ none → s'.b4 k = s.b4 k)

lemma stepOK_refl (s : CSt Q Msg W C Z Sec Vld) : StepOK P s s :=
  ⟨subset_rfl, fun _ h => Or.inl h, subset_rfl, fun _ h => Or.inl h, fun _ _ => rfl⟩

/-- Every step of the game keeps the bad sets and stays below the caps. -/
lemma impl_step (md : Mode) (keys : Fin Q → Key AM Tv Sec) (t) (s : CSt Q Msg W C Z Sec Vld)
    (z) (hz : z ∈ support ((impl P md keys t).run s)) : StepOK P s z.2 := by
  cases t with
  | coin n =>
    rw [impl_coin] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact stepOK_refl P s
  | sig k u =>
    rw [impl_sig] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact stepOK_refl P s
  | corrupt v =>
    rw [impl_corrupt] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact stepOK_refl P s
  | pub k =>
    rw [impl_pub] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact stepOK_refl P s
  | fresh k m =>
    rw [impl_fresh] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact stepOK_refl P s
  | custody k =>
    rw [impl_custody] at hz
    unfold custRun at hz
    by_cases hT : s.nT < P.LT
    · simp only [hT, ↓reduceIte] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨d, _, rfl⟩ := hz
      by_cases ha : P.auth₁ s.cor d = true
      · refine ⟨by simp [ha, Finset.subset_insert], fun ℓ hℓ => ?_, subset_rfl,
          fun _ h => Or.inl h, fun _ _ => rfl⟩
        simp only [ha, ↓reduceIte, Finset.mem_insert] at hℓ
        rcases hℓ with h | h
        exacts [Or.inr (h ▸ hT), Or.inl h]
      · refine ⟨by simp [ha], fun ℓ hℓ => ?_, subset_rfl, fun _ h => Or.inl h, fun _ _ => rfl⟩
        simp only [ha, Bool.false_eq_true, ↓reduceIte] at hℓ; exact Or.inl hℓ
    · simp only [hT, ↓reduceIte] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact stepOK_refl P s
  | reshare k Δ =>
    rw [impl_reshare] at hz
    unfold reshRun at hz
    by_cases hC : s.nC < P.LC
    · simp only [hC, ↓reduceIte] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨d, _, rfl⟩ := hz
      have h4 : ∀ k', s.b4 k' ≠ none →
          (if (md.ghost && P.kcheck (keys k).1.1 (keys k).2 Δ && decide (Δ ≠ 0) &&
            (s.b4 k).isNone) = true then Function.update s.b4 k (some Δ) else s.b4) k' = s.b4 k' := by
        intro k' hk'
        split_ifs with hb
        · have hn : (s.b4 k).isNone = true := by
            simp only [Bool.and_eq_true] at hb; exact hb.2
          by_cases hkk : k' = k
          · subst hkk; exact absurd (Option.isNone_iff_eq_none.1 hn) hk'
          · exact Function.update_of_ne hkk _ _
        · rfl
      by_cases ha : P.auth₂ s.cor d = true
      · refine ⟨subset_rfl, fun _ h => Or.inl h, by simp [ha, Finset.subset_insert],
          fun c hc => ?_, h4⟩
        simp only [ha, ↓reduceIte, Finset.mem_insert] at hc
        rcases hc with h | h
        exacts [Or.inr (h ▸ hC), Or.inl h]
      · refine ⟨subset_rfl, fun _ h => Or.inl h, ?_, fun c hc => ?_, h4⟩
        · simp [ha]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hc; exact Or.inl hc
    · simp only [hC, ↓reduceIte] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact stepOK_refl P s

/-- On every run, the bad sets stay below the caps. -/
lemma run_caps (md : Mode) (keys : Fin Q → Key AM Tv Sec) {α : Type}
    (oa : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) α) :
    ∀ z ∈ support ((simulateQ (impl P md keys) oa).run CSt.init),
      (∀ ℓ ∈ z.2.b1, ℓ < P.LT) ∧ (∀ c ∈ z.2.b2, c < P.LC) := by
  refine simulateQ_run_preserves_inv_of_query (impl P md keys)
    (fun s => (∀ ℓ ∈ s.b1, ℓ < P.LT) ∧ (∀ c ∈ s.b2, c < P.LC)) ?_ oa _ ⟨by simp [CSt.init],
      by simp [CSt.init]⟩
  intro t s hs y hy
  obtain ⟨-, h1, -, h2, -⟩ := impl_step P md keys t s y hy
  exact ⟨fun ℓ hℓ => (h1 ℓ hℓ).elim (hs.1 ℓ) id, fun c hc => (h2 c hc).elim (hs.2 c) id⟩

lemma prEvent_bind_congr {β γ : Type} (mx : ProbComp β) (f g : β → ProbComp γ) (p : γ → Prop)
    (h : ∀ x, Pr{let z ← f x}[p z] = Pr{let z ← g x}[p z]) :
    Pr{let z ← mx >>= f}[p z] = Pr{let z ← mx >>= g}[p z] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  simp only [h]

/-- The game as one run after the key draw. -/
lemma game_eq (md : Mode)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    game P md adv = sampleFun (kgen P) Q >>= fun keys =>
      (simulateQ (impl P md keys) (advF P adv)).run' CSt.init := by
  simp only [game, gameRun, runK, map_bind, StateT.run'_eq]

/-- Identical until a flag: two modes whose handlers agree away from the flag. -/
lemma tv_game_le (md md' : Mode) (bad : CSt Q Msg W C Z Sec Vld → Prop)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (h_agree : ∀ keys ∈ support (sampleFun (kgen P) Q), ∀ t s, ¬bad s → ∀ q : _ → Prop,
      Pr{let z ← (impl P md keys t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl P md' keys t).run s}[q z ∧ ¬bad z.2])
    (h_mono : ∀ s s', StepOK P s s' → bad s → bad s') :
    tv (game P md adv) (game P md' adv) ≤ Pr{let z ← gameRun P md adv}[bad z.2] := by
  let _ : MeasurableSpace (Fin Q × Msg × Sig × Bool) := ⊤
  show measureETVDist _ _ ≤ _
  rw [game_eq, game_eq]
  refine tv_bind_le_prEvent _ _ _ (runK P md adv) (fun z => bad z.2) fun keys hk => ?_
  exact measureETVDist_simulateQ_run'_le_prEvent_bad _ _ bad (h_agree keys hk)
    (fun t s hs z hz => h_mono _ _ (impl_step P md keys t s z hz) hs)
    (fun t s hs z hz => h_mono _ _ (impl_step P md' keys t s z hz) hs) _ _

/-- Union bound over the indices below a cap. -/
lemma prEvent_nonempty_le (md : Mode)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (sel : CSt Q Msg W C Z Sec Vld → Finset ℕ) (L : ℕ) (p : ℝ≥0∞)
    (hcap : ∀ keys, ∀ z ∈ support (runK P md adv keys), ∀ i ∈ sel z.2, i < L)
    (hp : ∀ i < L, Pr{let z ← gameRun P md adv}[i ∈ sel z.2] ≤ p) :
    Pr{let z ← gameRun P md adv}[(sel z.2).Nonempty] ≤ L * p := by
  calc Pr{let z ← gameRun P md adv}[(sel z.2).Nonempty]
      ≤ Pr{let z ← gameRun P md adv}[∃ i ∈ List.range L, i ∈ sel z.2] := by
        refine prEvent_mono_of_support _ _ _ fun z hz ⟨i, hi⟩ => ⟨i, ?_, hi⟩
        simp only [gameRun, mem_support_bind_iff] at hz
        obtain ⟨keys, _, hz⟩ := hz
        exact List.mem_range.2 (hcap keys z hz i hi)
    _ ≤ ((List.range L).map fun i => Pr{let z ← gameRun P md adv}[i ∈ sel z.2]).sum :=
        LeanGames.prEvent_exists_list_le _ _ _
    _ ≤ (List.range L).length * p :=
        LeanGames.list_sum_map_le _ _ fun i hi => hp i (List.mem_range.1 hi)
    _ = L * p := by rw [List.length_range]

/-- **`H₁` (custody), `thm:comp`.** Withholding every tree dealing that the corrupt validators see
as an authorized set changes the game by at most `L_T · P_leak` in total variation.

Hypothesis `hleak` (stands for `prop:leak` applied to one lifetime, `def:leak`): in the real game,
the corrupt validators hold an authorized set at lifetime `ℓ`'s dealing with probability at most
`P_leak(F, m)`, for each `ℓ < L_T`.

Differences from the paper:
* abstract custody: a lifetime is one dealing `deal₁` of the key, with authorized-set predicate
  `auth₁` and view `see₁` of the validators corrupt at the dealing; the tree, the placement, the
  stages and churn of `prop:churn` and the adaptive `m` later corruptions are inside `deal₁`,
  `auth₁` and `hleak`, not modelled;
* the abort is a withheld view (the game continues), which is identical until bad to aborting;
* at most `L_T` lifetimes by construction (the cap). -/
theorem hop_H1 (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (Pleak : ℝ≥0∞)
    (hleak : ∀ ℓ < P.LT, Pr{let z ← gameRun P (mH 0) adv}[ℓ ∈ z.2.b1] ≤ Pleak) :
    tv (game P (mH 0) adv) (game P (mH 1) adv) ≤ P.LT * Pleak := by
  refine (tv_game_le P (mH 0) (mH 1) (fun s => s.b1.Nonempty) adv ?_ ?_).trans ?_
  · intro keys _ t s hs q
    cases t with
    | custody k =>
      rw [impl_custody, impl_custody]
      unfold custRun
      by_cases hT : s.nT < P.LT
      · simp only [hT, ↓reduceIte, mH, Bool.false_eq_true, Bool.true_and, Bool.false_and]
        refine prEvent_bind_congr _ _ _ _ fun d => ?_
        have hs' : s.b1 = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
        by_cases ha : P.auth₁ s.cor d = true
        · simp [ha]
        · simp [ha]
      · simp only [hT, ↓reduceIte]
    | _ => rfl
  · exact fun s s' h hs => hs.mono h.1
  · exact prEvent_nonempty_le P (mH 0) adv (fun s => s.b1) P.LT Pleak
      (fun keys z hz => (run_caps P (mH 0) keys _ z hz).1) hleak

/-- **`H₂` (committees), `thm:comp`.** Withholding every committee dealing whose corrupt members
take the committee out of its trust model changes the game by at most `L_C · p_comm`.

Hypothesis `hcomm` (stands for `p_comm((F+m)/N)` of `thm:comp` under `def:corr`: the committee is
sampled by `F_Beacon` after every corruption that takes effect during its service was ordered):
in `H₁`, committee `c` leaves its trust model with probability at most `p_comm`, for each
`c < L_C`.

Differences from the paper:
* abstract committees: a committee is one dealing `deal₂` of the dealt key (its sampling is part
  of the dealing), with `auth₂` = "out of the trust model" and the corrupt members' view `see₂`;
  recovery committees are committees like any other (`L_C` counts all);
* the abort is a withheld view; at most `L_C` committees by construction. -/
theorem hop_H2 (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (pcomm : ℝ≥0∞)
    (hcomm : ∀ c < P.LC, Pr{let z ← gameRun P (mH 1) adv}[c ∈ z.2.b2] ≤ pcomm) :
    tv (game P (mH 1) adv) (game P (mH 2) adv) ≤ P.LC * pcomm := by
  refine (tv_game_le P (mH 1) (mH 2) (fun s => s.b2.Nonempty) adv ?_ ?_).trans ?_
  · intro keys _ t s hs q
    cases t with
    | reshare k Δ =>
      rw [impl_reshare, impl_reshare]
      unfold reshRun
      by_cases hT : s.nC < P.LC
      · simp only [hT, ↓reduceIte, mH, Bool.false_eq_true, Bool.true_and, Bool.false_and]
        refine prEvent_bind_congr _ _ _ _ fun d => ?_
        have hs' : s.b2 = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
        by_cases ha : P.auth₂ s.cor d = true
        · simp [ha]
        · simp [ha]
      · simp only [hT, ↓reduceIte]
    | _ => rfl
  · exact fun s s' h hs => hs.mono h.2.2.1
  · exact prEvent_nonempty_le P (mH 1) adv (fun s => s.b2) P.LC pcomm
      (fun keys z hz => (run_caps P (mH 1) keys _ z hz).2) hcomm

end LeanGames.Comp
