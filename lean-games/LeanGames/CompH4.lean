import LeanGames.CompH3

/-!
# `thm:comp`, hop `H₄` (handover)

* `tv_H3_H4`: replacing the check bit by `1[Δ = 0]` is identical until the `H₄` event (a check
  passing with `Δ ≠ 0`, recorded in `b4`).
* `msisExp`, `msisBg`: the MSIS experiment on `[I | A]` and the reduction: it guesses a key `j`
  uniformly, plants the challenge `A` in key `j`, samples every other key and the secret of key `j`
  itself, plays `H₃`, and outputs the solution `(Δ₂, Δ₁)` built from the deviation that passed key
  `j`'s check.
* `bad4_le_msis`: `Pr_{H₃}[H₄ event] ≤ Q_K · Adv_MSIS(msisBg)`, through `KeyBias.guess_adv`, with its
  `hemb` discharged: on the planted game the guessed key's matrix is the challenge, so the
  challenger's own check `isSol A y` holds.
* `hop_H4`: `TV(H₃, H₄) ≤ Q_K · Adv_MSIS(msisBg)`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

lemma mem_support_sampleFun {α : Type} (g : ProbComp α) :
    ∀ (n : ℕ) (f : Fin n → α), f ∈ support (sampleFun g n) → ∀ k, f k ∈ support g
  | 0, _, _, k => k.elim0
  | n + 1, f, hf, k => by
    simp only [sampleFun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    obtain ⟨x, hx, f', hf', rfl⟩ := hf
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa using hx
    · simpa using mem_support_sampleFun g n f' hf' i

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

lemma mem_support_kgen {key : Key AM Tv Sec} (h : key ∈ support (kgen P)) :
    key.2 ∈ support P.SD ∧ key.1.2 = P.tOf key.1.1 key.2 := by
  simp only [kgen, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨A, _, s, hs, rfl⟩ := h
  exact ⟨hs, rfl⟩

/-- The `H₄` event: some key's check passed with a nonzero deviation. -/
def Bad4 (s : CSt Q Msg W C Z Sec Vld) : Prop := ∃ k, s.b4 k ≠ none

/-- **`H₃ → H₄`, identical until the `H₄` event (`thm:comp`).** Replacing the check bit by
`1[Δ = 0]` changes the game by at most the probability, in `H₃`, that a check passes with
`Δ ≠ 0`.

Hypothesis `hhon` (`prop:keycheck`, first claim, `keycheck_honest`): the check passes with `Δ = 0`
for every secret in the support of `SD` (a short key).

Differences from the paper: none beyond the model's (`CompModel`) and `hop_H4`'s; this is the
identical-until-bad half of `H₄`. -/
theorem tv_H3_H4 (hhon : ∀ A s, s ∈ support P.SD → P.kcheck A s 0 = true)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    tv (game P (mH 3) adv) (game P (mH 4) adv) ≤
      Pr{let z ← gameRun P (mH 3) adv}[Bad4 z.2] := by
  refine tv_game_le P (mH 3) (mH 4) Bad4 adv ?_ ?_
  · intro keys hk t s hs q
    cases t with
    | reshare k Δ =>
      rw [impl_reshare, impl_reshare]
      unfold reshRun
      by_cases hT : s.nC < P.LC
      · simp only [hT, ↓reduceIte, mH, Bool.true_and, Bool.false_eq_true]
        refine prEvent_bind_congr _ _ _ _ fun d => ?_
        have hs' : ∀ k', s.b4 k' = none := fun k' => by
          by_contra h; exact hs ⟨k', h⟩
        have hsec := (mem_support_kgen P (mem_support_sampleFun _ Q keys hk k)).1
        by_cases hb : P.kcheck (keys k).1.1 (keys k).2 Δ = true ∧ Δ ≠ 0
        · have hbad : ∀ x : Option (Opn × Bool × Option V₂),
              Pr{let z ← (pure (x, { s with
                nC := s.nC + 1
                b2 := if P.auth₂ s.cor d = true then insert s.nC s.b2 else s.b2
                b4 := if (P.kcheck (keys k).1.1 (keys k).2 Δ && decide (Δ ≠ 0) &&
                  (s.b4 k).isNone) = true then Function.update s.b4 k (some Δ) else s.b4 }) :
                  ProbComp (Option (Opn × Bool × Option V₂) × CSt Q Msg W C Z Sec Vld))}[
                q z ∧ ¬Bad4 z.2] = 0 := by
            intro x
            have hset : (P.kcheck (keys k).1.1 (keys k).2 Δ && decide (Δ ≠ 0) &&
                (s.b4 k).isNone) = true := by simp [hb.1, hb.2, hs' k]
            simp only [hset, ↓reduceIte]
            refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 ⟨k, ?_⟩
            simp only [support_pure, Set.mem_singleton_iff] at hz
            subst hz; simp
          rw [hbad, hbad]
        · have hc : P.kcheck (keys k).1.1 (keys k).2 Δ = decide (Δ = 0) := by
            by_cases hΔ : Δ = 0
            · subst hΔ; simp [hhon _ _ hsec]
            · have : P.kcheck (keys k).1.1 (keys k).2 Δ ≠ true := fun h => hb ⟨h, hΔ⟩
              simpa [hΔ] using this
          rw [hc]
      · simp only [hT, ↓reduceIte]
    | _ => rfl
  · exact fun s s' h ⟨k, hk⟩ => ⟨k, by rw [h.2.2.2.2 k hk]; exact hk⟩

/-- The `H₄` event with its witness: key `k`'s check passed with `Δ ≠ 0`, its secret is in the
support of `SD`. -/
def BadW (w : (Fin Q → Key AM Tv Sec) × ((Fin Q × Msg × Sig × Bool) × CSt Q Msg W C Z Sec Vld))
    (k : Fin Q) : Prop :=
  ∃ Δ, w.2.2.b4 k = some Δ ∧ (w.1 k).2 ∈ support P.SD ∧
    P.kcheck (w.1 k).1.1 (w.1 k).2 Δ = true ∧ Δ ≠ 0

/-- Every recorded deviation passed the check with `Δ ≠ 0`. -/
lemma run_b4 (md : Mode) (keys : Fin Q → Key AM Tv Sec) {α : Type}
    (oa : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) α) :
    ∀ z ∈ support ((simulateQ (impl P md keys) oa).run CSt.init), ∀ k Δ, z.2.b4 k = some Δ →
      P.kcheck (keys k).1.1 (keys k).2 Δ = true ∧ Δ ≠ 0 := by
  refine simulateQ_run_preserves_inv_of_query (impl P md keys)
    (fun s => ∀ k Δ, s.b4 k = some Δ → P.kcheck (keys k).1.1 (keys k).2 Δ = true ∧ Δ ≠ 0) ?_ oa _
    (by simp [CSt.init])
  intro t s hs y hy
  cases t with
  | reshare k Δ =>
    rw [impl_reshare] at hy
    unfold reshRun at hy
    by_cases hT : s.nC < P.LC
    · simp only [hT, ↓reduceIte, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hy
      obtain ⟨d, _, rfl⟩ := hy
      intro k' Δ' h
      dsimp only at h
      split_ifs at h with hb
      · by_cases hkk : k' = k
        · subst hkk
          rw [Function.update_self, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          exact ⟨hb.1.1.2, hb.1.2⟩
        · rw [Function.update_of_ne hkk] at h; exact hs k' Δ' h
      · exact hs k' Δ' h
    · simp only [hT, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact hs
  | coin n =>
    rw [impl_coin] at hy
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy; exact hs
  | sig k u =>
    rw [impl_sig] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨_, _, rfl⟩ := hy; exact hs
  | corrupt v =>
    rw [impl_corrupt] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact hs
  | pub k =>
    rw [impl_pub] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact hs
  | fresh k m =>
    rw [impl_fresh] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact hs
  | custody k =>
    rw [impl_custody] at hy
    unfold custRun at hy
    by_cases hT : s.nT < P.LT
    · simp only [hT, ↓reduceIte, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hy
      obtain ⟨d, _, rfl⟩ := hy; exact hs
    · simp only [hT, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact hs

section MSIS

variable {Sol : Type} (isSol : AM → Sol → Bool) (sol : Sec → Sol)

/-- **The MSIS experiment** on `[I | A]` at the bound of `isSol`: `A ← AD`, the adversary outputs
`y`, it wins if `isSol A y`. -/
def msisExp (B : AM → ProbComp Sol) : ProbComp Bool := do
  let A ← P.AD
  let y ← B A
  pure (isSol A y)

variable (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))

/-- The keys and the run. -/
def keysRun (md : Mode) :
    ProbComp ((Fin Q → Key AM Tv Sec) × ((Fin Q × Msg × Sig × Bool) × CSt Q Msg W C Z Sec Vld)) := do
  let keys ← sampleFun (kgen P) Q
  let z ← runK P md adv keys
  pure (keys, z)

/-- The game with `A` planted in key `j`: the reduction samples key `j`'s secret and every other
key itself. -/
def plantRun (md : Mode) (j : Fin Q) (A : AM) :
    ProbComp ((Fin Q → Key AM Tv Sec) × ((Fin Q × Msg × Sig × Bool) × CSt Q Msg W C Z Sec Vld)) := do
  let s ← P.SD
  let f ← sampleFun (kgen P) Q
  let keys := Function.update f j ((A, P.tOf A s), s)
  let z ← runK P md adv keys
  pure (keys, z)

/-- The MSIS reduction with guess `j`: it plays `H₃` with `A` planted in key `j` and outputs the
solution built from the deviation that passed key `j`'s check (any value if none did). -/
def msisB (j : Fin Q) (A : AM) : ProbComp Sol := do
  let w ← plantRun P adv (mH 3) j A
  pure (sol ((w.2.2.b4 j).getD 0))

/-- **The MSIS reduction** (`H₄` of `thm:comp`): guess `j` uniformly, then `msisB j`. -/
def msisBg [NeZero Q] (A : AM) : ProbComp Sol := do
  let j ← $ᵗ Fin Q
  msisB P sol adv j A

/-- Planting `A ← AD` in key `j` leaves the keys-and-run distribution unchanged. -/
lemma plant_eq (md : Mode) (j : Fin Q) :
    (do let A ← P.AD; plantRun P adv md j A) =ᵈ keysRun P adv md := by
  have h := EvalDistEq.bind_left (sampleFun_plant (kgen P) Q j) fun keys => do
    let z ← runK P md adv keys
    pure (keys, z)
  simp only [bind_assoc, pure_bind] at h
  refine EvalDistEq.trans ?_ h
  simp only [plantRun, kgen, bind_assoc, pure_bind]
  exact EvalDistEq.rfl

/-- The label of the first key whose check passed with `Δ ≠ 0`. -/
noncomputable def lab [NeZero Q]
    (w : (Fin Q → Key AM Tv Sec) × ((Fin Q × Msg × Sig × Bool) × CSt Q Msg W C Z Sec Vld)) :
    Fin Q := by
  classical
  exact if h : ∃ k, BadW P w k then Classical.choose h else 0

/-- **The `H₄` abort, bounded by MSIS (`thm:comp`, `prop:keycheck`, `prop:keybias` guessing).**
`Pr_{H₃}[a check passes with Δ ≠ 0] ≤ Q_K · Pr[msisExp msisBg]`.

Hypothesis `hsound` (`prop:keycheck`, `keycheck_msis`; instantiated by `kcheck_sound` in
`CompKeyCheck`): a deviation `Δ ≠ 0` that passes the check for a secret in the support of `SD`
gives a solution `sol Δ` of the MSIS instance of `A`.

The guess is `KeyBias.guess_adv` with `hemb` discharged: the event is witnessed in the outcome,
and in the planted game the guessed key's matrix is the challenge (`msis_win_eq`).

Differences from the paper: `AD` is the matrix law conditioned on `d = 0`, so `Adv_MSIS` is the
advantage for that law (the paper's conditioning factor is inside it); the keys are drawn at time
0 and the plant is `sampleFun_plant` (the eager form of `plant_core`); the reduction plays `H₃`
(shares of `0`, withheld views), as the paper's does from `H₃` on. -/
theorem bad4_le_msis [NeZero Q]
    (hsound : ∀ A s Δ, s ∈ support P.SD → P.kcheck A s Δ = true → Δ ≠ 0 → isSol A (sol Δ) = true) :
    Pr{let z ← gameRun P (mH 3) adv}[Bad4 z.2] ≤
      (Q : ℝ≥0∞) * Pr{let b ← msisExp P isSol (msisBg P sol adv)}[b = true] := by
  classical
  let forged := fun w : (Fin Q → Key AM Tv Sec) × ((Fin Q × Msg × Sig × Bool) ×
    CSt Q Msg W C Z Sec Vld) => ∃ k, BadW P w k
  let win := fun (j : Fin Q) (w : (Fin Q → Key AM Tv Sec) × ((Fin Q × Msg × Sig × Bool) ×
    CSt Q Msg W C Z Sec Vld)) => isSol (w.1 j).1.1 (sol ((w.2.2.b4 j).getD 0)) = true
  -- the H₄ event is the witnessed event on the support
  have h1 : Pr{let z ← gameRun P (mH 3) adv}[Bad4 z.2] ≤
      Pr{let w ← keysRun P adv (mH 3)}[forged w] := by
    have : gameRun P (mH 3) adv = Prod.snd <$> keysRun P adv (mH 3) := by
      simp [gameRun, keysRun, map_bind]
    rw [this, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun w hw ⟨k, hk⟩ => ?_
    simp only [keysRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨keys, hkeys, z, hz, rfl⟩ := hw
    obtain ⟨Δ, hΔ⟩ := Option.ne_none_iff_exists'.1 hk
    have := run_b4 P (mH 3) keys (advF P adv) z hz k Δ hΔ
    exact ⟨k, Δ, hΔ, (mem_support_kgen P (mem_support_sampleFun _ Q keys hkeys k)).1, this⟩
  -- the guess (`prop:keybias`), `hemb` discharged
  have h2 := KeyBias.guess_adv (keysRun P adv (mH 3))
    (fun j => do let A ← P.AD; plantRun P adv (mH 3) j A) forged (lab P)
    (fun j => plant_eq P adv (mH 3) j) win (fun j w hf hj => by
      have hc : BadW P w (lab P w) := by
        unfold lab; rw [dif_pos hf]; exact Classical.choose_spec hf
      rw [hj] at hc
      obtain ⟨Δ, hΔ, hs, hk, h0⟩ := hc
      simp only [win, hΔ, Option.getD_some]
      exact hsound _ _ _ hs hk h0)
  refine h1.trans (h2.trans (le_of_eq ?_))
  congr 1
  -- the reduction's win is the challenger's own check
  unfold KeyBias.guessed msisExp msisBg msisB
  simp only [bind_assoc, pure_bind]
  have hswap := EvalDistEq.bind_bind_swap (P.AD) ($ᵗ Fin Q) fun A j => do
    let w ← plantRun P adv (mH 3) j A
    pure (isSol A (sol ((w.2.2.b4 j).getD 0)))
  rw [hswap.prEvent_eq]
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun j => congrArg _ ?_
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun A => congrArg _ ?_
  simp only [LeanGames.Rej.prEvent_bind_pure']
  refine prEvent_congr_of_support _ _ _ fun w hw => ?_
  simp only [plantRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨s, _, f, _, z, _, rfl⟩ := hw
  simp [win]

/-- **`H₄` (handover), `thm:comp`.** Replacing every key check's bit by `1[Δ = 0]` changes the
game by at most `Q_K · Adv_MSIS(msisBg)`, the MSIS advantage of the explicit reduction.

Hypotheses: `hhon` (`prop:keycheck`, `keycheck_honest`: the true key passes) and `hsound`
(`prop:keycheck`, `keycheck_msis`: a passing `Δ ≠ 0` solves MSIS); both are instantiated for the
lattice check in `CompKeyCheck` (`kcheck_honest`, `kcheck_sound`).

Differences from the paper:
* the check is abstract (`kcheck`, opening `kopen A Δ`); the range test's error `ε_check` is not
  modelled (it is part of `ε_MPC`);
* after `H₄` a committee's dealt key is not tracked: in the model signing always uses the key
  drawn by `F_Key`, so the paper's "every committee holding a covered key holds the true key"
  holds by construction; a committee that would hold `s + Δ` after a passing `Δ ≠ 0` (the `H₄`
  event) signs with `s` in the model;
* `Adv_MSIS` is for `AD` (conditioned on `d = 0`) and the reduction guesses the key uniformly
  among the `Q` keys (the factor `Q_K`); the `W_adm` premise is not modelled (all `Q` keys may be
  installed). -/
theorem hop_H4 [NeZero Q] (hhon : ∀ A s, s ∈ support P.SD → P.kcheck A s 0 = true)
    (hsound : ∀ A s Δ, s ∈ support P.SD → P.kcheck A s Δ = true → Δ ≠ 0 → isSol A (sol Δ) = true) :
    tv (game P (mH 3) adv) (game P (mH 4) adv) ≤
      (Q : ℝ≥0∞) * Pr{let b ← msisExp P isSol (msisBg P sol adv)}[b = true] :=
  (tv_H3_H4 P hhon adv).trans (bad4_le_msis P isSol sol adv hsound)

end MSIS

end LeanGames.Comp
