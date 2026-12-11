import LeanGames.Tools
import LeanGames.RejMain

/-!
# `lem:keydist` (sec-keysetup.tex): the dealerless key distribution in the classical ROM

* `rejS`: the MPC's rejection sampler (phase `keygen`): it draws `N` candidates from `D`, opens
  each one's validity bit `ok`, and keeps the first `n` valid ones; it aborts when fewer than `n`
  are valid.
* `rejS_eq`: the sampler's output is distributed as a validity pattern drawn from coins alone
  (`patS`) and, when the pattern has `n` valid candidates, `n` independent draws from `Dok`
  (`iidS`), independent of the pattern.
* `fipsKG`, `dlKG`: FIPS 204 KeyGen and one dealerless run in the ROM: `ρ` uniform, `A = ExpandA(ρ)`
  one draw of the oracle at `ρ`, the secret from ExpandS (i.i.d. `Dok`) or from `rejS`, and
  `t = tOf A s`. `dlKG` applies the bad-seed rule `bad A` after phase `coin`.
* `keydist_eq`, `keydist`: the run's output is the pattern and, when it neither is discarded nor
  aborts, KeyGen's `(ρ, A, t)`, independent of the pattern; for every event `E`,
  `Pr_run[adopted key k ∧ E k] = Pr[no abort] · Pr_KeyGen[¬ bad A ∧ E]`, and with the abort
  probability at most `2^{-104.98}`, `Pr_KeyGen[¬ bad A ∧ E] ≤ Pr_run[adopted key k ∧ E k] + 2^{-104.98}`.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Red

/-- A bind congruence on the support of the first draw. -/
lemma bind_congr_supp {α β : Type} (mx : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support mx, f a =ᵈ g a) : (mx >>= f) =ᵈ (mx >>= g) := by
  let _ : MeasurableSpace β := ⊤
  exact EvalDistEq.of_evalDist_eq
    (evalDist_bind_congr_of_support mx f g fun a ha => (h a ha).evalDist_eq)

section Sampler

variable {B : Type}

/-- **The MPC's rejection sampler (phase `keygen` of `lem:keydist`).** With `b` candidates left
and `n` values still needed: draw a candidate from `D`, open its validity bit `ok`, keep it if
valid and still needed. Output: the opened validity bits and the kept values (`none`: fewer than
`n` valid candidates, the sampler's abort). -/
def rejS (D : ProbComp B) (ok : B → Bool) : ℕ → ℕ → ProbComp (List Bool × Option (List B))
  | 0, 0 => pure ([], some [])
  | 0, _ + 1 => pure ([], none)
  | b + 1, 0 => do
      let x ← D
      let r ← rejS D ok b 0
      pure (ok x :: r.1, r.2)
  | b + 1, n + 1 => do
      let x ← D
      if ok x then do
        let r ← rejS D ok b n
        pure (true :: r.1, (x :: ·) <$> r.2)
      else do
        let r ← rejS D ok b (n + 1)
        pure (false :: r.1, r.2)

/-- The validity pattern from coins alone: `b` coins, success when at least `n` are `true`. -/
def patS (coin : ProbComp Bool) : ℕ → ℕ → ProbComp (List Bool × Bool)
  | 0, 0 => pure ([], true)
  | 0, _ + 1 => pure ([], false)
  | b + 1, 0 => do
      let c ← coin
      let r ← patS coin b 0
      pure (c :: r.1, r.2)
  | b + 1, n + 1 => do
      let c ← coin
      if c then do
        let r ← patS coin b n
        pure (true :: r.1, r.2)
      else do
        let r ← patS coin b (n + 1)
        pure (false :: r.1, r.2)

/-- `n` independent draws from `Dok` (ExpandS's coefficients in the ROM). -/
def iidS (Dok : ProbComp B) : ℕ → ProbComp (List B)
  | 0 => pure []
  | n + 1 => do
      let x ← Dok
      let l ← iidS Dok n
      pure (x :: l)

/-- The factored sampler: the pattern, then, on success, `n` independent draws from `Dok`. -/
def factS (coin : ProbComp Bool) (Dok : ProbComp B) (b n : ℕ) :
    ProbComp (List Bool × Option (List B)) := do
  let p ← patS coin b n
  if p.2 then do
    let l ← iidS Dok n
    pure (p.1, some l)
  else pure (p.1, none)

variable (D Dok Dbad : ProbComp B) (coin : ProbComp Bool) (ok : B → Bool)

/-- **The kept candidates are independent of the validity pattern (`lem:keydist`, phase
`keygen`; `reject_count_indep` of `lean/`).** If a candidate is a coin `c` followed by a draw from
`Dok` (when `c`) or `Dbad` (otherwise), with `ok` true on `Dok`'s support and false on `Dbad`'s,
then the sampler's output (validity bits, kept values) is distributed as the pattern of the coins
and, when at least `n` are valid, `n` independent draws from `Dok`.

Differences from the paper: the candidate distribution is abstract (the half-byte instance,
uniform on `{0,…,15}` with `ok = (· < 9)` and `Dok` uniform on `{0,…,8}`, is `halfbyte_valid` of
`lean/`, not restated); the map `b ↦ η - b` is left to `tOf`. -/
theorem rejS_eq (hD : D =ᵈ (coin >>= fun c => cond c Dok Dbad))
    (hok : ∀ x ∈ support Dok, ok x = true) (hbad : ∀ x ∈ support Dbad, ok x = false) :
    ∀ b n, rejS D ok b n =ᵈ factS coin Dok b n := by
  intro b
  induction b with
  | zero =>
    intro n
    cases n <;> simp [rejS, factS, patS, iidS]
  | succ b ih =>
    intro n
    cases n with
    | zero =>
      have h1 : rejS D ok (b + 1) 0 =ᵈ (do
          let c ← coin
          let x ← cond c Dok Dbad
          let r ← rejS D ok b 0
          pure (ok x :: r.1, r.2)) := by
        simp only [rejS]
        simpa only [bind_assoc] using EvalDistEq.bind_left hD fun x => (do
          let r ← rejS D ok b 0
          pure (ok x :: r.1, r.2))
      refine h1.trans ?_
      have h2 : (do
          let c ← coin
          let x ← cond c Dok Dbad
          let r ← rejS D ok b 0
          pure (ok x :: r.1, r.2)) =ᵈ (do
          let c ← coin
          let r ← factS coin Dok b 0
          pure (c :: r.1, r.2)) := by
        refine EvalDistEq.bind_right _ fun c => ?_
        have h3 : ((cond c Dok Dbad) >>= fun x => (do
            let r ← rejS D ok b 0
            pure (ok x :: r.1, r.2))) =ᵈ ((cond c Dok Dbad) >>= fun _ => (do
            let r ← factS coin Dok b 0
            pure (c :: r.1, r.2))) := by
          refine bind_congr_supp _ fun x hx => ?_
          have hc : ok x = c := by
            cases c
            · exact hbad x hx
            · exact hok x hx
          rw [hc]
          exact EvalDistEq.bind_left (ih 0) _
        exact h3.trans (EvalDistEq.bind_const _ _)
      refine h2.trans ?_
      simp only [factS, patS, iidS, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun c => EvalDistEq.bind_right _ fun r => ?_
      cases r.2 <;> simp
    | succ n =>
      have h1 : rejS D ok (b + 1) (n + 1) =ᵈ (do
          let c ← coin
          let x ← cond c Dok Dbad
          if ok x then do
            let r ← rejS D ok b n
            pure (true :: r.1, (x :: ·) <$> r.2)
          else do
            let r ← rejS D ok b (n + 1)
            pure (false :: r.1, r.2)) := by
        simp only [rejS]
        simpa only [bind_assoc] using EvalDistEq.bind_left hD fun x =>
          if ok x then (do
            let r ← rejS D ok b n
            pure (true :: r.1, (x :: ·) <$> r.2))
          else (do
            let r ← rejS D ok b (n + 1)
            pure (false :: r.1, r.2))
      refine h1.trans ?_
      simp only [factS, patS, iidS, bind_assoc]
      refine EvalDistEq.bind_right _ fun c => ?_
      cases c with
      | false =>
        simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
        have h3 : (Dbad >>= fun x => if ok x then (do
            let r ← rejS D ok b n
            pure (true :: r.1, (x :: ·) <$> r.2))
          else (do
            let r ← rejS D ok b (n + 1)
            pure (false :: r.1, r.2))) =ᵈ (Dbad >>= fun _ => (do
            let r ← rejS D ok b (n + 1)
            pure (false :: r.1, r.2))) :=
          bind_congr_supp _ fun x hx => by simp [hbad x hx]
        refine (h3.trans (EvalDistEq.bind_const _ _)).trans ?_
        refine (EvalDistEq.bind_left (ih (n + 1)) _).trans ?_
        simp only [factS, bind_assoc]
        refine EvalDistEq.bind_right _ fun r => ?_
        cases r.2 <;> simp [iidS]
      | true =>
        simp only [Bool.cond_true, ↓reduceIte, pure_bind]
        have h3 : (Dok >>= fun x => if ok x then (do
            let r ← rejS D ok b n
            pure (true :: r.1, (x :: ·) <$> r.2))
          else (do
            let r ← rejS D ok b (n + 1)
            pure (false :: r.1, r.2))) =ᵈ (Dok >>= fun x => (do
            let r ← factS coin Dok b n
            pure (true :: r.1, (x :: ·) <$> r.2))) :=
          bind_congr_supp _ fun x hx => by
            simp only [hok x hx, ↓reduceIte]
            exact EvalDistEq.bind_left (ih n) _
        refine h3.trans ?_
        simp only [factS, bind_assoc]
        refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
        refine EvalDistEq.bind_right _ fun p => ?_
        cases hp : p.2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Option.map_eq_map,
            Option.map_none]
          exact EvalDistEq.bind_const _ _
        | true =>
          simp

end Sampler

/-- Independent draws: an event on the first and one on the second multiply. -/
lemma prEvent_indep {α β : Type} (mp : ProbComp α) (mk : ProbComp β) (P : α → Prop)
    (F : β → Prop) :
    Pr{let z ← (do let p ← mp; let k ← mk; pure (p, k))}[P z.1 ∧ F z.2] =
      Pr{let p ← mp}[P p] * Pr{let k ← mk}[F k] := by
  classical
  rw [prEvent_bind_eq_tsum]
  have h : ∀ p, Pr{let z ← (mk >>= fun k => pure (p, k))}[P z.1 ∧ F z.2] =
      if P p then Pr{let k ← mk}[F k] else 0 := fun p => by
    rw [LeanGames.Rej.prEvent_bind_pure']
    by_cases hp : P p <;> simp [hp]
  simp only [h, prEvent_eq_tsum_ite mp P, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  by_cases hp : P p <;> simp [hp]

/-! ## The key: FIPS 204 KeyGen and one dealerless run -/

section Key

variable {B X V Pub : Type} [SampleableType X]

/-- **FIPS 204 ML-DSA.KeyGen in the ROM (`lem:keydist`, first paragraph of the proof).** `ρ` is
uniform (one random-oracle answer at the fresh seed `ξ`), `A = ExpandA(ρ)` is one draw of the
oracle `H` at `ρ`, ExpandS's `n` coefficients are i.i.d. `Dok` (independent of `ρ`), and
`t = tOf A s`. Output `(ρ, A, t)`. -/
def fipsKG (Dok : ProbComp B) (H : X → ProbComp V) (n : ℕ) (tOf : V → List B → Pub) :
    ProbComp (X × V × Pub) := do
  let ρ ← $ᵗ X
  let A ← H ρ
  let s ← iidS Dok n
  pure (ρ, A, tOf A s)

/-- **One dealerless run in the ROM (`lem:keydist`).** Phase `coin` opens a uniform `ρ`; ExpandA is
the oracle `H` at `ρ`; the bad-seed rule (`rem:badseeds`) discards the run when `bad A`
(`none`); phase `keygen` runs `rejS` on `N` candidates for `n` coefficients and, unless it aborts,
outputs `(ρ, A, t)`. Output: `none` if discarded, else the opened validity bits and the key
(`none` on abort). -/
def dlKG (D : ProbComp B) (ok : B → Bool) (H : X → ProbComp V) (bad : V → Bool) (N n : ℕ)
    (tOf : V → List B → Pub) : ProbComp (Option (List Bool × Option (X × V × Pub))) := do
  let ρ ← $ᵗ X
  let A ← H ρ
  if bad A then pure none
  else do
    let r ← rejS D ok N n
    pure (some (r.1, r.2.map fun s => (ρ, A, tOf A s)))

variable (D Dok Dbad : ProbComp B) (coin : ProbComp Bool) (ok : B → Bool) (H : X → ProbComp V)
  (bad : V → Bool) (N n : ℕ) (tOf : V → List B → Pub)

/-- **`lem:keydist`, in distribution.** One dealerless run is distributed as: `ρ`, `A` as in
KeyGen; discarded iff `bad A`; otherwise the validity pattern from coins alone and, when it does
not abort, KeyGen's secret, independent of the pattern. -/
theorem keydist_eq (hD : D =ᵈ (coin >>= fun c => cond c Dok Dbad))
    (hok : ∀ x ∈ support Dok, ok x = true) (hbad : ∀ x ∈ support Dbad, ok x = false) :
    dlKG D ok H bad N n tOf =ᵈ (do
      let ρ ← $ᵗ X
      let A ← H ρ
      if bad A then pure none
      else do
        let p ← patS coin N n
        if p.2 then do
          let s ← iidS Dok n
          pure (some (p.1, some (ρ, A, tOf A s)))
        else pure (some (p.1, none))) := by
  unfold dlKG
  refine EvalDistEq.bind_right _ fun ρ => EvalDistEq.bind_right _ fun A => ?_
  cases bad A with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (EvalDistEq.bind_left (rejS_eq D Dok Dbad coin ok hD hok hbad N n) _).trans ?_
    simp only [factS, bind_assoc]
    refine EvalDistEq.bind_right _ fun p => ?_
    cases p.2 <;> simp

/-- **`lem:keydist` (sec-keysetup.tex).** In the classical ROM (the coin a fresh uniform `ρ`,
ExpandA the oracle `H`, KeyGen's sampler the abstract rejection sampler `rejS`), for every event
`E` on `(ρ, A, t)`:

* (exact) `Pr_run[not discarded, no abort, key k, E k] = Pr[no abort] · Pr_KeyGen[¬ bad A ∧ E]`,
  where `Pr[no abort]` is the pattern's success probability (coins alone). So, conditioned on not
  aborting, the run outputs KeyGen's `(ρ, A, t)`; with the bad-seed rule, conditioned on not being
  discarded, KeyGen's conditioned on `¬ bad A` (`d(ρ) = 0`); with `bad = false`, KeyGen's itself;
* (abort) with the abort probability at most `2^{-104.98}` (`habort`),
  `Pr_KeyGen[¬ bad A ∧ E] ≤ Pr_run[not discarded, no abort, key k, E k] + 2^{-104.98}`.

Named hypotheses: `hD`, `hok`, `hbad` (the candidate as a validity coin and a draw from the valid
or invalid part: `halfbyte_valid` of `lean/`, with coin `9/16`); `habort`
(`Pr[Bin(N, 9/16) < n] = 2^{KeygenAbortLog}`, `keygen_abort_bits` of `lean/`, stated as `≤` since
the exponent is rounded).

Differences from the paper:
* ExpandA is any per-point distribution `H`, drawn once at `ρ` (a lazily sampled random oracle
  on an empty cache, or a programmed one); FIPS's `ρ` is uniform directly (the ROM step
  `(ρ, ρ') = H(ξ)` at a fresh `ξ` is on paper), and ExpandS in the ROM is i.i.d. `Dok`
  (`iidS`) by the model, not derived from a squeezed stream;
* the run outputs `(ρ, A, t)` (so that `bad A` is expressible); the paper's output is `(ρ, t)`,
  a function of it;
* conditioning is stated multiplicatively (no division in `ℝ≥0∞`);
* one honest run: no member deviates, `ε_MPC^Key` is not modelled; the opened validity bits are
  the pattern, whose independence from the key is part of `keydist_eq`. -/
theorem keydist (hD : D =ᵈ (coin >>= fun c => cond c Dok Dbad))
    (hok : ∀ x ∈ support Dok, ok x = true) (hbad : ∀ x ∈ support Dbad, ok x = false)
    (E : X × V × Pub → Prop)
    (habort : Pr{let p ← patS coin N n}[p.2 = false] ≤ (2 : ℝ≥0∞) ^ (-104.98 : ℝ)) :
    Pr{let z ← dlKG D ok H bad N n tOf}[∃ pat k, z = some (pat, some k) ∧ E k] =
      Pr{let p ← patS coin N n}[p.2 = true] *
        Pr{let k ← fipsKG Dok H n tOf}[bad k.2.1 = false ∧ E k] ∧
    Pr{let k ← fipsKG Dok H n tOf}[bad k.2.1 = false ∧ E k] ≤
      Pr{let z ← dlKG D ok H bad N n tOf}[∃ pat k, z = some (pat, some k) ∧ E k] +
        (2 : ℝ≥0∞) ^ (-104.98 : ℝ) := by
  classical
  let g : List Bool × Bool → X × V × Pub → Option (List Bool × Option (X × V × Pub)) :=
    fun p k => if bad k.2.1 then none else if p.2 then some (p.1, some k) else some (p.1, none)
  have hprod : dlKG D ok H bad N n tOf =ᵈ (fun w => g w.1 w.2) <$>
      (do let p ← patS coin N n; let k ← fipsKG Dok H n tOf; pure (p, k)) := by
    refine (keydist_eq D Dok Dbad coin ok H bad N n tOf hD hok hbad).trans ?_
    simp only [fipsKG, map_bind, map_pure, bind_assoc]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
    refine EvalDistEq.bind_right _ fun ρ => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
    refine EvalDistEq.bind_right _ fun A => ?_
    cases hA : bad A with
    | true =>
      simp only [g, pure_bind, hA, ↓reduceIte]
      exact ((EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _).trans
        (EvalDistEq.bind_const _ _)).symm
    | false =>
      simp only [g, pure_bind, hA, Bool.false_eq_true, ↓reduceIte]
      refine EvalDistEq.bind_right _ fun p => ?_
      cases p.2 with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (EvalDistEq.bind_const _ _).symm
  have hev : ∀ (p : List Bool × Bool) (k : X × V × Pub),
      (∃ pat k', g p k = some (pat, some k') ∧ E k') ↔
        (p.2 = true ∧ (bad k.2.1 = false ∧ E k)) := fun p ⟨ρ, A, t⟩ => by
    simp only [g]
    cases hb : bad A <;> cases hp : p.2 <;> simp
  have h1 : Pr{let z ← dlKG D ok H bad N n tOf}[∃ pat k, z = some (pat, some k) ∧ E k] =
      Pr{let p ← patS coin N n}[p.2 = true] *
        Pr{let k ← fipsKG Dok H n tOf}[bad k.2.1 = false ∧ E k] := by
    rw [hprod.prEvent_eq, prEvent_map]
    simp only [hev]
    exact prEvent_indep _ _ (fun p : List Bool × Bool => p.2 = true)
      (fun k : X × V × Pub => bad k.2.1 = false ∧ E k)
  refine ⟨h1, ?_⟩
  rw [h1]
  have hsum : Pr{let p ← patS coin N n}[p.2 = true] + Pr{let p ← patS coin N n}[p.2 = false] = 1 := by
    have h := prEvent_add_prEvent_not_eq_prEvent_true (patS coin N n) (fun p => p.2 = true)
    simpa using h
  have hle : Pr{let k ← fipsKG Dok H n tOf}[bad k.2.1 = false ∧ E k] ≤ 1 := prEvent_le_one _
  calc Pr{let k ← fipsKG Dok H n tOf}[bad k.2.1 = false ∧ E k]
      = (Pr{let p ← patS coin N n}[p.2 = true] + Pr{let p ← patS coin N n}[p.2 = false]) *
          Pr{let k ← fipsKG Dok H n tOf}[bad k.2.1 = false ∧ E k] := by rw [hsum, one_mul]
    _ = Pr{let p ← patS coin N n}[p.2 = true] *
          Pr{let k ← fipsKG Dok H n tOf}[bad k.2.1 = false ∧ E k] +
        Pr{let p ← patS coin N n}[p.2 = false] *
          Pr{let k ← fipsKG Dok H n tOf}[bad k.2.1 = false ∧ E k] := add_mul _ _ _
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        calc _ ≤ Pr{let p ← patS coin N n}[p.2 = false] * 1 := mul_le_mul' le_rfl hle
          _ ≤ _ := by rw [mul_one]; exact habort

end Key

end LeanGames.Red
