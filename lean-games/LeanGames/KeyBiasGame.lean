import LeanGames.KeyBiasGuess

/-!
# `prop:keybias`: selective abort in an abstract key setup, both challenge cases

An abstract ideal key setup with `M` runs, labels `Fin M` fixed in advance. One lazily sampled
oracle serves two kinds of points:

* `inl i`: run `i`'s key `(ρ_i, sk_i) ← KD`, drawn on first use and read only by the key setup
  (the adversary has no query for it), so `ρ_i` stays hidden until the run is opened;
* `inr x`: `ExpandA(x) ← AD`, which the adversary queries at any point.

The adversary (`aspec`) opens runs (learning `ρ_i` and the public key), completes any subset of
the opened runs (a run whose matrix `ExpandA(ρ_i)` is bad is discarded: the bad-seed rule, a
function of the matrix alone), installs any completed runs, asks signatures under installed keys,
and finally claims a forgery `(a, m, σ)`. It is a forgery when run `a` is installed, `σ` verifies
under run `a`'s key, and `m` was not signed under run `a`.

* `msis_plant_eq`: the MSIS reduction's game with guess `j` (it draws run `j`'s key at time 0
  and fixes `ExpandA(ρ_j) := A*`, the challenge) is distributed as the real game.
* `euf_plant_eq`: the `EUF-CMA^{+t0}` reduction's game with guess `j` (run `j`'s key is the
  challenge key, nothing programmed) is distributed as the real game.
* `keybias_msis`, `keybias_euf`: the guess is right and the forgery holds with probability
  exactly `Pr[forgery] / M`, and `Pr[forgery] ≤ M · Adv_B`.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.KeyBias

section Defs

variable (M : ℕ) (P V Sec Pub Msg Sig : Type)

/-- Answer types of the core oracle: a run's key at `inl i`, a matrix at `inr x`. -/
def KR : Fin M ⊕ P → Type
  | .inl _ => P × Sec
  | .inr _ => V

/-- The core spec of the key-setup game: coins, run keys and ExpandA. -/
abbrev kspec := cspec (Fin M ⊕ P) (KR M P V Sec)

/-- The per-point distributions: `KD` for run keys, `AD` for ExpandA. -/
def kdist (KD : ProbComp (P × Sec)) (AD : ProbComp V) : (x : Fin M ⊕ P) → ProbComp (KR M P V Sec x)
  | .inl _ => KD
  | .inr _ => AD

/-- Run `i`'s key (read by the key setup only). -/
def keyQ (i : Fin M) : OracleComp (kspec M P V Sec) (P × Sec) :=
  liftM (OracleSpec.query (spec := kspec M P V Sec) (.ro (.inl i)))

/-- ExpandA at `x`. -/
def expQ (x : P) : OracleComp (kspec M P V Sec) V :=
  liftM (OracleSpec.query (spec := kspec M P V Sec) (.ro (.inr x)))

/-- The signature scheme's operations, as programs that may query coins and ExpandA. -/
structure Scheme where
  /-- The public key `t` from the seed and the secret. -/
  pubF : P → Sec → OracleComp (kspec M P V Sec) Pub
  /-- The bad-seed rule: a run with `bad (ExpandA ρ)` is discarded (`d > 0`). -/
  bad : V → Bool
  /-- Signing. -/
  signF : P → Sec → Msg → OracleComp (kspec M P V Sec) Sig
  /-- Verification under `(ρ, t)`. -/
  verF : P → Pub → Msg → Sig → OracleComp (kspec M P V Sec) Bool

/-- Adversary queries: coins, ExpandA, and the key-setup interface. -/
inductive AIdx where
  | coin (n : ℕ)
  | expA (x : P)
  | openRun (i : Fin M)
  | complete (i : Fin M)
  | install (i : Fin M)
  | sign (i : Fin M) (m : Msg)

/-- Answers: opening shows `(ρ_i, t_i)`; completion and installation report success; a
signature is given only under an installed key. -/
def aspec : OracleSpec (AIdx M P Msg) := fun
  | .coin n => Fin (n + 1)
  | .expA _ => V
  | .openRun _ => P × Pub
  | .complete _ => Bool
  | .install _ => Bool
  | .sign _ _ => Option Sig

/-- Key-setup state: opened, completed and installed runs, signed `(run, message)` pairs. -/
structure KSt where
  opened : Fin M → Bool
  completed : Fin M → Bool
  installed : Fin M → Bool
  signed : List (Fin M × Msg)

/-- The initial key-setup state. -/
def KSt.init : KSt M Msg := ⟨fun _ => false, fun _ => false, fun _ => false, []⟩

/-- Outcome: the claimed run `a`, whether the claim is a forgery under run `a`'s installed key,
and the forgery. -/
structure Outcome where
  a : Fin M
  forged : Bool
  msg : Msg
  sig : Sig

variable {M P V Sec Pub Msg Sig}

/-- The ideal key setup with selective abort. -/
def ctrl (S : Scheme M P V Sec Pub Msg Sig) :
    QueryImpl (aspec M P V Pub Msg Sig) (StateT (KSt M Msg) (OracleComp (kspec M P V Sec))) :=
  fun t => match t with
  | .coin n => StateT.lift (liftM (OracleSpec.query (spec := kspec M P V Sec) (.coin n)))
  | .expA x => StateT.lift (expQ M P V Sec x)
  | .openRun i => StateT.mk fun st => do
      let k ← keyQ M P V Sec i
      let pk ← S.pubF k.1 k.2
      pure ((k.1, pk), { st with opened := Function.update st.opened i true })
  | .complete i => StateT.mk fun st =>
      if st.opened i then do
        let k ← keyQ M P V Sec i
        let A ← expQ M P V Sec k.1
        if S.bad A then pure (false, st)
        else pure (true, { st with completed := Function.update st.completed i true })
      else pure (false, st)
  | .install i => StateT.mk fun st =>
      if st.completed i then pure (true, { st with installed := Function.update st.installed i true })
      else pure (false, st)
  | .sign i m => StateT.mk fun st =>
      if st.installed i then do
        let k ← keyQ M P V Sec i
        let σ ← S.signF k.1 k.2 m
        pure (some σ, { st with signed := (i, m) :: st.signed })
      else pure (none, st)

variable [DecidableEq Msg]

/-- The key-setup game: the adversary against the ideal key setup, then the forgery check. -/
def ksGame (S : Scheme M P V Sec Pub Msg Sig)
    (adv : OracleComp (aspec M P V Pub Msg Sig) (Fin M × Msg × Sig)) :
    OracleComp (kspec M P V Sec) (Outcome M Msg Sig) := do
  let r ← (simulateQ (ctrl S) adv).run (KSt.init M Msg)
  let k ← keyQ M P V Sec r.1.1
  let pk ← S.pubF k.1 k.2
  let ok ← S.verF k.1 pk r.1.2.1 r.1.2.2
  pure ⟨r.1.1, r.2.installed r.1.1 && ok && decide ((r.1.1, r.1.2.1) ∉ r.2.signed),
    r.1.2.1, r.1.2.2⟩

variable [DecidableEq P]

/-- The real game, all points lazily sampled. -/
def realGame (KD : ProbComp (P × Sec)) (AD : ProbComp V) (S : Scheme M P V Sec Pub Msg Sig)
    (adv : OracleComp (aspec M P V Pub Msg Sig) (Fin M × Msg × Sig)) :
    ProbComp (Outcome M Msg Sig) :=
  (simulateQ (lazyImpl (kdist M P V Sec KD AD)) (ksGame S adv)).run' Cache.empty

/-- The MSIS reduction's game with guess `j`: at time 0 it draws run `j`'s key `k`, takes the
challenge `A* ← AD`, and fixes `ExpandA(ρ_j) := A*`; it samples everything else lazily. -/
def msisPlant (KD : ProbComp (P × Sec)) (AD : ProbComp V) (S : Scheme M P V Sec Pub Msg Sig)
    (adv : OracleComp (aspec M P V Pub Msg Sig) (Fin M × Msg × Sig)) (j : Fin M) :
    ProbComp (Outcome M Msg Sig) := do
  let k ← KD
  let Astar ← AD
  (simulateQ (lazyImpl (kdist M P V Sec KD AD)) (ksGame S adv)).run'
    (Function.update (Function.update (Cache.empty (R := KR M P V Sec)) (.inl j) (some k))
      (.inr k.1) (some Astar))

/-- The `EUF-CMA^{+t0}` reduction's game with guess `j`: run `j`'s key is the challenge key
`k* ← KD`; ExpandA is not programmed. -/
def eufPlant (KD : ProbComp (P × Sec)) (AD : ProbComp V) (S : Scheme M P V Sec Pub Msg Sig)
    (adv : OracleComp (aspec M P V Pub Msg Sig) (Fin M × Msg × Sig)) (j : Fin M) :
    ProbComp (Outcome M Msg Sig) := do
  let kstar ← KD
  (simulateQ (lazyImpl (kdist M P V Sec KD AD)) (ksGame S adv)).run'
    (Function.update (Cache.empty (R := KR M P V Sec)) (.inl j) (some kstar))

end Defs

variable {M : ℕ} {P V Sec Pub Msg Sig : Type} [DecidableEq P] [DecidableEq Msg]
variable (KD : ProbComp (P × Sec)) (AD : ProbComp V) (S : Scheme M P V Sec Pub Msg Sig)
  (adv : OracleComp (aspec M P V Pub Msg Sig) (Fin M × Msg × Sig))

/-- The MSIS reduction's game with any guess is distributed as the real game: two plantings at
time 0, run `j`'s key at `inl j`, then `A*` at `inr ρ_j` (`plant_core` twice). Part of
`prop:keybias`; the bad-seed discards are inside `ksGame`, so they are covered.

Differences from the paper: abstract key setup (`M` bounds `Q_K W_adm (1+n_rec) R_key`, labels
`(e, r)` are `Fin M`, any completed run may be installed, one key distribution `KD` stands for
`lem:keydist`, `bad` is any predicate on the matrix); the ideal `F^(R_key)` is the model
(`ε_MPC^Key`, members, ledgers and the run cap are not modelled; the cap holds by construction);
no corruption queries (the paper's realization is static-only; that an unopened `ρ` is in no
member's state shows only as the adversary having no query for run keys); `F^(R_key)` draws a
run's key when it reaches the run, here on the key setup's first read, which this theorem shows
equivalent to a time-0 draw. -/
theorem msis_plant_eq (j : Fin M) : msisPlant KD AD S adv j =ᵈ realGame KD AD S adv := by
  unfold msisPlant realGame
  have h1 := plant_core (kdist M P V Sec KD AD) (ksGame S adv) Cache.empty (.inl j) rfl
  refine EvalDistEq.trans ?_ h1
  refine EvalDistEq.bind_right _ fun k => ?_
  exact plant_core (kdist M P V Sec KD AD) (ksGame S adv) _ (.inr k.1)
    (by rw [Function.update_of_ne (by simp)]; rfl)

/-- The `EUF-CMA^{+t0}` reduction's game with any guess is distributed as the real game
(`prop:keybias`; `plant_core` at `inl j`, ExpandA untouched).

Differences from the paper: abstract key setup (`M` bounds `Q_K W_adm (1+n_rec) R_key`, labels
`(e, r)` are `Fin M`, any completed run may be installed, one key distribution `KD` stands for
`lem:keydist`, `bad` is any predicate on the matrix); the ideal `F^(R_key)` is the model
(`ε_MPC^Key`, members, ledgers and the run cap are not modelled; the cap holds by construction);
no corruption queries (the paper's realization is static-only; that an unopened `ρ` is in no
member's state shows only as the adversary having no query for run keys); `F^(R_key)` draws a
run's key when it reaches the run, here on the key setup's first read, which this theorem shows
equivalent to a time-0 draw. -/
theorem euf_plant_eq (j : Fin M) : eufPlant KD AD S adv j =ᵈ realGame KD AD S adv :=
  plant_core (kdist M P V Sec KD AD) (ksGame S adv) Cache.empty (.inl j) rfl

variable [NeZero M]

/-- **`prop:keybias`, MSIS case.** The reduction guesses a run label `j` uniformly at time 0,
draws run `j`'s key, and fixes `ExpandA(ρ_j) := A*`, the MSIS challenge. Then

* (exact) for each `j`, the reduction with guess `j` sees a forgery under run `j`'s key with
  exactly the real `Pr[forgery ∧ a = j]`; over the uniform guess this is exactly
  `Pr[forgery] / M`; and `Σ_j Pr[forgery ∧ a = j] = Pr[forgery]`;
* (advantage) for any MSIS win event `win j z` of the reduction implied by a forgery under run
  `j`'s key, `Pr[forgery] ≤ M · Pr[win]`.

The bad-seed discards are simulated exactly: the key setup computes them from `ExpandA(ρ_i)`,
which for run `j` is `A*`. `AD` is unconditioned: a bad `A*` makes run `j` uncompletable, so it
is priced by the guess, with no conditioning factor.

Differences from the paper:
* abstract key setup in place of the runs: `M` bounds `Q_K W_adm (1+n_rec) R_key` and the
  labels `(e, r)` are `Fin M`; installation is any completed run the adversary picks (the paper's
  `F^(R_key)` adopts the first completed run of each committee, a special case); all runs share
  one key distribution `KD` (`lem:keydist` is an input);
* the ideal `F^(R_key)` is the model: `ε_MPC^Key`, members, ledgers and corruption (static or
  adaptive) are not modelled; the paper's claim that corruption reveals no unopened `ρ` is
  reflected only in that the adversary has no query for run keys;
* `win` is an event on the simulated outcome, which does not contain `A*`, so the advantage
  clause adds nothing beyond the exact one until `hemb` is discharged;
* the turning of a forgery under `A*` into an MSIS solution (`H_1`–`H_6` of `thm:comp`) is the
  hypothesis `hemb`, not proved here; one `A*` per step (the paper's SelfTargetMSIS and MLWE
  steps plant the same way). -/
theorem keybias_msis :
    (∀ j, Pr{let z ← msisPlant KD AD S adv j}[z.forged = true ∧ z.a = j] =
      Pr{let z ← realGame KD AD S adv}[z.forged = true ∧ z.a = j]) ∧
    Pr{let w ← guessed (msisPlant KD AD S adv)}[w.2.forged = true ∧ w.2.a = w.1] =
      (M : ℝ≥0∞)⁻¹ * Pr{let z ← realGame KD AD S adv}[z.forged = true] ∧
    ∑ j, Pr{let z ← realGame KD AD S adv}[z.forged = true ∧ z.a = j] =
      Pr{let z ← realGame KD AD S adv}[z.forged = true] ∧
    ∀ win : Fin M → Outcome M Msg Sig → Prop,
      (∀ j z, z.forged = true → z.a = j → win j z) →
      Pr{let z ← realGame KD AD S adv}[z.forged = true] ≤
        (M : ℝ≥0∞) * Pr{let w ← guessed (msisPlant KD AD S adv)}[win w.1 w.2] :=
  ⟨guess_fixed _ _ (fun z => z.forged = true) Outcome.a (msis_plant_eq KD AD S adv),
    guess_eq _ _ (fun z => z.forged = true) Outcome.a (msis_plant_eq KD AD S adv), guess_sum _ (fun z => z.forged = true) Outcome.a,
    fun win hemb => guess_adv _ _ (fun z => z.forged = true) Outcome.a (msis_plant_eq KD AD S adv) win hemb⟩

/-- **`prop:keybias`, `EUF-CMA^{+t0}` case.** The reduction guesses a run label `j` uniformly and
uses the challenge key `k* ← KD` as run `j`'s key; ExpandA is not programmed. Same conclusions as
`keybias_msis`.

Differences from the paper: as for `keybias_msis`; in addition the reduction is modelled as a
planted game in which `k*` is a value: that the reduction uses `sk*` only through the challenger's
signing oracle (the key setup uses a run's secret only in `signF` and `pubF`, and `pubF`'s output
`t*` is part of the challenge) is read off `ctrl`, not proved as an oracle-only reduction; the
challenge win (`hemb`: a fresh forgery under run `j` is a fresh forgery for the challenger, since
exactly run `j`'s signing queries go to it) is a hypothesis. -/
theorem keybias_euf :
    (∀ j, Pr{let z ← eufPlant KD AD S adv j}[z.forged = true ∧ z.a = j] =
      Pr{let z ← realGame KD AD S adv}[z.forged = true ∧ z.a = j]) ∧
    Pr{let w ← guessed (eufPlant KD AD S adv)}[w.2.forged = true ∧ w.2.a = w.1] =
      (M : ℝ≥0∞)⁻¹ * Pr{let z ← realGame KD AD S adv}[z.forged = true] ∧
    ∑ j, Pr{let z ← realGame KD AD S adv}[z.forged = true ∧ z.a = j] =
      Pr{let z ← realGame KD AD S adv}[z.forged = true] ∧
    ∀ win : Fin M → Outcome M Msg Sig → Prop,
      (∀ j z, z.forged = true → z.a = j → win j z) →
      Pr{let z ← realGame KD AD S adv}[z.forged = true] ≤
        (M : ℝ≥0∞) * Pr{let w ← guessed (eufPlant KD AD S adv)}[win w.1 w.2] :=
  ⟨guess_fixed _ _ (fun z => z.forged = true) Outcome.a (euf_plant_eq KD AD S adv),
    guess_eq _ _ (fun z => z.forged = true) Outcome.a (euf_plant_eq KD AD S adv), guess_sum _ (fun z => z.forged = true) Outcome.a,
    fun win hemb => guess_adv _ _ (fun z => z.forged = true) Outcome.a (euf_plant_eq KD AD S adv) win hemb⟩

end LeanGames.KeyBias
