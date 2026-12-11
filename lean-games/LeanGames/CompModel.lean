import LeanGames.BatchMain
import LeanGames.KeyBiasGame
import LeanGames.HChainD1

/-!
# `thm:comp` (sec-custody.tex): the abstract composition model

One model shared by every hop of `thm:comp`.

* **Keys.** `Q` key slots (`Q = Q_K`). Each key is `((A, t), s)`: `A ← AD` (ExpandA, conditioned on
  `d = 0` inside `AD`), `s ← SD`, `t = tOf A s`. All keys are drawn at time 0 (`sampleFun`); the
  public key `(A, t)` is published on request (`pub k`), standing for `F_Key`.
* **Signing.** One batched `F^leak_Sign` (`brealImpl` of `cor:batch`) per key, on its own random
  oracle: the oracle on `(μ, w)` with `μ = (k, m)` is kept as one cache per key (domain separation
  by the key, as `tr = H(pk)` inside `μ` gives). The adversary reaches key `k`'s functionality with
  `sig k t` (hash, launch, reveal). Launch requests are logged; a forgery is on a message never
  launched under its key.
* **Custody.** A tree lifetime of key `k` (`custody k`) deals the key with the abstract scheme
  `(deal₁, auth₁, see₁)`: a dealing `d` (placement and shares), the predicate "the corrupt
  validators hold an authorized set", and the corrupt validators' view. At most `LT` lifetimes.
* **Committees and handovers.** `reshare k Δ` samples a committee and runs `F_Reshare`: the
  committee is dealt `s + Δ` with `(deal₂, auth₂, see₂)` (committee sampling is part of the
  dealing), the key check opens `kopen A Δ` and the bit `kcheck A s Δ`. `F_Key`'s first committee
  is `reshare k 0`. At most `LC` committees.
* **Corruption.** `corrupt v` adds `v` to the corrupt set; each dealing is seen by the validators
  corrupt when it is made (`def:corr`: every order taking effect during a service was placed
  before the sampling).
* **Modes** switch the hybrids: `w1`/`w2` withhold an authorized set's view (`H₁`/`H₂`), `zero`
  deals `0` (`H₃`), `ideal` replaces the check bit by `1[Δ = 0]` (`H₄`), `ghost` records the `H₄`
  event (a check passing with `Δ ≠ 0`) in the state.
* **Bad events** in the state: `b1` (lifetimes whose dealing an authorized set saw), `b2`
  (committees out of their trust model), `b4 k` (the first deviation that passed key `k`'s check).

Differences from the paper's model (`thm:comp`, `def:corr`, the five functionalities), global to
every hop:
* **epochs** are not explicit: `L_E` enters only through `Q = Q_K` (keys) and the caps `L_T`,
  `L_C`; pipelining, recovery and `F_Redeal`, `F_Beacon` are inside the abstract dealings;
* **corruption budget**: `corrupt` is unbounded; `F`, `m` and `Δ_c` act only through the
  hypotheses `hleak` and `hcomm` of `H₁`, `H₂`; each dealing is seen by the validators corrupt when
  it is made (static per dealing; adaptive custody corruption is not modelled);
* **installed keys**: there is no installation predicate; every key is signable and a forgery may
  be claimed under any key (`W_adm`, the set `𝓔` and `prop:keybias`'s selection are not modelled);
* **random oracle**: one cache per key (domain separation by key; collisions of `μ` across keys
  are idealized away), so "shared across epochs" holds within each key;
* **signing** always uses the key `F_Key` drew, with one attempt counter per `(key, μ)`; the key a
  committee holds after a handover is not tracked;
* `ε_MPC` is not modelled; the conditioning on `d = 0` is inside `AD`.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

/-! ## Interface -/

/-- Adversary queries. -/
inductive AQ (Q : ℕ) (Msg W Sec Vld : Type) where
  | coin (n : ℕ)
  | sig (k : Fin Q) (t : Rej.Idx Msg W)
  | corrupt (v : Vld)
  | pub (k : Fin Q)
  | fresh (k : Fin Q) (m : Msg)
  | custody (k : Fin Q)
  | reshare (k : Fin Q) (Δ : Sec)

/-- Answers: `sig k t` is answered as by `cor:batch`'s interface; `pub` gives `(A, t)`; `fresh`
says whether a message was never launched under a key; `custody` and `reshare` give the corrupt
view (`none` when refused or withheld) and, for `reshare`, the check's opening and bit. -/
abbrev aspec (Q : ℕ) (Msg W C Z AM Tv Sec Vld V₁ V₂ Opn : Type) : OracleSpec (AQ Q Msg W Sec Vld) := fun
  | .coin n => Fin (n + 1)
  | .sig _ t => bspec Msg W C Z t
  | .corrupt _ => Unit
  | .pub _ => AM × Tv
  | .fresh _ _ => Bool
  | .custody _ => Option V₁
  | .reshare _ _ => Option (Opn × Bool × Option V₂)

/-- The system: the batch parameters, caps, key generation, the signer of `cor:batch` per key, the
two sharing schemes, and the key check. -/
structure Sys (Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type) where
  /-- Attempts per batch (`S` of `cor:batch`). -/
  S : ℕ
  /-- Attempt budget per `(key, μ)`. -/
  κ : ℕ
  /-- Cap on tree lifetimes (`L_T`). -/
  LT : ℕ
  /-- Cap on committees (`L_C`). -/
  LC : ℕ
  /-- ExpandA's output distribution (conditioned on `d = 0`). -/
  AD : ProbComp AM
  /-- The secret `(s₁, s₂)`. -/
  SD : ProbComp Sec
  /-- `t = A s₁ + s₂`. -/
  tOf : AM → Sec → Tv
  /-- The attempt of `cor:batch` under a key: mask, commitment, response. -/
  commit : AM × Tv → Sec → ProbComp St
  wOf : AM × Tv → Sec → St → W
  respond : AM × Tv → Sec → St → C → Bool × Z
  /-- The simulator of `cor:batch` from the public key. -/
  simAtt : AM × Tv → C → ProbComp (Option Z)
  simPoint : AM × Tv → Z → C → W
  /-- Verification: the point `w'` recomputed from a signature and the claimed `c̃`. -/
  verPt : AM × Tv → Msg → Sig → W × C
  /-- Custody tree sharing: dealing, authorized-set predicate of a corrupt set, its view. -/
  deal₁ : Sec → ProbComp D₁
  auth₁ : Finset Vld → D₁ → Bool
  see₁ : Finset Vld → D₁ → V₁
  /-- Committee sampling and sharing. -/
  deal₂ : Sec → ProbComp D₂
  auth₂ : Finset Vld → D₂ → Bool
  see₂ : Finset Vld → D₂ → V₂
  /-- The key check's bit `b_key` (with `r = 0`) for `A`, the true secret and the deviation. -/
  kcheck : AM → Sec → Sec → Bool
  /-- The check's opening `r = AΔ₁ + Δ₂`. -/
  kopen : AM → Sec → Opn

/-- Hybrid switches. -/
structure Mode where
  w1 : Bool
  w2 : Bool
  zero : Bool
  ideal : Bool
  ghost : Bool

/-- The game state. -/
structure CSt (Q : ℕ) (Msg W C Z Sec Vld : Type) where
  cor : Finset Vld
  nT : ℕ
  nC : ℕ
  b1 : Finset ℕ
  b2 : Finset ℕ
  b4 : Fin Q → Option Sec
  sg : Fin Q → RState Msg W C (ℕ × Z)
  log : List (Fin Q × Msg)

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}

/-- The initial state. -/
def CSt.init : CSt Q Msg W C Z Sec Vld := ⟨∅, 0, 0, ∅, ∅, fun _ => none, fun _ => rInit, []⟩

/-- Logging launch requests. -/
def logT (k : Fin Q) : Rej.Idx Msg W → List (Fin Q × Msg) → List (Fin Q × Msg)
  | .launch m, l => (k, m) :: l
  | _, l => l

/-- A key. -/
abbrev Key (AM Tv Sec : Type) := (AM × Tv) × Sec

variable [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

/-- Key `key`'s batched `F^leak_Sign`. -/
def sigOf (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig) (key : Key AM Tv Sec) :
    QueryImpl (bspec Msg W C Z) (StateT (RState Msg W C (ℕ × Z)) ProbComp) :=
  brealImpl P.S P.κ (P.commit key.1 key.2) (P.wOf key.1 key.2) (P.respond key.1 key.2)

/-- The simulator `Sim_batch(A, t)` of key `pk`. -/
def simOf (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig) (pk : AM × Tv) :
    QueryImpl (bspec Msg W C Z) (StateT (RState Msg W C (ℕ × Z)) ProbComp) :=
  bsimImpl (M := Msg) P.S P.κ (P.simAtt pk) (P.simPoint pk)

variable (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig) (md : Mode)

/-- A tree lifetime of a key with secret `sec`. -/
def custRun (sec : Sec) (s : CSt Q Msg W C Z Sec Vld) :
    ProbComp (Option V₁ × CSt Q Msg W C Z Sec Vld) :=
    if s.nT < P.LT then do
      let d ← P.deal₁ (if md.zero then 0 else sec)
      pure (if md.w1 && P.auth₁ s.cor d then none else some (P.see₁ s.cor d),
        { s with
          nT := s.nT + 1
          b1 := if P.auth₁ s.cor d then insert s.nT s.b1 else s.b1 })
    else pure (none, s)

/-- A handover of key `k` with deviation `Δ` (`F_Reshare` and the key check). -/
def reshRun (k : Fin Q) (key : Key AM Tv Sec) (Δ : Sec) (s : CSt Q Msg W C Z Sec Vld) :
    ProbComp (Option (Opn × Bool × Option V₂) × CSt Q Msg W C Z Sec Vld) :=
    if s.nC < P.LC then do
      let d ← P.deal₂ (if md.zero then 0 else key.2 + Δ)
      pure (some (P.kopen key.1.1 Δ,
          if md.ideal then decide (Δ = 0) else P.kcheck key.1.1 key.2 Δ,
          if md.w2 && P.auth₂ s.cor d then none else some (P.see₂ s.cor d)),
        { s with
          nC := s.nC + 1
          b2 := if P.auth₂ s.cor d then insert s.nC s.b2 else s.b2
          b4 := if (md.ghost && P.kcheck key.1.1 key.2 Δ && decide (Δ ≠ 0) && (s.b4 k).isNone)
            = true then Function.update s.b4 k (some Δ) else s.b4 })
    else pure (none, s)

/-- The game's oracles, every key's signer run in the game. -/
def impl (keys : Fin Q → Key AM Tv Sec) :
    QueryImpl (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
      (StateT (CSt Q Msg W C Z Sec Vld) ProbComp) := fun t =>
  match t with
  | .coin n => StateT.mk fun s => do
      let i ← $ᵗ Fin (n + 1)
      pure (i, s)
  | .sig k u => StateT.mk fun s =>
      (fun r => (r.1, { s with sg := Function.update s.sg k r.2, log := logT k u s.log })) <$>
        (sigOf P (keys k) u).run (s.sg k)
  | .corrupt v => StateT.mk fun s => pure ((), { s with cor := insert v s.cor })
  | .pub k => StateT.mk fun s => pure ((keys k).1, s)
  | .fresh k m => StateT.mk fun s => pure (decide ((k, m) ∉ s.log), s)
  | .custody k => StateT.mk (custRun P md (keys k).2)
  | .reshare k Δ => StateT.mk (reshRun P md k (keys k) Δ)

section RunEq
variable (keys : Fin Q → Key AM Tv Sec) (s : CSt Q Msg W C Z Sec Vld)

lemma impl_coin (n : ℕ) : (impl P md keys (.coin n)).run s =
    ((do let i ← $ᵗ Fin (n + 1); pure (i, s)) : ProbComp (Fin (n + 1) × _)) := rfl
lemma impl_sig (k : Fin Q) (u : Rej.Idx Msg W) : (impl P md keys (.sig k u)).run s =
    ((fun r => (r.1, { s with sg := Function.update s.sg k r.2, log := logT k u s.log })) <$>
      (sigOf P (keys k) u).run (s.sg k) : ProbComp (bspec Msg W C Z u × _)) := rfl
lemma impl_corrupt (v : Vld) : (impl P md keys (.corrupt v)).run s =
    (pure ((), { s with cor := insert v s.cor }) : ProbComp (Unit × _)) := rfl
lemma impl_pub (k : Fin Q) : (impl P md keys (.pub k)).run s =
    (pure ((keys k).1, s) : ProbComp ((AM × Tv) × _)) := rfl
lemma impl_fresh (k : Fin Q) (m : Msg) : (impl P md keys (.fresh k m)).run s =
    (pure (decide ((k, m) ∉ s.log), s) : ProbComp (Bool × _)) := rfl
lemma impl_custody (k : Fin Q) : (impl P md keys (.custody k)).run s =
    custRun P md (keys k).2 s := rfl
lemma impl_reshare (k : Fin Q) (Δ : Sec) : (impl P md keys (.reshare k Δ)).run s =
    reshRun P md k (keys k) Δ s := rfl

end RunEq

/-- A query of the composition adversary. -/
def aq (t : AQ Q Msg W Sec Vld) :
    OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) ((aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn).Range t) :=
  liftM (OracleSpec.query (spec := aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) t)

/-- The adversary followed by the forgery check: the claimed key's public key, freshness of the
message under that key, and the oracle at the recomputed point `w'`. Output: the claim and the
forgery bit. -/
def advF (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig × Bool) := do
  let r ← adv
  let pk : AM × Tv ← aq (C := C) (Z := Z) (V₁ := V₁) (V₂ := V₂) (Opn := Opn) (.pub r.1)
  let fr : Bool ← aq (C := C) (Z := Z) (AM := AM) (Tv := Tv) (V₁ := V₁) (V₂ := V₂) (Opn := Opn)
    (.fresh r.1 r.2.1)
  let c : C ← aq (Z := Z) (AM := AM) (Tv := Tv) (V₁ := V₁) (V₂ := V₂) (Opn := Opn)
    (.sig r.1 (.hash r.2.1 (P.verPt pk r.2.1 r.2.2).1))
  pure (r.1, r.2.1, r.2.2, fr && decide (c = (P.verPt pk r.2.1 r.2.2).2))

/-- Key generation: `A ← AD`, `s ← SD`, `t = tOf A s`. -/
def kgen : ProbComp (Key AM Tv Sec) := do
  let A ← P.AD
  let s ← P.SD
  pure ((A, P.tOf A s), s)

/-- `n` independent samples. -/
def sampleFun {α : Type} (g : ProbComp α) : (n : ℕ) → ProbComp (Fin n → α)
  | 0 => pure Fin.elim0
  | n + 1 => do
      let x ← g
      let f ← sampleFun g n
      pure (Fin.cons x f)

/-- The game's run with fixed keys. -/
def runK (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (keys : Fin Q → Key AM Tv Sec) :
    ProbComp ((Fin Q × Msg × Sig × Bool) × CSt Q Msg W C Z Sec Vld) :=
  (simulateQ (impl P md keys) (advF P adv)).run CSt.init

/-- The game's run: keys at time 0, then the adversary and the forgery check. -/
def gameRun (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    ProbComp ((Fin Q × Msg × Sig × Bool) × CSt Q Msg W C Z Sec Vld) := do
  let keys ← sampleFun (kgen P) Q
  runK P md adv keys

/-- The game's output: the claim and the forgery bit. -/
def game (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    ProbComp (Fin Q × Msg × Sig × Bool) :=
  Prod.fst <$> gameRun P md adv

/-- The hybrids' modes: `H₀` real; `H₁` withholds lifetimes seen by an authorized set; `H₂` also
committees out of their trust model; `H₃` deals `0`; `H₄` ideal check; `H₄'` drops the ghost. -/
def mH : ℕ → Mode
  | 0 => ⟨false, false, false, false, true⟩
  | 1 => ⟨true, false, false, false, true⟩
  | 2 => ⟨true, true, false, false, true⟩
  | 3 => ⟨true, true, true, false, true⟩
  | 4 => ⟨true, true, true, true, true⟩
  | _ => ⟨true, true, true, true, false⟩

/-- The forgery event. -/
def forged (z : Fin Q × Msg × Sig × Bool) : Prop := z.2.2.2 = true

end LeanGames.Comp
