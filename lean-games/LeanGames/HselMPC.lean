import LeanGames.HselMain
import LeanGames.MPCReal
import LeanGames.KeyBiasGame

/-!
# `cor:depth0` and `thm:minority`(c) with both `hsel` and `ε_MPC` derived; `gameH` and `KeyBias`

**Do `Hsel.hsel_le`'s hybrid and `MPC.compose`'s real-protocol bounds live on one game type? No.**

* `MPC.compose`, `compose_many` and `real3_le` bound events of an environment `G` run against
  `World`s whose functionalities `F_Key`, `F_Sign`, `F_share` are abstract parameters (the cited
  ones), placed side by side by `World.prod`: three independent states.
* `Hsel.gameH` is a concrete `ProbComp`. Its key setup, signing and custody all read one key
  vector drawn at time 0 and one joint state (`CSt × HSt`), and the keys never reach the
  adversary.
* So "the hybrid-model system `hybrid3 F_Key S_K F_Sign S_S F_share` run on `G` is the selective-abort
  hybrid `gameH` run by some hybrid adversary" cannot be proved for abstract functionalities, and
  `prod` cannot express functionalities that share a key. That identification stays a named
  hypothesis (`hideal`). It is the part that is common to the two earlier theorems: in
  `Hsel.cor_depth0_nohsel` it is folded into `hMPC`, in `MPC.cor_depth0_real` into `hsel`.

What the theorems here derive:
* the selective-abort-to-slot step (`Hsel.hsel_le`, with the budgets carried over by
  `selAdv_cor`, `selAdv_hash`, `selAdv_launch`);
* `ε_MPC = ε^Key_MPC + ε^Sign_MPC + ε_share` (`MPC.real3_le`, by `MPC.compose_many`) from the cited
  realizations (`hKey`, `hSign`, `hShare`).

Contents:
* `cor_depth0_full`, `minority_c_full`: `cor:depth0` and `thm:minority`(c) in the real-protocol
  world with no `hsel` and no `ε_MPC` hypothesis; the remaining named hypothesis on the hybrid is
  `hideal`.
* `gameHK`, `plantH`, `plantH_eq`, `keybias_gameH`: the link to `KeyBias`. An equality or bounded
  difference between `KeyBias.realGame` and `gameH` is not available, because their interfaces
  differ:
  - `KeyBias.Scheme.signF` is stateless, `gameH` signs with the stateful batched `F^leak_Sign`;
  - `KeyBias` has a lazy ExpandA oracle the adversary queries (`expA`), `gameH` has time-0 `kgen`;
  - `KeyBias` has no corruption, custody or handover queries;
  - the forgery checks differ (a signed list and `verF`, against the launch log and the hash
    recomputation).
  What is proved is the link through `prop:keybias`'s guessing step: `KeyBias`'s guess theorems
  (`guess_fixed`, `guess_eq`, `guess_sum`, `guess_adv`) applied to `gameH`, with run `j`'s key
  planted at time 0 (`plantH_eq`, by `Comp.sampleFun_plant`, the time-0 form of
  `KeyBias.plant_core`).
* `thm:comp` with epochs is not restated: its Lean form (`Epoch.comp_bound_epochs`) has no
  installation predicate, and its leak and committee hypotheses are on the slot model's state,
  which `hsel_le` does not carry over.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp Finset
open scoped ENNReal

namespace LeanGames.Hsel

open LeanGames.Comp LeanGames.Rej LeanGames.Batch LeanGames.Red

section Depth0

variable {ιIK ιAK ιBK ιIS ιAS ιBS ιSh : Type}
  {IK : OracleSpec ιIK} {AK : OracleSpec ιAK} {BK : OracleSpec ιBK}
  {IS : OracleSpec ιIS} {AS : OracleSpec ιAS} {BS : OracleSpec ιBS} {ESh : OracleSpec ιSh}
variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

/-- **`cor:depth0` (paper.tex) with `hsel` and `ε_MPC` both derived.** Static corruption of a set
`Cr` of at most `t` parties. The real system runs the key-setup protocol, the signing protocol
and the MPC's key sharing for `Cr` (`real3`). Then the real forgery probability is at most
`(ε^Key_MPC + ε^Sign_MPC + ε_share) + 6 (S A_all)(q_H + 1 + S A_all) ε + Q_K W_adm (1+n_rec) R_key · Adv`.

Derived here: `ε_MPC` as the sum of the three realization losses (`MPC.real3_le`, by
`MPC.compose_many`), and the selective-abort-to-slot step (`Hsel.hsel_le` with the budgets carried
over). Then `Red.cor_depth0`.

Named hypotheses:
* `hKey`, `hSign`, `hShare`: ATLAS realizes `F_Key^(R_key)` and `F_Sign^leak`, and its sharing is
  `ε_share`-close to the ideal one, for every static corrupt set of at most `t` (cited);
* `hAK`, `hAS`, `hASh`: the plugged environments are admissible (paper: "assumed admissible");
* `hideal`: for every choice of simulators, the hybrid-model system's forgery is at most the
  forgery of the selective-abort hybrid `gameH` (one run per slot, bad-seed rule `bad`) by a
  hybrid adversary with at most `t` corruption, `q_H` hash and `A_all` launch queries. This is the
  identification of the abstract functionalities with `gameH` (see the module comment); it is not
  a premise the paper states;
* the rest as `Red.cor_depth0` (`h₂`, `hauth`, `hent`, `hp₀`, `hp3`, `hshift`, `hEUF`, `hQ`).

Differences from the paper: those of `MPC.cor_depth0_real` (static corruption only) and of
`Hsel.hsel_le` (keys from the conditioned `kgen` at time 0, any completed run installable,
custody and committees not gated by installation, the run count `hQ` an input). -/
theorem cor_depth0_full {Party : Type} (t : ℕ) (Cr : Finset Party) (hCr : Cr.card ≤ t)
    (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)
    (QK Wadm nrec Rkey : ℕ) (hQ : Q = QK * Wadm * (1 + nrec) * Rkey) [NeZero Q]
    (bad : AM → Bool)
    (AdmK : Finset Party → OracleComp (unifSpec + (IK + AK)) Bool → Prop)
    (AdmS : Finset Party → OracleComp (unifSpec + (IS + AS)) Bool → Prop)
    (AdmSh : Finset Party → OracleComp (unifSpec + ESh) Bool → Prop)
    (πK : Finset Party → MPC.World (IK + AK)) (FK : Finset Party → MPC.World (IK + BK))
    (πS : Finset Party → MPC.World (IS + AS)) (FS : Finset Party → MPC.World (IS + BS))
    (πSh FSh : Finset Party → MPC.World ESh) (εKey εSign εshare : ℝ≥0∞)
    (hKey : MPC.StaticRealizes t AdmK εKey πK FK) (hSign : MPC.StaticRealizes t AdmS εSign πS FS)
    (hShare : ∀ Cr : Finset Party, Cr.card ≤ t → MPC.Close (AdmSh Cr) εshare (πSh Cr) (FSh Cr))
    {Ω : Type} (G : OracleComp (unifSpec + ((IK + AK) + ((IS + AS) + ESh))) Ω)
    (forgedR : Ω → Prop)
    (hAK : ∀ SS : MPC.Sim AS BS, AdmK Cr (MPC.plugR ((MPC.ideal (FS Cr) SS).prod (FSh Cr))
      (MPC.distinguisher forgedR G)))
    (hAS : AdmS Cr (MPC.plugR (FSh Cr) (MPC.plugL (πK Cr) (MPC.distinguisher forgedR G))))
    (hASh : AdmSh Cr (MPC.plugL (πS Cr) (MPC.plugL (πK Cr) (MPC.distinguisher forgedR G))))
    (ε p₀ AdvEUF : ℝ≥0∞) (qH Aall : ℕ)
    (hideal : ∀ (SK : MPC.Sim AK BK) (SS : MPC.Sim AS BS),
      ∃ advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig),
        advH.IsQueryBoundP HQ.isCor t ∧ advH.IsQueryBoundP HQ.isHashAny qH ∧
        advH.IsQueryBoundP HQ.isLaunchAny Aall ∧
        Pr{let z ← (MPC.hybrid3 (FK Cr) SK (FS Cr) SS (FSh Cr)).run G}[forgedR z] ≤
          Pr{let z ← gameH (depth0 P) (mH 0) bad advH}[forged z])
    (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hauth : ∀ T d, T.card ≤ t → P.auth₂ T d = false)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvEUF) :
    Pr{let z ← (MPC.real3 (πK Cr) (πS Cr) (πSh Cr)).run G}[forgedR z] ≤
      (εKey + εSign + εshare) + 6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((QK * Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF :=
  MPC.cor_depth0_real t Cr hCr P QK Wadm nrec Rkey hQ AdmK AdmS AdmSh πK FK πS FS πSh FSh
    εKey εSign εshare hKey hSign hShare G forgedR hAK hAS hASh ε p₀ AdvEUF qH Aall
    (fun SK SS => by
      obtain ⟨advH, hcor, hq, hA, hle⟩ := hideal SK SS
      exact ⟨selAdv bad advH, selAdv_cor bad advH hcor, selAdv_hash bad advH hq,
        selAdv_launch bad advH hA, hle.trans (hsel_le (depth0 P) (mH 0) bad advH)⟩)
    h₂ hauth hent hp₀ hp3 hshift hEUF

end Depth0

section Minority

variable {ιIK ιAK ιBK ιIS ιAS ιBS ιSh : Type}
  {IK : OracleSpec ιIK} {AK : OracleSpec ιAK} {BK : OracleSpec ιBK}
  {IS : OracleSpec ιIS} {AS : OracleSpec ιAS} {BS : OracleSpec ιBS} {ESh : OracleSpec ιSh}
variable {Q : ℕ} {Msg W C Z St AM Tv D₁ V₁ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] {n L : ℕ}

/-- **`thm:minority`(c) (paper.tex) with `hsel` and `ε_MPC` both derived.** A committee of
`n = 2t+1` seats holds the key by coefficientwise degree-`t` Shamir; the coalition `Cr`, of at most
`t` seats, is fixed before the run (static corruption), and the real system runs the key-setup
protocol, the signing protocol and the MPC's key sharing for `Cr` (`real3`). Under H-agree on the
real run, the probability that the coalition outputs a valid signature on a message no honest
member entered is at most
`(ε^Key_MPC + ε^Sign_MPC + ε_share) + 6 (S A_all)(q_H + 1 + S A_all) ε + W_adm (1+n_rec) R_key · Adv`.

Derived here: `ε_MPC` (`MPC.real3_le`, by `MPC.compose_many`) and the selective-abort-to-slot step
(`Hsel.hsel_le`, budgets carried over), in the Shamir committee model at depth 0. Then
`Red.minority_c`.

Named hypotheses: `hKey`, `hSign`, `hShare` (cited realizations, static corruption); `hAK`, `hAS`,
`hASh` (plugged environments admissible); `hagree` (H-agree); `hideal` (the hybrid-model system's
event is at most the forgery of `gameH (depth0 (committee P x t)) (mH 0) bad` by a hybrid
adversary with at most `t` corruption, `q_H` hash and `A_all` launch queries: the identification
of the abstract functionalities with `gameH`, not a premise the paper states); the rest as
`Red.minority_c`.

Differences from the paper: those of `MPC.minority_c_real` (coalition fixed in advance, static
corruption) and of `Hsel.hsel_le` (conditioned keys at time 0, any completed run installable,
custody and committees not gated by installation, the run count `hQ` an input). -/
theorem minority_c_full (t : ℕ) (hn : n = 2 * t + 1) (x : Fin n → F) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0)
    (P : Sys Msg W C Z St AM Tv (Fin L → F) (Fin n) D₁ V₁ (Fin n → Fin L → F)
      (Fin n → Option (Fin L → F)) Opn Sig)
    (Wadm nrec Rkey : ℕ) (hQ : Q = Wadm * (1 + nrec) * Rkey) [NeZero Q] (bad : AM → Bool)
    (Cr : Finset (Fin n)) (hCr : #Cr ≤ t)
    (AdmK : Finset (Fin n) → OracleComp (unifSpec + (IK + AK)) Bool → Prop)
    (AdmS : Finset (Fin n) → OracleComp (unifSpec + (IS + AS)) Bool → Prop)
    (AdmSh : Finset (Fin n) → OracleComp (unifSpec + ESh) Bool → Prop)
    (πK : Finset (Fin n) → MPC.World (IK + AK)) (FK : Finset (Fin n) → MPC.World (IK + BK))
    (πS : Finset (Fin n) → MPC.World (IS + AS)) (FS : Finset (Fin n) → MPC.World (IS + BS))
    (πSh FSh : Finset (Fin n) → MPC.World ESh) (εKey εSign εshare : ℝ≥0∞)
    (hKey : MPC.StaticRealizes t AdmK εKey πK FK) (hSign : MPC.StaticRealizes t AdmS εSign πS FS)
    (hShare : ∀ Cr : Finset (Fin n), #Cr ≤ t → MPC.Close (AdmSh Cr) εshare (πSh Cr) (FSh Cr))
    {Ωr : Type} (G : OracleComp (unifSpec + ((IK + AK) + ((IS + AS) + ESh))) Ωr)
    (valid launched : Ωr → Prop) (entered : Ωr → Fin n → Prop)
    (hagree : ∀ z ∈ support ((MPC.real3 (πK Cr) (πS Cr) (πSh Cr)).run G), launched z →
      ∀ i, entered z i)
    (hAK : ∀ SS : MPC.Sim AS BS, AdmK Cr (MPC.plugR ((MPC.ideal (FS Cr) SS).prod (FSh Cr))
      (MPC.distinguisher (fun z => valid z ∧ ¬ launched z) G)))
    (hAS : AdmS Cr (MPC.plugR (FSh Cr) (MPC.plugL (πK Cr)
      (MPC.distinguisher (fun z => valid z ∧ ¬ launched z) G))))
    (hASh : AdmSh Cr (MPC.plugL (πS Cr) (MPC.plugL (πK Cr)
      (MPC.distinguisher (fun z => valid z ∧ ¬ launched z) G))))
    (ε p₀ AdvEUF : ℝ≥0∞) (qH Aall : ℕ)
    (hideal : ∀ (SK : MPC.Sim AK BK) (SS : MPC.Sim AS BS),
      ∃ advH : OracleComp (hspec Q Msg W C Z AM Tv (Fin L → F) (Fin n) V₁
          (Fin n → Option (Fin L → F)) Opn) (Fin Q × Msg × Sig),
        advH.IsQueryBoundP HQ.isCor t ∧ advH.IsQueryBoundP HQ.isHashAny qH ∧
        advH.IsQueryBoundP HQ.isLaunchAny Aall ∧
        Pr{let z ← (MPC.hybrid3 (FK Cr) SK (FS Cr) SS (FSh Cr)).run G}[valid z ∧ ¬ launched z] ≤
          Pr{let z ← gameH (depth0 (committee P x t)) (mH 0) bad advH}[forged z])
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvEUF) :
    Pr{let z ← (MPC.real3 (πK Cr) (πS Cr) (πSh Cr)).run G}[valid z ∧ ∀ i ∉ Cr, ¬ entered z i] ≤
      (εKey + εSign + εshare) +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF :=
  MPC.minority_c_real t hn x hx h0 P Wadm nrec Rkey hQ Cr hCr AdmK AdmS AdmSh πK FK πS FS πSh FSh
    εKey εSign εshare hKey hSign hShare G valid launched entered hagree hAK hAS hASh ε p₀ AdvEUF
    qH Aall
    (fun SK SS => by
      obtain ⟨advH, hcor, hq, hA, hle⟩ := hideal SK SS
      exact ⟨selAdv bad advH, selAdv_cor bad advH hcor, selAdv_hash bad advH hq,
        selAdv_launch bad advH hA, hle.trans (hsel_le (depth0 (committee P x t)) (mH 0) bad advH)⟩)
    hent hp₀ hp3 hshift hEUF

end Minority

section KeyBiasLink

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

variable (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig) (md : Mode) (bad : AM → Bool)
  (advH : OracleComp (hspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))

/-- The selective-abort hybrid after the keys are drawn: the adversary against `implH`, then the
forgery check under an installed run. -/
def gameHK (keys : Fin Q → Key AM Tv Sec) : ProbComp (Fin Q × Msg × Sig × Bool) := do
  let r ← (simulateQ (implH P md bad keys) advH).run (CSt.init, HSt.init)
  let ok ← checkH P keys r.1 r.2.1
  pure (r.1.1, r.1.2.1, r.1.2.2, r.2.2.installed r.1.1 && ok)

lemma gameH_eq_bind :
    gameH P md bad advH = sampleFun (kgen P) Q >>= gameHK P md bad advH := rfl

/-- The reduction's game with guess `j` (`prop:keybias`'s planting, at time 0): run `j`'s key is
an external challenge key `k* ← kgen`, the other runs' keys are drawn as in `gameH`. -/
def plantH (j : Fin Q) : ProbComp (Fin Q × Msg × Sig × Bool) := do
  let kstar ← kgen P
  let keys ← sampleFun (kgen P) Q
  gameHK P md bad advH (Function.update keys j kstar)

/-- **Planting run `j`'s key in the selective-abort hybrid leaves it distributed as `gameH`**
(`KeyBias.euf_plant_eq` for `gameH`; `Comp.sampleFun_plant`, the time-0 form of
`KeyBias.plant_core`). -/
theorem plantH_eq (j : Fin Q) : plantH P md bad advH j =ᵈ gameH P md bad advH := by
  have h := EvalDistEq.bind_left (sampleFun_plant (kgen P) Q j) (gameHK P md bad advH)
  rw [gameH_eq_bind]
  refine EvalDistEq.trans ?_ h
  simp only [plantH, bind_assoc, pure_bind]
  exact EvalDistEq.rfl

/-- **`KeyBias`'s guessing step applied to `gameH`** (a substitute for, not, an equality or bounded
difference with `KeyBias.realGame`). `KeyBias`'s guess theorems, which `KeyBias.keybias_euf` applies to `KeyBias.realGame`,
applied to `gameH` with run `j`'s key planted as the challenge (`plantH`): for each guess `j`, the
planted game shows a forgery under run `j` exactly as often as `gameH`; under a uniform guess the
forgery is under the guessed run with probability exactly `Pr[forgery in gameH] / Q`; the per-run
probabilities sum to the total; and for any challenge win event implied by a forgery under run
`j`, `Pr[forgery in gameH] ≤ Q · Pr[win]`.

Differences from the paper: as `KeyBias.keybias_euf` (abstract run labels `Fin Q`, any completed
run installable, `hemb` a hypothesis for the challenge win) and `Hsel.hsel_le` (keys from the
conditioned `kgen` at time 0, so with the paper's `d > 0` as `bad` the discards are vacuous and the
challenge key is conditioned, unlike `KeyBias`'s unconditioned `KD`; no lazy ExpandA). This is a
link through the guessing step, not an equality of `gameH` with `KeyBias.realGame`, whose
interfaces differ (stateless `signF` and an ExpandA query there; the batched signer, corruption,
custody and handovers here). -/
theorem keybias_gameH [NeZero Q] :
    (∀ j, Pr{let z ← plantH P md bad advH j}[forged z ∧ z.1 = j] =
      Pr{let z ← gameH P md bad advH}[forged z ∧ z.1 = j]) ∧
    Pr{let w ← KeyBias.guessed (plantH P md bad advH)}[forged w.2 ∧ w.2.1 = w.1] =
      (Q : ℝ≥0∞)⁻¹ * Pr{let z ← gameH P md bad advH}[forged z] ∧
    ∑ j, Pr{let z ← gameH P md bad advH}[forged z ∧ z.1 = j] =
      Pr{let z ← gameH P md bad advH}[forged z] ∧
    ∀ win : Fin Q → Fin Q × Msg × Sig × Bool → Prop,
      (∀ j z, forged z → z.1 = j → win j z) →
      Pr{let z ← gameH P md bad advH}[forged z] ≤
        (Q : ℝ≥0∞) * Pr{let w ← KeyBias.guessed (plantH P md bad advH)}[win w.1 w.2] :=
  ⟨KeyBias.guess_fixed _ _ forged Prod.fst (plantH_eq P md bad advH),
    KeyBias.guess_eq _ _ forged Prod.fst (plantH_eq P md bad advH),
    KeyBias.guess_sum _ forged Prod.fst,
    fun win hemb => KeyBias.guess_adv _ _ forged Prod.fst (plantH_eq P md bad advH) win hemb⟩

end KeyBiasLink

end LeanGames.Hsel
