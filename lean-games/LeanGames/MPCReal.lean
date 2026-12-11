import LeanGames.MPC
import LeanGames.RedMinority
import LeanGames.EpochMain

/-!
# The paper's bounds in the real-protocol world: hybrid-model bound plus `ε_MPC`

`cor:depth0`, `thm:minority`(c) and `thm:comp` (with epochs) were proved in the hybrid model, with
the realization step as a named hypothesis (`hMPC : pReal ≤ pIdeal + ε_MPC`). Here `hMPC` is
derived from `MPC.compose_many`: the real system runs the protocols `π_Key`, `π_Sign` and the MPC's
key sharing `π_share` side by side (`real3`), the hybrid system runs `F_Key^(R_key)` and
`F_Sign^leak` with their simulators and the ideal Shamir sharing (`hybrid3`), and
`ε_MPC = ε^Key_MPC + ε^Sign_MPC + ε_share` (paper.tex `cor:depth0`, sec:comp).

What stays assumed (cited, not proved): that the MPC (MP-SPDZ ATLAS, malicious with abort)
realizes `F_Key^(R_key)` and `F_Sign^leak` with losses `ε^Key_MPC`, `ε^Sign_MPC` (`hKey`, `hSign`)
and that its key sharing, as a coalition sees it, is `ε_share`-close to the ideal one (`hShare`);
these are for static corruption: the corrupt set `C` is fixed before the run and the worlds are
indexed by it (`StaticRealizes`). The selection step `hsel` (`prop:keybias`) is as before, now
stated for the hybrid system and every choice of simulators: the hybrid adversary (the real one
followed by the simulators) is an adversary of the model with the same query bounds, which assumes
that the simulators add no corruption, hash or launch queries beyond the real adversary's. A static
corruption of `C` is a special case of the model's corruption queries (at most `t` of them).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp Finset
open scoped ENNReal

namespace LeanGames.MPC

open LeanGames.Comp LeanGames.Rej LeanGames.Batch LeanGames.Red

section Three

variable {ιIK ιAK ιBK ιIS ιAS ιBS ιSh : Type}
  {IK : OracleSpec ιIK} {AK : OracleSpec ιAK} {BK : OracleSpec ιBK}
  {IS : OracleSpec ιIS} {AS : OracleSpec ιAS} {BS : OracleSpec ιBS} {ESh : OracleSpec ιSh}

/-- The real system of `cor:depth0`: the key-setup protocol, the signing protocol and the MPC's
key sharing, side by side. -/
abbrev real3 (πK : World (IK + AK)) (πS : World (IS + AS)) (πSh : World ESh) :
    World ((IK + AK) + ((IS + AS) + ESh)) :=
  πK.prod (πS.prod πSh)

/-- The hybrid system: `F_Key^(R_key)` and `F_Sign^leak` with simulators `SK`, `SS` attached and
the ideal sharing `FSh`. -/
abbrev hybrid3 (FK : World (IK + BK)) (SK : Sim AK BK) (FS : World (IS + BS)) (SS : Sim AS BS)
    (FSh : World ESh) : World ((IK + AK) + ((IS + AS) + ESh)) :=
  (ideal FK SK).prod ((ideal FS SS).prod FSh)

/-- **`hMPC` from the realizations.** If `π_Key` `ε^Key`-realizes `F_Key`, `π_Sign` `ε^Sign`-realizes
`F_Sign` and the MPC's sharing is `ε_share`-close to the ideal one, each for the environments of
the game with the other slots hosted (`hAK`, `hAS`, `hASh`), then there are simulators with which
every event `p` of the game `G` has real probability at most its hybrid probability plus
`ε^Key + ε^Sign + ε_share`. Three hops of `compose_many`. -/
theorem real3_le {AdmK : OracleComp (unifSpec + (IK + AK)) Bool → Prop}
    {AdmS : OracleComp (unifSpec + (IS + AS)) Bool → Prop}
    {AdmSh : OracleComp (unifSpec + ESh) Bool → Prop} {εKey εSign εshare : ℝ≥0∞}
    {πK : World (IK + AK)} {FK : World (IK + BK)} {πS : World (IS + AS)} {FS : World (IS + BS)}
    {πSh FSh : World ESh}
    (hKey : Realizes AdmK εKey πK FK) (hSign : Realizes AdmS εSign πS FS)
    (hShare : Close AdmSh εshare πSh FSh)
    {Ω : Type} (G : OracleComp (unifSpec + ((IK + AK) + ((IS + AS) + ESh))) Ω) (p : Ω → Prop)
    (hAK : ∀ SS : Sim AS BS, AdmK (plugR ((ideal FS SS).prod FSh) (distinguisher p G)))
    (hAS : AdmS (plugR FSh (plugL πK (distinguisher p G))))
    (hASh : AdmSh (plugL πS (plugL πK (distinguisher p G)))) :
    ∃ (SK : Sim AK BK) (SS : Sim AS BS),
      Pr{let z ← (real3 πK πS πSh).run G}[p z] ≤
        Pr{let z ← (hybrid3 FK SK FS SS FSh).run G}[p z] + (εKey + εSign + εshare) := by
  obtain ⟨SK, hK⟩ := hKey
  obtain ⟨SS, hS⟩ := hSign
  refine ⟨SK, SS, ?_⟩
  let s : Slots ((IK + AK) + ((IS + AS) + ESh)) :=
    .cons πK (ideal FK SK) εKey (.cons πS (ideal FS SS) εSign (.one πSh FSh εshare))
  have hs : s.Good (· = distinguisher p G) := by
    refine ⟨⟨AdmK, hK, ?_⟩, ⟨AdmS, hS, ?_⟩, ?_⟩
    · rintro Z rfl; exact hAK SS
    · rintro Z ⟨Z', rfl, rfl⟩; exact hAS
    · exact hShare.mono (by rintro Z ⟨Z', ⟨Z'', rfl, rfl⟩, rfl⟩; exact hASh) le_rfl
  have h := (compose_many s _ hs).prEvent_le G p rfl
  simpa [s, Slots.real, Slots.ideal, Slots.loss, add_assoc] using h

end Three

section Depth0

variable {ιIK ιAK ιBK ιIS ιAS ιBS ιSh : Type}
  {IK : OracleSpec ιIK} {AK : OracleSpec ιAK} {BK : OracleSpec ιBK}
  {IS : OracleSpec ιIS} {AS : OracleSpec ιAS} {BS : OracleSpec ιBS} {ESh : OracleSpec ιSh}
variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]

/-- **`cor:depth0` in the real-protocol world (`MPC.cor_depth0_real`).** Static corruption of a
set `Cr` of at most `t` parties (`hCr`). The real system runs the key-setup protocol, the signing
protocol and the MPC's key sharing for `Cr` (`real3`). If they realize `F_Key^(R_key)` and
`F_Sign^leak` with losses `ε^Key_MPC`, `ε^Sign_MPC` and the sharing is `ε_share`-close to the ideal
one, for every static corrupt set of at most `t` (`hKey`, `hSign`, `hShare`; cited: ATLAS's
security with abort, not proved here), the game's environments with the other slots hosted being
admissible (`hAK`, `hAS`, `hASh`), and the hybrid system's forgery is a forgery of the model by an
adversary with the same bounds whatever the simulators (`hsel`, `prop:keybias`), then the real
forgery probability is at most
`(ε^Key_MPC + ε^Sign_MPC + ε_share) + ε_sim + Q_K W_adm (1+n_rec) R_key · Adv_ML-DSA`.

Named hypotheses otherwise as `Red.cor_depth0`. Differences from the paper: as `Red.cor_depth0`,
except that `ε_MPC` is now the sum of three realization losses, composed here; `ε_check`,
`ε^Beacon`, `ε^Redeal`, `ε^Reshare` do not arise (no tree, no handover, unsampled committees),
as in the paper. -/
theorem cor_depth0_real {Party : Type} (t : ℕ) (Cr : Finset Party) (hCr : Cr.card ≤ t)
    (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)
    (QK Wadm nrec Rkey : ℕ) (hQ : Q = QK * Wadm * (1 + nrec) * Rkey) [NeZero Q]
    (AdmK : Finset Party → OracleComp (unifSpec + (IK + AK)) Bool → Prop)
    (AdmS : Finset Party → OracleComp (unifSpec + (IS + AS)) Bool → Prop)
    (AdmSh : Finset Party → OracleComp (unifSpec + ESh) Bool → Prop)
    (πK : Finset Party → World (IK + AK)) (FK : Finset Party → World (IK + BK))
    (πS : Finset Party → World (IS + AS)) (FS : Finset Party → World (IS + BS))
    (πSh FSh : Finset Party → World ESh) (εKey εSign εshare : ℝ≥0∞)
    (hKey : StaticRealizes t AdmK εKey πK FK) (hSign : StaticRealizes t AdmS εSign πS FS)
    (hShare : ∀ Cr : Finset Party, Cr.card ≤ t → Close (AdmSh Cr) εshare (πSh Cr) (FSh Cr))
    {Ω : Type} (G : OracleComp (unifSpec + ((IK + AK) + ((IS + AS) + ESh))) Ω)
    (forgedR : Ω → Prop)
    (hAK : ∀ SS : Sim AS BS, AdmK Cr (plugR ((ideal (FS Cr) SS).prod (FSh Cr)) (distinguisher forgedR G)))
    (hAS : AdmS Cr (plugR (FSh Cr) (plugL (πK Cr) (distinguisher forgedR G))))
    (hASh : AdmSh Cr (plugL (πS Cr) (plugL (πK Cr) (distinguisher forgedR G))))
    (ε p₀ AdvEUF : ℝ≥0∞) (qH Aall : ℕ)
    (hsel : ∀ (SK : Sim AK BK) (SS : Sim AS BS),
      ∃ adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig),
        adv.IsQueryBoundP AQ.isCor t ∧ adv.IsQueryBoundP AQ.isHashAny qH ∧
        adv.IsQueryBoundP AQ.isLaunchAny Aall ∧
        Pr{let z ← (hybrid3 (FK Cr) SK (FS Cr) SS (FSh Cr)).run G}[forgedR z] ≤
          Pr{let z ← game (depth0 P) (mH 0) adv}[forged z])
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
    Pr{let z ← (real3 (πK Cr) (πS Cr) (πSh Cr)).run G}[forgedR z] ≤
      (εKey + εSign + εshare) + 6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((QK * Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF := by
  obtain ⟨SK, SS, hMPC⟩ := real3_le (hKey Cr hCr) (hSign Cr hCr) (hShare Cr hCr) G forgedR
    hAK hAS hASh
  obtain ⟨adv, hcor, hq, hA, hle⟩ := hsel SK SS
  exact Red.cor_depth0 P QK Wadm nrec Rkey hQ adv _ _ _ ε p₀ AdvEUF qH Aall t hMPC hle h₂ hauth
    hcor hent hp₀ hp3 hshift hq hA hEUF

end Depth0

section Minority

variable {ιIK ιAK ιBK ιIS ιAS ιBS ιSh : Type}
  {IK : OracleSpec ιIK} {AK : OracleSpec ιAK} {BK : OracleSpec ιBK}
  {IS : OracleSpec ιIS} {AS : OracleSpec ιAS} {BS : OracleSpec ιBS} {ESh : OracleSpec ιSh}
variable {Q : ℕ} {Msg W C Z St AM Tv D₁ V₁ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] {n L : ℕ}

/-- **`thm:minority`(c) in the real-protocol world (`MPC.minority_c_real`).** A committee of
`n = 2t+1` seats holds the key by coefficientwise degree-`t` Shamir. Static corruption: the
coalition `Cr`, of at most `t` seats (`hCr`), is fixed before the run, and the real system runs the
key-setup protocol, the signing protocol and the MPC's key sharing for `Cr` (`real3`). Under
H-agree on the real run (`hagree`), the realization hypotheses `hKey`, `hSign`, `hShare` (cited:
ATLAS's security with abort for every static coalition of at most `t` seats, losses
`ε^Key_MPC`, `ε^Sign_MPC`, `ε_share`; not proved here), admissibility of the game's environments
with the other slots hosted (`hAK`, `hAS`, `hASh`) and `hsel` (`prop:keybias`, for the hybrid
system and every choice of simulators), the probability that the coalition outputs a valid
signature on a message no honest member entered is at most
`(ε^Key_MPC + ε^Sign_MPC + ε_share) + 6 (S A_all)(q_H + 1 + S A_all) ε + W_adm (1+n_rec) R_key · Adv`.

Named hypotheses otherwise as `Red.minority_c`. Differences from the paper: as `Red.minority_c`,
except that `ε_MPC` is composed here from three realization losses, and the coalition is a fixed
set (static corruption) rather than read from the run. -/
theorem minority_c_real (t : ℕ) (hn : n = 2 * t + 1) (x : Fin n → F) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0)
    (P : Sys Msg W C Z St AM Tv (Fin L → F) (Fin n) D₁ V₁ (Fin n → Fin L → F)
      (Fin n → Option (Fin L → F)) Opn Sig)
    (Wadm nrec Rkey : ℕ) (hQ : Q = Wadm * (1 + nrec) * Rkey) [NeZero Q]
    (Cr : Finset (Fin n)) (hCr : #Cr ≤ t)
    (AdmK : Finset (Fin n) → OracleComp (unifSpec + (IK + AK)) Bool → Prop)
    (AdmS : Finset (Fin n) → OracleComp (unifSpec + (IS + AS)) Bool → Prop)
    (AdmSh : Finset (Fin n) → OracleComp (unifSpec + ESh) Bool → Prop)
    (πK : Finset (Fin n) → World (IK + AK)) (FK : Finset (Fin n) → World (IK + BK))
    (πS : Finset (Fin n) → World (IS + AS)) (FS : Finset (Fin n) → World (IS + BS))
    (πSh FSh : Finset (Fin n) → World ESh) (εKey εSign εshare : ℝ≥0∞)
    (hKey : StaticRealizes t AdmK εKey πK FK) (hSign : StaticRealizes t AdmS εSign πS FS)
    (hShare : ∀ Cr : Finset (Fin n), #Cr ≤ t → Close (AdmSh Cr) εshare (πSh Cr) (FSh Cr))
    {Ωr : Type} (G : OracleComp (unifSpec + ((IK + AK) + ((IS + AS) + ESh))) Ωr)
    (valid launched : Ωr → Prop) (entered : Ωr → Fin n → Prop)
    (hagree : ∀ z ∈ support ((real3 (πK Cr) (πS Cr) (πSh Cr)).run G), launched z → ∀ i, entered z i)
    (hAK : ∀ SS : Sim AS BS, AdmK Cr (plugR ((ideal (FS Cr) SS).prod (FSh Cr))
      (distinguisher (fun z => valid z ∧ ¬ launched z) G)))
    (hAS : AdmS Cr (plugR (FSh Cr) (plugL (πK Cr) (distinguisher (fun z => valid z ∧ ¬ launched z) G))))
    (hASh : AdmSh Cr (plugL (πS Cr) (plugL (πK Cr) (distinguisher (fun z => valid z ∧ ¬ launched z) G))))
    (ε p₀ AdvEUF : ℝ≥0∞) (qH Aall : ℕ)
    (hsel : ∀ (SK : Sim AK BK) (SS : Sim AS BS),
      ∃ adv : OracleComp (aspec Q Msg W C Z AM Tv (Fin L → F) (Fin n) V₁
          (Fin n → Option (Fin L → F)) Opn) (Fin Q × Msg × Sig),
        adv.IsQueryBoundP AQ.isCor t ∧ adv.IsQueryBoundP AQ.isHashAny qH ∧
        adv.IsQueryBoundP AQ.isLaunchAny Aall ∧
        Pr{let z ← (hybrid3 (FK Cr) SK (FS Cr) SS (FSh Cr)).run G}[valid z ∧ ¬ launched z] ≤
          Pr{let z ← game (depth0 (committee P x t)) (mH 0) adv}[forged z])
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
    Pr{let z ← (real3 (πK Cr) (πS Cr) (πSh Cr)).run G}[valid z ∧ ∀ i ∉ Cr, ¬ entered z i] ≤
      (εKey + εSign + εshare) +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((Wadm * (1 + nrec) * Rkey : ℕ) : ℝ≥0∞) * AdvEUF := by
  obtain ⟨SK, SS, hMPC⟩ := real3_le (hKey Cr hCr) (hSign Cr hCr) (hShare Cr hCr) G
    (fun z => valid z ∧ ¬ launched z) hAK hAS hASh
  obtain ⟨adv, hcor, hq, hA, hle⟩ := hsel SK SS
  exact Red.minority_c t hn x hx h0 P Wadm nrec Rkey hQ adv _ valid launched entered (fun _ => Cr)
    hagree (fun _ _ => hCr) _ _ ε p₀ AdvEUF qH Aall hMPC hle hcor hent hp₀ hp3 hshift hq hA hEUF

end Minority

section Epochs

open LeanGames.Epoch

variable {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld] {ι : Type} {E : OracleSpec ι}

/-- **`thm:comp` with epochs in the real-protocol world (`MPC.comp_bound_epochs_real`).** The real
system `s.real` has one slot per realized functionality and the hybrid system `s.ideal` the
functionalities with their simulators (for sec:comp's architecture: `F_Key^(R_key)`,
`F_Sign^leak`, the key sharing, the key check's range test, `F_Beacon`, `F_Redeal`, `F_Reshare`,
so that `s.loss = ε_MPC = ε^Key + ε^Sign + ε_share + ε_check + ε^Beacon + ε^Redeal + ε^Reshare`).
If every slot is close to its ideal world (`hs`; cited for the MPC, static corruption), the game's
distinguisher is admissible (`hG`) and the hybrid system's forgery is a forgery of the model by an
adversary satisfying `Epoch.comp_bound_epochs`'s adversary hypotheses (`hsel`), then the real
forgery probability is at most `s.loss` plus the bound of `Epoch.comp_bound_epochs`.

Named hypotheses otherwise as `Epoch.comp_bound_epochs`, whose differences from the paper remain;
in this reading `ε_check` is a slot: the model's key check is sound by `hsound`, and `ε_check` is
the real range test's distance from that check (not checked against the paper's accounting). -/
theorem comp_bound_epochs_real (s : Slots E) (Adm : OracleComp (unifSpec + E) Bool → Prop)
    (hs : s.Good Adm) {Ω : Type} (G : OracleComp (unifSpec + E) Ω) (forgedR : Ω → Prop)
    (hG : Adm (distinguisher forgedR G))
    (X : EpochData) (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)
    {Sol : Type} (isSol : AM → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ AdvMSIS AdvMLDSA : ℝ≥0∞) (qH Aall : ℕ)
    (hsel : ∃ adv : OracleComp (aspec X.nCand Msg W C Z AM Tv Sec Vld V₁ V₂ Opn)
        (Fin X.nCand × Msg × Sig),
      (∀ ℓ < P.LT, Pr{let z ← gameRun (X.sys P) (mH 0) adv}[ℓ ∈ z.2.b1] ≤ Pleak) ∧
      (∀ c < X.LC, Pr{let z ← gameRun (X.sys P) (mH 1) adv}[c ∈ z.2.b2] ≤ pcomm) ∧
      adv.IsQueryBoundP AQ.isHashAny qH ∧ adv.IsQueryBoundP AQ.isLaunchAny Aall ∧
      Pr{let z ← s.ideal.run G}[forgedR z] ≤ Pr{let z ← game (X.sys P) (mH 0) adv}[forged z])
    (h₁ : PerfPriv P.deal₁ P.auth₁ P.see₁) (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hhon : ∀ A s, s ∈ support P.SD → P.kcheck A s 0 = true)
    (hsound : ∀ A s Δ, s ∈ support P.SD → P.kcheck A s Δ = true → Δ ≠ 0 → isSol A (sol Δ) = true)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hMSIS : ∀ B : AM → ProbComp Sol, Pr{let b ← msisExp P isSol B}[b = true] ≤ AdvMSIS)
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvMLDSA) :
    Pr{let z ← s.real.run G}[forgedR z] ≤ s.loss +
      (P.LT * Pleak + ((1 + X.nrec) * X.LE : ℕ) * pcomm +
        ((X.QK * X.Wadm * (1 + X.nrec) * X.Rkey : ℕ) : ℝ≥0∞) * AdvMSIS +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((X.QK * X.Wadm * (1 + X.nrec) * X.Rkey : ℕ) : ℝ≥0∞) * AdvMLDSA) := by
  obtain ⟨adv, hleak, hcomm, hq, hA, hle⟩ := hsel
  have hb := comp_bound_epochs X P adv isSol sol Pleak pcomm ε p₀ AdvMSIS AdvMLDSA qH Aall hleak
    hcomm h₁ h₂ hhon hsound hent hp₀ hp3 hshift hq hA hMSIS hEUF
  rw [add_comm]
  exact ((compose_many s Adm hs).prEvent_le G forgedR hG).trans
    (add_le_add (hle.trans hb) le_rfl)

end Epochs

end LeanGames.MPC
