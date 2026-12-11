import LeanGames.H6Main
import LeanGames.H6MLInst

/-!
# `thm:comp`, `H₆`: SelfTargetMSIS in verification form reduces to the textbook form

**Scope.** The paper's "`d = 0`" (`rem:badseeds`, `hd0`, `cond_le_factor`) is the min-entropy
*defect* of `lem:minent`, not FIPS 204's rounding parameter. The textbook form the paper cites
(`thm:comp`, `H₆`; [KLS18], [Barbosa et al. 2023, Lemma 7]) is on `[A | t₁·2^d | I]` with FIPS
204's `d` general: `t₀` is dropped and verification uses hints. That is the form proved here.

**The textbook SelfTargetMSIS (KLS18, Dilithium's reduction).** Given `(A, t)` (`A ← AD₀`, `t ← TU`)
and a random oracle `H̃ : Msg × R_q^k → C`, find `μ` and `y = (c̃, z, u)` with `z` short
(`shortTB z`), `‖u‖∞ ≤ ζ`, and
`H̃(μ ‖ [A | t₁·2^d | I]·(z, −c, u)) = c̃`, `c = SampleInBall(c̃)`, i.e.
`H̃(μ ‖ Az − c·t₁·2^d + u) = c̃` (`stGame` with `okTB`, `ptTB`, `clTB`, oracle domain `R_q^k`).
With `shortTB z := ‖z‖∞ ≤ ζ` this is KLS18's `‖y‖∞ ≤ ζ` (`‖c‖∞ ≤ ζ` is not tested: it holds when
`sib` is FIPS 204's SampleInBall, `c ∈ B_τ`, which is abstract here), Dilithium's instance taking `ζ = max(γ₁ − β, 2γ₂ + 1)`.

**The verification form (`stVf`, `hop_stmsis`).** `H : Msg × W → C` on `w₁`, and the forgery
`(μ, c̃, z, h)` wins iff `z` is short and `c̃ = H(μ ‖ w₁)`, `w₁ = UseHint(h, Az − c·t₁·2^d)`
coefficient-wise (`wfML`).

* `fwdImpl`, `linkRed`, `stGame_link`: **generic link.** For an injective re-indexing `e` of the
  oracle domain and a per-key output map `enc` with `pt' (enc y) = e (pt y)`, `cl' (enc y) = cl y`
  and `ok y → ok' (enc y)`, the reduction forwarding `H(μ ‖ w)` to `H̃(μ ‖ e w)` and outputting
  `enc y` wins at least as often (no loss).
* `MLPar`, `aztML`, `wfML`, `eML`, `encML`, `ptTB`, `okTB`, `clTB`: the ML-DSA instance:
  `R_q` any commutative ring with a coefficient equivalence `R_q ≃+ (ZMod q)^n`, `q = 2γ₂ m + 1`,
  `A` a `k × l` matrix over `R_q`, `SampleInBall` and `t ↦ t₁` abstract public maps;
  `e(w₁) = 2γ₂·w₁` (injective as `2γ₂ m < q`), `u = (2γ₂ w₁ − r) mod± q`.
* `eML_injective`, `ptTB_encML`: the oracle correspondence and `[A | t₁2^d | I]·(z, −c, u) = 2γ₂ w₁`.
* `okTB_encML`: `‖u‖∞ ≤ 2γ₂ + 1` (`Alg.useHint_close`, the hint lemma).
* `stmsis_link_ml`: **`Pr[stVf B] ≤ Pr[textbook (linkRed B)]`**, no loss.
* `stVf_le_textbook`: `hST` from the textbook bound `hTB`.
* `comp_bound_full_tb`, `comp_bound_full_epochs_tb`: `comp_bound_full(_epochs)` for the ML-DSA
  instance with `Adv_STMSIS` the textbook advantage (`hST` replaced by `hTB`).

The instance is `(A, t)` with `t` whole (`t₀` public, as in the verification-form game and in
[KLS18]'s Dilithium proof, `EUF-CMA^{+t₀}`); the matrix is `[A | t₁(t)·2^d | I]`.
`stmsis_link` (`H6Stmsis`, generic `okT`, `ptT`, `clT`, which cannot be proved without a link
between them and `Wf`) is unchanged and keeps `hlink`; `stmsis_link_ml` is the proved instance, and
`comp_bound_full(_epochs)` (which take the verification-form `hST`, never `hlink`) are unchanged.

Remaining abstractions: `R_q`'s multiplication is any `CommRing` (not instantiated to
`ℤ_q[X]/(X^256 + 1)`); `SampleInBall`, `Power2Round`'s `t₁` and `w1Encode` are abstract (the oracle
is on `(μ, w₁)`, `w1Encode` taken injective); the hypotheses `0 < γ₂`, `3 ≤ m`, `2γ₂ + 1 ≤ ζ`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

/-! ## The generic link: re-indexing the oracle -/

section Link

variable {Msg W V C AM Tv : Type} [DecidableEq Msg] [DecidableEq W] [DecidableEq V]
  [SampleableType C] [DecidableEq C]

/-- **The reduction's forwarding.** Coins go to the challenger's coins, `H(μ ‖ w)` to the
challenger's `H̃(μ ‖ e w)`. -/
def fwdImpl (e : W → V) : QueryImpl (hspec Msg W C) (OracleComp (hspec Msg V C)) := fun t =>
  match t with
  | .coin n => liftM (OracleSpec.query (spec := hspec Msg V C) (.coin n))
  | .hash μ w => hq μ (e w)

/-- **The link reduction.** It runs `B` with `fwdImpl e` and outputs `(μ, enc (A, t) y)`. -/
def linkRed {Y Y' : Type} (e : W → V) (enc : AM × Tv → Y → Y')
    (B : AM × Tv → OracleComp (hspec Msg W C) (Msg × Y)) (pk : AM × Tv) :
    OracleComp (hspec Msg V C) (Msg × Y') :=
  (fun r => (r.1, enc pk r.2)) <$> simulateQ (fwdImpl (C := C) e) (B pk)

/-- The challenger's table read through `e`. -/
def projT (e : W → V) (h : Msg → V → Option C) : Msg → W → Option C := fun μ w => h μ (e w)

lemma projT_upd (e : W → V) (he : Function.Injective e) (h : Msg → V → Option C) (μ : Msg)
    (w : W) (c : C) : projT e (upd h μ (e w) c) = upd (projT e h) μ w c := by
  funext μ' w'
  simp only [projT, upd, he.eq_iff]

/-- One step: forwarding then the challenger's oracle, read through `e`, is the oracle on `W`. -/
lemma link_step (e : W → V) (he : Function.Injective e) (t : HIdx Msg W)
    (s : Msg → V → Option C) :
    Prod.map id (projT e) <$> ((roImpl (M := Msg) (W := V) (C := C) ∘ₛ fwdImpl e) t).run s =
      (roImpl t).run (projT e s) := by
  rw [QueryImpl.apply_compose]
  cases t with
  | coin n =>
    simp only [fwdImpl]
    erw [run_hquery]
    simp only [roImpl, StateT.run_mk, Functor.map_map]
    rfl
  | hash μ w =>
    simp only [fwdImpl]
    erw [run_hq (M := Msg) (W := V) (C := C)]
    simp only [roImpl, StateT.run_mk]
    have hrc : realChal (projT e s) μ w = realChal s μ (e w) := rfl
    rw [hrc]
    show (Prod.map id (projT e) <$> (realChal s μ (e w) >>= fun c => pure (c, upd s μ (e w) c)) :
        ProbComp (C × (Msg → W → Option C))) =
      realChal s μ (e w) >>= fun c => pure (c, upd (projT e s) μ w c)
    rw [map_bind]
    refine bind_congr fun c => ?_
    simp only [map_pure, Prod.map, id]
    rw [projT_upd e he]

/-- **The generic link (no loss).** If `enc` maps every output `y` of the first game to one of the
second with `pt' (enc y) = e (pt y)`, `cl' (enc y) = cl y` and `ok y → ok' (enc y)`, `e` injective,
then the reduction `linkRed e enc B` wins the second game at least as often as `B` wins the first. -/
theorem stGame_link {Y Y' : Type} (AD₀ : ProbComp AM) (TU : ProbComp Tv)
    (ok : Y → Bool) (pt : AM × Tv → Y → W) (cl : Y → C)
    (ok' : Y' → Bool) (pt' : AM × Tv → Y' → V) (cl' : Y' → C)
    (e : W → V) (he : Function.Injective e) (enc : AM × Tv → Y → Y')
    (hok : ∀ pk y, ok y = true → ok' (enc pk y) = true)
    (hpt : ∀ pk y, pt' pk (enc pk y) = e (pt pk y))
    (hcl : ∀ pk y, cl' (enc pk y) = cl y)
    (B : AM × Tv → OracleComp (hspec Msg W C) (Msg × Y)) :
    Pr{let b ← stGame AD₀ TU ok pt cl B}[b = true] ≤
      Pr{let b ← stGame AD₀ TU ok' pt' cl' (linkRed e enc B)}[b = true] := by
  unfold stGame
  refine prEvent_bind_mono _ _ _ _ _ fun A => prEvent_bind_mono _ _ _ _ _ fun t => ?_
  set R := (simulateQ (roImpl (M := Msg) (W := V) (C := C) ∘ₛ fwdImpl e) (B (A, t))).run
    (fun _ _ => none) with hR
  have h1 : (simulateQ roImpl (B (A, t))).run (fun _ _ => none) = Prod.map id (projT e) <$> R :=
    (map_run_simulateQ_eq_of_query_map_eq _ _ (projT e) (link_step e he) (B (A, t))
      (fun _ _ => none)).symm
  have h2 : (simulateQ roImpl (linkRed e enc B (A, t))).run (fun _ _ => none) =
      (fun q => ((q.1.1, enc (A, t) q.1.2), q.2)) <$> R := by
    rw [linkRed, simulateQ_map, StateT.run_map, hR, QueryImpl.simulateQ_compose]
  rw [h1, h2, bind_map_left, bind_map_left]
  refine prEvent_bind_mono _ _ _ _ _ fun q => ?_
  obtain ⟨⟨μ, y⟩, s⟩ := q
  simp only [Prod.map, id, hpt, hcl]
  have hrc : realChal (projT e s) μ (pt (A, t) y) = realChal s μ (e (pt (A, t) y)) := rfl
  rw [hrc]
  refine prEvent_bind_mono _ _ _ _ _ fun c => ?_
  cases hy : ok y
  · simp
  · simp [hok _ _ hy]

end Link

/-! ## The ML-DSA instance: the link proved -/

section ML

variable {Msg Rq C : Type} [DecidableEq Msg] [CommRing Rq] [DecidableEq Rq] [SampleableType C]
  [DecidableEq C] {n k l g m : ℕ} (X : MLPar Rq C n g m)

/-- **`stmsis_link` without `hlink` (`thm:comp`, `H₆`; [KLS18], [Barbosa et al. 2023, Lemma 7]).**
For ML-DSA's verification point `w₁ = UseHint(h, Az − c·t₁·2^d)` (`wfML`, FIPS 204's `d` general),
every adversary `B` of SelfTargetMSIS in verification form yields the reduction
`B' = linkRed eML encML B`, which forwards `H(μ ‖ w₁)` to the textbook oracle `H̃(μ ‖ 2γ₂ w₁)` and
outputs `(μ, c̃, z, u)`, `u = (2γ₂ w₁ − (Az − c·t₁·2^d)) mod± q`, winning the textbook
SelfTargetMSIS on `[A | t₁·2^d | I]` (`z` short by `shortTB`, `‖u‖∞ ≤ ζ`) at least as often:
`Pr[stVf B] ≤ Pr[textbook B']`, no loss. Hypotheses: `0 < γ₂`, `3 ≤ m`, `2γ₂ + 1 ≤ ζ`,
`short → shortTB`. -/
theorem stmsis_link_ml (hg : 0 < g) (hm : 3 ≤ m)
    (AD₀ : ProbComp (Matrix (Fin k) (Fin l) Rq)) (TU : ProbComp (Fin k → Rq))
    {short shortTB : (Fin l → Rq) → Bool} (hsh : ∀ z, short z = true → shortTB z = true)
    (ζ : ℤ) (hζ : 2 * (g : ℤ) + 1 ≤ ζ)
    (B : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
      OracleComp (hspec Msg (Fin k → Fin n → ZMod m) C)
        (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → Bool)))) :
    Pr{let b ← stVf AD₀ TU short (wfML X) B}[b = true] ≤
      Pr{let b ← (stGame AD₀ TU (okTB shortTB ζ) (ptTB X) clTB
        (linkRed (eML X) (encML X) B))}[b = true] := by
  have : NeZero m := ⟨by omega⟩
  exact stGame_link AD₀ TU _ _ _ _ _ _ (eML X) (eML_injective X hg) (encML X)
    (fun pk y hy => okTB_encML X hg hm hsh ζ hζ pk y hy) (fun pk y => ptTB_encML X pk y)
    (fun _ _ => rfl) B

/-- **`Adv_STMSIS` in verification form from the textbook advantage.** If every adversary of the
textbook SelfTargetMSIS on `[A | t₁·2^d | I]` wins with probability at most `Adv_STMSIS`, so does
every adversary of the verification form for ML-DSA's `wfML` (the `hST` of `comp_bound_full`). -/
theorem stVf_le_textbook (hg : 0 < g) (hm : 3 ≤ m)
    (AD₀ : ProbComp (Matrix (Fin k) (Fin l) Rq)) (TU : ProbComp (Fin k → Rq))
    {short shortTB : (Fin l → Rq) → Bool} (hsh : ∀ z, short z = true → shortTB z = true)
    (ζ : ℤ) (hζ : 2 * (g : ℤ) + 1 ≤ ζ) (AdvSTMSIS : ℝ≥0∞)
    (hTB : ∀ B' : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
        OracleComp (hspec Msg (Fin k → Rq) C) (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → ℤ))),
      Pr{let b ← stGame AD₀ TU (okTB shortTB ζ) (ptTB X) clTB B'}[b = true] ≤ AdvSTMSIS)
    (B : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
      OracleComp (hspec Msg (Fin k → Fin n → ZMod m) C)
        (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → Bool)))) :
    Pr{let b ← stVf AD₀ TU short (wfML X) B}[b = true] ≤ AdvSTMSIS :=
  (stmsis_link_ml X hg hm AD₀ TU hsh ζ hζ B).trans (hTB _)

end ML

section MLComp

variable {Q : ℕ} {Msg C Z St Rq Sec Vld D₁ V₁ D₂ V₂ Opn : Type} {n k l g m : ℕ}
  {short : (Fin l → Rq) → Bool}
  [DecidableEq Msg] [CommRing Rq] [DecidableEq Rq] [SampleableType C] [DecidableEq C]
  [Zero Sec] [Add Sec] [DecidableEq Sec] [DecidableEq Vld]
  (X : MLPar Rq C n g m)
  (P : Sys Msg (Fin k → Fin n → ZMod m) C Z St (Matrix (Fin k) (Fin l) Rq) (Fin k → Rq) Sec Vld
    D₁ V₁ D₂ V₂ Opn (MLSig C (Fin l → Rq) (Fin k → Fin n → Bool) short))

/-- **`thm:comp`, `eq:comp`, with `H₆` reduced to MLWE and the textbook SelfTargetMSIS.**
`comp_bound_full` for ML-DSA's verification point (`hver : P.verPt = mlVerPt (wfML X)`), with
`Adv_STMSIS` the advantage against the textbook SelfTargetMSIS on `[A | t₁·2^d | I]` (`hTB`; FIPS
204's `d` general) in place of the verification-form `hST`, which `stVf_le_textbook` derives.

Named hypotheses: those of `comp_bound_full` except `hST`; `hTB` (the definition of the textbook
`Adv_STMSIS` as a bound over all adversaries). Differences from the paper: as `comp_bound_full`,
except that `W` is `w₁ ∈ (ZMod m)^{k×n}` and the verification point is FIPS 204's `UseHint`;
`R_q` is any commutative ring with coefficients in `ZMod q`; `SampleInBall`, `t₁` and `w1Encode`
are abstract; `0 < γ₂`, `3 ≤ m`, `2γ₂ + 1 ≤ ζ`, `short → shortTB`. -/
theorem comp_bound_full_tb [NeZero Q]
    (adv : OracleComp (aspec Q Msg (Fin k → Fin n → ZMod m) C Z (Matrix (Fin k) (Fin l) Rq)
      (Fin k → Rq) Sec Vld V₁ V₂ Opn)
      (Fin Q × Msg × MLSig C (Fin l → Rq) (Fin k → Fin n → Bool) short))
    {Sol : Type} (isSol : Matrix (Fin k) (Fin l) Rq → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ AdvMSIS AdvMLWE AdvSTMSIS : ℝ≥0∞) (qH Aall : ℕ)
    (hleak : ∀ ℓ < P.LT, Pr{let z ← gameRun P (mH 0) adv}[ℓ ∈ z.2.b1] ≤ Pleak)
    (hcomm : ∀ c < P.LC, Pr{let z ← gameRun P (mH 1) adv}[c ∈ z.2.b2] ≤ pcomm)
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
    (hq : adv.IsQueryBoundP AQ.isHashAny qH) (hA : adv.IsQueryBoundP AQ.isLaunchAny Aall)
    (hver : P.verPt = mlVerPt (wfML X))
    (AD₀ : ProbComp (Matrix (Fin k) (Fin l) Rq)) (good : Matrix (Fin k) (Fin l) Rq → Prop)
    [DecidablePred good] (hc : IsCond P.AD AD₀ good)
    (hd0 : Pr{let A ← AD₀}[¬ good A] ≤ (2 : ℝ≥0∞) ^ (-37.99 : ℝ)) (TU : ProbComp (Fin k → Rq))
    (hMSIS : ∀ B : Matrix (Fin k) (Fin l) Rq → ProbComp Sol,
      Pr{let b ← msisExp (withAD P AD₀) isSol B}[b = true] ≤ AdvMSIS)
    (hMLWE : ∀ D : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) → ProbComp Bool,
      mlweAdv AD₀ P.SD P.tOf TU D ≤ AdvMLWE)
    (hg : 0 < g) (hm : 3 ≤ m) {shortTB : (Fin l → Rq) → Bool}
    (hsh : ∀ z, short z = true → shortTB z = true) (ζ : ℤ) (hζ : 2 * (g : ℤ) + 1 ≤ ζ)
    (hTB : ∀ B' : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
        OracleComp (hspec Msg (Fin k → Rq) C) (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → ℤ))),
      Pr{let b ← stGame AD₀ TU (okTB shortTB ζ) (ptTB X) clTB B'}[b = true] ≤ AdvSTMSIS) :
    Pr{let z ← game P (mH 0) adv}[forged z] ≤
      P.LT * Pleak + P.LC * pcomm +
        (Q : ℝ≥0∞) * ((1 - (2 : ℝ≥0∞) ^ (-37.99 : ℝ))⁻¹ * AdvMSIS) +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        (Q : ℝ≥0∞) * ((1 - (2 : ℝ≥0∞) ^ (-37.99 : ℝ))⁻¹ * (AdvMLWE + AdvSTMSIS)) :=
  comp_bound_full P adv isSol sol Pleak pcomm ε p₀ AdvMSIS AdvMLWE AdvSTMSIS qH Aall hleak hcomm
    h₁ h₂ hhon hsound hent hp₀ hp3 hshift hq hA (wfML X) hver AD₀ good hc hd0 TU hMSIS hMLWE
    (stVf_le_textbook X hg hm AD₀ TU hsh ζ hζ AdvSTMSIS hTB)

/-- **`thm:comp` with epochs, `H₆` reduced to MLWE and the textbook SelfTargetMSIS.**
`comp_bound_full_epochs` with `hST` replaced by the textbook bound `hTB` (`stVf_le_textbook`).
Named hypotheses and differences from the paper: as `comp_bound_full_epochs` and
`comp_bound_full_tb`. -/
theorem comp_bound_full_epochs_tb (Xe : Epoch.EpochData)
    (adv : OracleComp (aspec Xe.nCand Msg (Fin k → Fin n → ZMod m) C Z (Matrix (Fin k) (Fin l) Rq)
      (Fin k → Rq) Sec Vld V₁ V₂ Opn)
      (Fin Xe.nCand × Msg × MLSig C (Fin l → Rq) (Fin k → Fin n → Bool) short))
    {Sol : Type} (isSol : Matrix (Fin k) (Fin l) Rq → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ AdvMSIS AdvMLWE AdvSTMSIS : ℝ≥0∞) (qH Aall : ℕ)
    (hleak : ∀ ℓ < P.LT, Pr{let z ← gameRun (Xe.sys P) (mH 0) adv}[ℓ ∈ z.2.b1] ≤ Pleak)
    (hcomm : ∀ c < Xe.LC, Pr{let z ← gameRun (Xe.sys P) (mH 1) adv}[c ∈ z.2.b2] ≤ pcomm)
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
    (hq : adv.IsQueryBoundP AQ.isHashAny qH) (hA : adv.IsQueryBoundP AQ.isLaunchAny Aall)
    (hver : P.verPt = mlVerPt (wfML X))
    (AD₀ : ProbComp (Matrix (Fin k) (Fin l) Rq)) (good : Matrix (Fin k) (Fin l) Rq → Prop)
    [DecidablePred good] (hc : IsCond P.AD AD₀ good)
    (hd0 : Pr{let A ← AD₀}[¬ good A] ≤ (2 : ℝ≥0∞) ^ (-37.99 : ℝ)) (TU : ProbComp (Fin k → Rq))
    (hMSIS : ∀ B : Matrix (Fin k) (Fin l) Rq → ProbComp Sol,
      Pr{let b ← msisExp (withAD P AD₀) isSol B}[b = true] ≤ AdvMSIS)
    (hMLWE : ∀ D : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) → ProbComp Bool,
      mlweAdv AD₀ P.SD P.tOf TU D ≤ AdvMLWE)
    (hg : 0 < g) (hm : 3 ≤ m) {shortTB : (Fin l → Rq) → Bool}
    (hsh : ∀ z, short z = true → shortTB z = true) (ζ : ℤ) (hζ : 2 * (g : ℤ) + 1 ≤ ζ)
    (hTB : ∀ B' : Matrix (Fin k) (Fin l) Rq × (Fin k → Rq) →
        OracleComp (hspec Msg (Fin k → Rq) C) (Msg × (C × (Fin l → Rq) × (Fin k → Fin n → ℤ))),
      Pr{let b ← stGame AD₀ TU (okTB shortTB ζ) (ptTB X) clTB B'}[b = true] ≤ AdvSTMSIS) :
    Pr{let z ← game (Xe.sys P) (mH 0) adv}[forged z] ≤
      P.LT * Pleak + ((1 + Xe.nrec) * Xe.LE : ℕ) * pcomm +
        ((Xe.QK * Xe.Wadm * (1 + Xe.nrec) * Xe.Rkey : ℕ) : ℝ≥0∞) *
          ((1 - (2 : ℝ≥0∞) ^ (-37.99 : ℝ))⁻¹ * AdvMSIS) +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ((Xe.QK * Xe.Wadm * (1 + Xe.nrec) * Xe.Rkey : ℕ) : ℝ≥0∞) *
          ((1 - (2 : ℝ≥0∞) ^ (-37.99 : ℝ))⁻¹ * (AdvMLWE + AdvSTMSIS)) :=
  comp_bound_full_epochs P Xe adv isSol sol Pleak pcomm ε p₀ AdvMSIS AdvMLWE AdvSTMSIS qH Aall
    hleak hcomm h₁ h₂ hhon hsound hent hp₀ hp3 hshift hq hA (wfML X) hver AD₀ good hc hd0 TU
    hMSIS hMLWE (stVf_le_textbook X hg hm AD₀ TU hsh ζ hζ AdvSTMSIS hTB)

end MLComp

end LeanGames.Comp
