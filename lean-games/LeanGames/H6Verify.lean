import LeanGames.H6Cond

/-!
# `thm:comp`, `H₆`: ML-DSA-shaped verification, verification by query, and the MLWE step

* `MLSig`, `mlVerPt`: signatures `(c̃, z, h)` with `z` short, and the verification point
  `w' = W(A, t, c̃, z, h)` for an abstract public `W` (standing for
  `UseHint(h, Az − c·t₁·2^d)`); verification accepts iff `z` is short and `c̃ = H(μ ‖ w')`.
* `simEuf_reads_pk`: `simEuf` reads the key only through `(A, t)`.
* `eufQAt`, `lookup_le_query`: `simEuf`'s table lookup replaced by a query of the oracle at the
  recomputed point (a lookup win is a query win on the same run).
* `mlweReal`, `mlweUnif`, `mlweAdv`; `hop_mlwe`: `|Pr_real[forge] − Pr_unif[forge]| ≤ Adv_MLWE(B)`
  where `B` runs the game on its challenge `(A, t)`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch

/-! ## ML-DSA-shaped verification -/

/-- **ML-DSA signatures** `(c̃, z, h)`, `z` short (`short z = true`). The shortness test of
verification is carried by the type: a signature of this type passes it. -/
abbrev MLSig (C Zv Hn : Type) (short : Zv → Bool) := C × {z : Zv // short z = true} × Hn

/-- **The ML-DSA verification point.** For `σ = (c̃, z, h)` the point is `W(A, t, c̃, z, h)` and the
claimed value `c̃`; `W` is abstract and public (it stands for `UseHint(h, Az − c·t₁·2^d)` with
`c = SampleInBall(c̃)`). It does not depend on `μ`. -/
def mlVerPt {AM Tv C W Zv Hn Msg : Type} {short : Zv → Bool} (Wf : AM × Tv → C → Zv → Hn → W)
    (pk : AM × Tv) (_m : Msg) (σ : MLSig C Zv Hn short) : W × C :=
  (Wf pk σ.1 σ.2.1.val σ.2.2, σ.1)

/-- **ML-DSA verification against an oracle `H`:** `z` short and `c̃ = H(μ ‖ W(A, t, c̃, z, h))`. -/
def mlVf {AM Tv C W Zv Hn Msg : Type} [DecidableEq C] (short : Zv → Bool)
    (Wf : AM × Tv → C → Zv → Hn → W) (H : Msg → W → C) (pk : AM × Tv) (μ : Msg)
    (σ : C × Zv × Hn) : Bool :=
  short σ.2.1 && decide (σ.1 = H μ (Wf pk σ.1 σ.2.1 σ.2.2))

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-! ## The game reads `(A, t)` only -/

/-- Public keys `(A, t = tOf A s)` with `A ← AD`, `s ← SD`. -/
def pkReal (AD : ProbComp AM) : ProbComp (AM × Tv) := do
  let A ← AD
  let s ← P.SD
  pure (A, P.tOf A s)

/-- Public keys `(A, t)` with `A ← AD` and `t ← TU` (uniform). -/
def pkUnif (AD : ProbComp AM) (TU : ProbComp Tv) : ProbComp (AM × Tv) := do
  let A ← AD
  let t ← TU
  pure (A, t)

/-- `simEuf` on a fixed public key (table lookup). -/
def eufAt (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) (pk : AM × Tv) :
    ProbComp Bool := do
  let r ← (simulateQ (simOf P pk) (B pk)).run rInit
  pure (decide (r.2.ctr r.1.1 = 0) &&
    decide (r.2.cache r.1.1 (P.verPt pk r.1.1 r.1.2).1 = some (P.verPt pk r.1.1 r.1.2).2))

/-- **`simEuf` reads only `(A, t)` (`thm:comp`, `H₆`: "the adversary's view is now computed from
`(A, t)` and its coins").** The game is a draw of the public key followed by a computation on the
public key alone; the secret `(s₁, s₂)` enters only through `t`. -/
theorem simEuf_reads_pk (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) :
    simEuf P B = pkReal P P.AD >>= eufAt P B := by
  simp only [simEuf, kgen, pkReal, eufAt, bind_assoc, pure_bind]

/-! ## Verification by query -/

/-- **`simEuf` with verification by query.** As `eufAt`, but the oracle is queried at the
recomputed point `w'` on the simulator's oracle (`realChal`, the answer of its hash query: the
set value, or a fresh uniform one if never set), and the forgery wins iff its message has no
charged attempt and the answer is `c̃`. -/
def eufQAt (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) (pk : AM × Tv) :
    ProbComp Bool := do
  let r ← (simulateQ (simOf P pk) (B pk)).run rInit
  let c ← realChal r.2.cache r.1.1 (P.verPt pk r.1.1 r.1.2).1
  pure (decide (r.2.ctr r.1.1 = 0) && decide (c = (P.verPt pk r.1.1 r.1.2).2))

/-- **Lookup against query (`thm:comp`, `H₆`).** `simEuf`'s table lookup wins only when the oracle,
queried at the recomputed point on the same run, answers `c̃`: on a set point the query returns
the set value; at a point never set the lookup loses. -/
theorem lookup_le_query (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig))
    (pk : AM × Tv) :
    Pr{let b ← eufAt P B pk}[b = true] ≤ Pr{let b ← eufQAt P B pk}[b = true] := by
  unfold eufAt eufQAt
  refine prEvent_bind_mono _ _ _ _ _ fun r => ?_
  by_cases h : r.2.ctr r.1.1 = 0 ∧
      r.2.cache r.1.1 (P.verPt pk r.1.1 r.1.2).1 = some (P.verPt pk r.1.1 r.1.2).2
  · simp [realChal, h.2, h.1]
  · have : (decide (r.2.ctr r.1.1 = 0) && decide (r.2.cache r.1.1 (P.verPt pk r.1.1 r.1.2).1 =
        some (P.verPt pk r.1.1 r.1.2).2)) = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using h
    simp [this]

/-! ## MLWE -/

section MLWE

variable (AD₀ : ProbComp AM) (SD : ProbComp Sec) (tOf : AM → Sec → Tv) (TU : ProbComp Tv)

/-- The MLWE experiment, real side: `A ← AD₀`, `(s₁, s₂) ← SD`, the distinguisher gets
`(A, t = A s₁ + s₂)`. -/
def mlweReal (D : AM × Tv → ProbComp Bool) : ProbComp Bool := do
  let A ← AD₀
  let s ← SD
  D (A, tOf A s)

/-- The MLWE experiment, uniform side: `A ← AD₀`, `t ← TU`. -/
def mlweUnif (D : AM × Tv → ProbComp Bool) : ProbComp Bool := do
  let A ← AD₀
  let t ← TU
  D (A, t)

/-- **`Adv_MLWE(D)`** `= |Pr[D(A, As₁+s₂) = 1] − Pr[D(A, t) = 1]|`, written in `ℝ≥0∞` as the larger
of the two truncated differences. -/
noncomputable def mlweAdv (D : AM × Tv → ProbComp Bool) : ℝ≥0∞ :=
  max (Pr{let b ← mlweReal AD₀ SD tOf D}[b = true] - Pr{let b ← mlweUnif AD₀ TU D}[b = true])
    (Pr{let b ← mlweUnif AD₀ TU D}[b = true] - Pr{let b ← mlweReal AD₀ SD tOf D}[b = true])

end MLWE

/-- **`G_real`**: the `H₆` game (verification by query) with the key drawn by the key sampler
`kgen` of the system with `A ← AD₀`. -/
def gReal (AD₀ : ProbComp AM) (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) :
    ProbComp Bool := do
  let key ← kgen (withAD P AD₀)
  eufQAt P B key.1

/-- **`G_unif`**: the same game with `t` uniform. -/
def gUnif (AD₀ : ProbComp AM) (TU : ProbComp Tv)
    (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) : ProbComp Bool :=
  pkUnif AD₀ TU >>= eufQAt P B

/-- `G_real` reads the key only through `(A, t)`: it is the MLWE real side run by the
distinguisher `eufQAt B`, which runs the game on its challenge. -/
theorem gReal_eq (AD₀ : ProbComp AM) (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) :
    gReal P AD₀ B = mlweReal AD₀ P.SD P.tOf (eufQAt P B) := by
  simp only [gReal, kgen, withAD, mlweReal, bind_assoc, pure_bind]

theorem gUnif_eq (AD₀ : ProbComp AM) (TU : ProbComp Tv)
    (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) :
    gUnif P AD₀ TU B = mlweUnif AD₀ TU (eufQAt P B) := by
  simp only [gUnif, pkUnif, mlweUnif, bind_assoc, pure_bind]

/-- **The MLWE step of `H₆` (`thm:comp`; [KLS18], [Barbosa et al. 2023, Lemma 7]).**
`|Pr_{G_real}[forge] − Pr_{G_unif}[forge]| ≤ Adv_MLWE(B)` for the distinguisher `B = eufQAt B_euf`
that runs the game on its challenge `(A, t)`; the game reads only `(A, t)` (`gReal_eq`). The
absolute difference is in `ℝ≥0∞` (larger truncated difference).

Differences from the paper: none beyond the model's; `A` is drawn from `AD₀`, the unconditioned
ExpandA (the conditioning on `d = 0` is removed first, `cond_le_factor`). -/
theorem hop_mlwe (AD₀ : ProbComp AM) (TU : ProbComp Tv)
    (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) :
    max (Pr{let b ← gReal P AD₀ B}[b = true] - Pr{let b ← gUnif P AD₀ TU B}[b = true])
        (Pr{let b ← gUnif P AD₀ TU B}[b = true] - Pr{let b ← gReal P AD₀ B}[b = true]) ≤
      mlweAdv AD₀ P.SD P.tOf TU (eufQAt P B) := by
  rw [gReal_eq, gUnif_eq]
  rfl

/-- `Pr_{G_real}[forge] ≤ Pr_{G_unif}[forge] + Adv_MLWE(B)`. -/
theorem real_le_unif (AD₀ : ProbComp AM) (TU : ProbComp Tv)
    (B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig)) :
    Pr{let b ← gReal P AD₀ B}[b = true] ≤
      Pr{let b ← gUnif P AD₀ TU B}[b = true] + mlweAdv AD₀ P.SD P.tOf TU (eufQAt P B) :=
  le_add_tsub.trans (add_le_add le_rfl ((le_max_left _ _).trans (hop_mlwe P AD₀ TU B)))

end LeanGames.Comp
