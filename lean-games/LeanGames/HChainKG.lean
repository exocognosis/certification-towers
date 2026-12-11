import LeanGames.HChainMain

/-!
# `thm:hidden(b)` with independently drawn keys

`thm_hidden_b` assumes `hKG`: resampling one validator's key pair from `kg` leaves the key-vector
distribution `KG` unchanged. `KGprod kg` draws every validator's key pair independently with `kg`
(a fold over `Finset.univ.toList`), and `KGprod_hKG` proves `hKG` for it, so `thm_hidden_b_prod`
is `thm_hidden_b` with that hypothesis discharged.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

variable {U PK SK : Type} [DecidableEq U]

/-- Draw a fresh key pair with `kg` for each validator of `l`, on top of a base vector from `B`
(later entries of `l` are drawn first; a validator listed twice keeps its outermost draw). -/
def KGfold (kg : ProbComp (PK × SK)) (B : ProbComp (U → PK × SK)) :
    List U → ProbComp (U → PK × SK)
  | [] => B
  | u :: l => do
      let kv ← kg
      let K ← KGfold kg B l
      pure (Function.update K u kv)

/-- **Independent key generation.** Each validator's key pair is a fresh, independent draw of
`kg`. The base vector `fun _ => kv₀` is only a placeholder: every coordinate is overwritten by its
own draw, since `Finset.univ.toList` lists every validator. (`KGprod_hKG` is the independence
certificate: a vector with one shared key, `(fun kv _ => kv) <$> kg`, fails it whenever `kg` is
not deterministic.) -/
noncomputable def KGprod [Fintype U] (kg : ProbComp (PK × SK)) : ProbComp (U → PK × SK) :=
  KGfold kg ((fun kv _ => kv) <$> kg) (Finset.univ : Finset U).toList

/-- Resampling a listed validator's key pair from `kg` leaves `KGfold` unchanged. -/
lemma KGfold_resample (kg : ProbComp (PK × SK)) (B : ProbComp (U → PK × SK)) :
    ∀ (l : List U) (v : U), v ∈ l →
      (do let kv ← kg; let K ← KGfold kg B l; pure (Function.update K v kv)) =ᵈ KGfold kg B l
  | [], _, h => absurd h List.not_mem_nil
  | u :: l, v, hv => by
    by_cases hvu : v = u
    · subst hvu
      simp only [KGfold, bind_assoc, pure_bind, Function.update_idem]
      exact EvalDistEq.bind_right _ fun kv => EvalDistEq.bind_const _ _
    · have hl : v ∈ l := (List.mem_cons.1 hv).resolve_left hvu
      have ih := KGfold_resample kg B l v hl
      simp only [KGfold, bind_assoc, pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun kv' => ?_)
      have e := ih.bind_left (fun K' => pure (Function.update K' u kv'))
      simp only [bind_assoc, pure_bind] at e
      simpa only [Function.update_comm hvu] using e

/-- **`hKG` holds for `KGprod`**: resampling any validator's key pair from `kg` leaves the
independent key vector's distribution unchanged. -/
theorem KGprod_hKG [Fintype U] (kg : ProbComp (PK × SK)) (v : U) :
    (do let kv ← kg; let K ← KGprod kg; pure (Function.update K v kv)) =ᵈ KGprod kg :=
  KGfold_resample kg _ _ v (Finset.mem_toList.2 (Finset.mem_univ v))

variable {S C M X : Type} [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C] [Inhabited C] [Inhabited S]

variable (kg : ProbComp (PK × SK)) (sgn : SK → M → ProbComp S)
  (vf : PK → M → S → Bool) (mstar : M) (k₀ : ℕ) (certX : C → ProbComp X)
  (lay : Bool → ℕ → Option U) {Ta : Type} (A₁ : (U → PK) → OracleComp (aspec U S C M) Ta)
  (A₂ : Ta → X → OracleComp (aspec U S C M) Bool)

/-- **`thm:hidden(b)` with independent keys**: `thm_hidden_b` for `KG := KGprod kg`, each
validator's key pair drawn independently by `kg`, with `hKG` discharged by `KGprod_hKG`. -/
theorem thm_hidden_b_prod [Fintype U] [Fintype C] (QQ : Finset U) {q₁ q₂ N : ℕ}
    (hq₁ : ∀ pks, (A₁ pks).IsQueryBoundP AIdx.isHash q₁)
    (hq₂ : ∀ a x, (A₂ a x).IsQueryBoundP AIdx.isHash q₂)
    (hroot : ∀ β, hidden (lay β) k₀ 0 = true) (hl : ∀ β i v, lay β i = some v → v ∈ QQ)
    (hcorr : ∀ K ∈ support (KGprod kg), ∀ v ∈ QQ, ∀ σ ∈ support (sgn (K v).2 mstar),
      vf (K v).1 mstar σ = true)
    (hN : 2 ^ k₀ < 2 * N) :
    Pr{let b ← hideExp (KGprod kg) sgn mstar k₀ certX lay A₁ A₂}[b = true] ≤
        2⁻¹ + (∑ v ∈ QQ, eufAdv kg sgn vf
            (redB (KGprod kg) sgn vf mstar k₀ certX lay A₁ A₂ v) +
          (((q₁ + q₂ + 4 * N) ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) ∧
      2⁻¹ ≤ Pr{let b ← hideExp (KGprod kg) sgn mstar k₀ certX lay A₁ A₂}[b = true] +
        (∑ v ∈ QQ, eufAdv kg sgn vf (redB (KGprod kg) sgn vf mstar k₀ certX lay A₁ A₂ v) +
          (((q₁ + q₂ + 4 * N) ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) :=
  thm_hidden_b kg (KGprod kg) sgn vf mstar k₀ certX lay A₁ A₂ QQ hq₁ hq₂ hroot hl hcorr
    (KGprod_hKG kg) hN

end LeanGames.HChain
