import LeanGames.HChainD2

/-!
# `thm:hidden(b)`: the hiding theorem

`thm_hidden_b`: with `β` uniform and the keys from `KG`, the verifier's guess `β'` satisfies
`|Pr[β' = β] − ½| ≤ Σ_{v ∈ Q₀ ∪ Q₁} Adv^{EUF-CMA}(𝓑_v) + (q + 4N)² / |C|`, stated as the two
one-sided bounds in `ℝ≥0∞`.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

/-- `qD + C(q + D, 2) ≤ (q + D)²` (`hidden_pairs` of `lean/CertTowers`, restated). -/
lemma hidden_pairs_local (q D : ℕ) : q * D + (q + D).choose 2 ≤ (q + D) ^ 2 := by
  have h2 : ∀ n : ℕ, n.choose 2 ≤ n * n := fun n => by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [choose_two_add]
  have := h2 q
  have := h2 D
  nlinarith

/-- A padded tree with `2^k₀ < 2N` leaves has `D = 2^(k₀+1) − 1 < 4N` digests
(`padded_digests_lt` of `lean/CertTowers`, restated). -/
lemma padded_digests_lt_local (k₀ N : ℕ) (h : 2 ^ k₀ < 2 * N) : 2 ^ (k₀ + 1) - 1 < 4 * N := by
  rw [pow_succ]; omega

variable {U S C M X PK SK : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C] [Inhabited C] [Inhabited S]

variable (kg : ProbComp (PK × SK)) (KG : ProbComp (U → PK × SK)) (sgn : SK → M → ProbComp S)
  (vf : PK → M → S → Bool) (mstar : M) (k₀ : ℕ) (certX : C → ProbComp X)
  (lay : Bool → ℕ → Option U) {Ta : Type} (A₁ : (U → PK) → OracleComp (aspec U S C M) Ta)
  (A₂ : Ta → X → OracleComp (aspec U S C M) Bool)

/-- `G₀` (the real game) with key vector `K` and hidden bit `β`. -/
def G0K (K : U → PK × SK) (β : Bool) : ProbComp (Bool × St U S C) :=
  G0 (sgK sgn K) mstar k₀ certX (lay β) (A₁ (pkOf K)) A₂

/-- `G₂` with key vector `K` and hidden bit `β`. -/
def G2K (K : U → PK × SK) (β : Bool) : ProbComp (Bool × St U S C) :=
  G2 (sgK sgn K) mstar k₀ certX (lay β) (A₁ (pkOf K)) A₂

/-- **The hiding experiment of `thm:hidden(b)`.** `β` uniform, the validators' keys from `KG`, the
certificate for `Q_β` (layout `lay β`); the verifier wins if its guess equals `β`. -/
def hideExp : ProbComp Bool := do
  let β ← $ᵗ Bool
  let K ← KG
  let r ← G0K sgn mstar k₀ certX lay A₁ A₂ K β
  pure (decide (r.1 = β))

/-- The pair (hidden bit, guess) in a game. -/
def joint (G : (U → PK × SK) → Bool → ProbComp (Bool × St U S C)) : ProbComp (Bool × Bool) :=
  ($ᵗ Bool) >>= fun β => KG >>= fun K => (fun b => (β, b)) <$> (Prod.fst <$> G K β)

lemma hideExp_eq :
    Pr{let b ← hideExp KG sgn mstar k₀ certX lay A₁ A₂}[b = true] =
      Pr{let p ← joint KG (G0K sgn mstar k₀ certX lay A₁ A₂)}[p.2 = p.1] := by
  have e : hideExp KG sgn mstar k₀ certX lay A₁ A₂ =
      (fun p => decide (p.2 = p.1)) <$> joint KG (G0K sgn mstar k₀ certX lay A₁ A₂) := by
    simp only [hideExp, joint, map_bind, Functor.map_map, bind_pure_comp]
  rw [e, prEvent_map]
  simp

lemma prEvent_bind_eq_const {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (P : β → Prop)
    (c : ℝ≥0∞) (h : ∀ a, Pr{let z ← f a}[P z] = c) : Pr{let z ← (mx >>= f)}[P z] = c := by
  rw [prEvent_bind_eq_tsum]
  simp only [h]
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- In a game whose guess does not depend on `β`, the guess is right with probability `½`. -/
lemma joint_half (G : (U → PK × SK) → Bool → ProbComp (Bool × St U S C))
    (hG : ∀ K, Prod.fst <$> G K true =ᵈ Prod.fst <$> G K false) :
    Pr{let p ← joint KG G}[p.2 = p.1] = 2⁻¹ := by
  have hβ : ∀ K β, Prod.fst <$> G K β =ᵈ Prod.fst <$> G K false := by
    intro K β; cases β
    · exact EvalDistEq.rfl
    · exact hG K
  have e : joint KG G =ᵈ (KG >>= fun K => (Prod.fst <$> G K false) >>= fun b =>
      ($ᵗ Bool) >>= fun β => pure (β, b)) := by
    unfold joint
    refine (EvalDistEq.bind EvalDistEq.rfl fun β => EvalDistEq.bind EvalDistEq.rfl fun K =>
      (hβ K β).map (fun b => (β, b))).trans ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind EvalDistEq.rfl fun K => EvalDistEq.bind_bind_swap _ _ _
  rw [e.prEvent_eq]
  refine prEvent_bind_eq_const _ _ _ _ fun K => prEvent_bind_eq_const _ _ _ _ fun b => ?_
  rw [LeanGames.Rej.prEvent_bind_pure']
  simp only
  rw [prEvent_congr _ _ _ fun β => eq_comm, SampleableType.prEvent_uniformSample_eq_singleton]
  simp

/-- **Per key vector and bit**: `G₀` and `G₂` are within `bad` in `G₁` plus the hit bound. -/
lemma tv_G0K_G2K [Fintype C] (QQ : Finset U) {q₁ q₂ : ℕ}
    (hq₁ : ∀ pks, (A₁ pks).IsQueryBoundP AIdx.isHash q₁)
    (hq₂ : ∀ a x, (A₂ a x).IsQueryBoundP AIdx.isHash q₂)
    (hroot : ∀ β, hidden (lay β) k₀ 0 = true) (hl : ∀ β i v, lay β i = some v → v ∈ QQ)
    (K : U → PK × SK)
    (hcorr : ∀ v ∈ QQ, ∀ σ ∈ support (sgn (K v).2 mstar), vf (K v).1 mstar σ = true) (β : Bool) :
    measureETVDist (Prod.fst <$> G0K sgn mstar k₀ certX lay A₁ A₂ K β)
        (Prod.fst <$> G2K sgn mstar k₀ certX lay A₁ A₂ K β) ≤
      Pr{let r ← G1K sgn mstar k₀ certX lay A₁ A₂ K β}[
          ∃ x ∈ r.2.log, badPt QQ (okK vf mstar K) x = true] +
        (((q₁ + q₂) * (2 ^ (k₀ + 1) - 1) + (q₁ + q₂ + (2 ^ (k₀ + 1) - 1)).choose 2 : ℕ) :
          ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  refine (measureETVDist_triangle _
    (Prod.fst <$> G1K sgn mstar k₀ certX lay A₁ A₂ K β) _).trans (add_le_add ?_ ?_)
  · exact hop_G0_G1 (sgK sgn K) mstar QQ (okK vf mstar K) k₀ certX (lay β) (A₁ (pkOf K)) A₂
      (hl β) hcorr
  · exact hop_G1_G2 (sgK sgn K) mstar (lay β) k₀ certX (A₁ (pkOf K)) A₂ (hq₁ _) hq₂ (hroot β)

/-- **`thm:hidden(b)`** (paper.tex, `thm:hidden`(b)): with `β` uniform, the validators' keys from
`KG`, and the verifier making at most `q₁` hash queries before the certificate and `q₂` after it,
its guess `β'` satisfies `|Pr[β' = β] − ½| ≤ Σ_{v ∈ Q₀ ∪ Q₁} Adv^{EUF-CMA}_v + (q_H + 4N)²/|C|`
with `q_H = q₁ + q₂`, stated as the two one-sided bounds. `Adv^{EUF-CMA}_v` is the advantage of
the explicit reduction `𝓑_v = redB … v`.

Hypotheses: `Q_β`'s vote leaves (`lay β`) are validators of `QQ = Q₀ ∪ Q₁` and at least one leaf
holds a vote; the padded tree has `2^k₀ < 2N` leaves (so `D = 2^(k₀+1) − 1 < 4N` digests); signing
is correct for the keys `KG` produces; each validator's key is drawn by `kg` independently of the
others (`hKG`).

The chain: `hop_G0_G1` (identical until `bad`), `hop_G1_G2` (pre-certificate hits and guesses,
`(qD + C(q + D, 2))/|C|`), `hop_G2_indep` (`G₂` independent of `β`), `hop_bad_le`
(`Pr[bad] ≤ Σ_v Adv_v`).

Differences from the paper (see each hop): `H` a lazily sampled random oracle on domain-separated
tree preimages with digests in a finite `C` (`|C| = 2^256`); signing and the certificate never
query it, so `q_H` counts only the verifier's hash queries; the quorums are fixed in advance; the
certificate is requested once, between the verifier's two phases; the signing oracle refuses the
vote message `mstar` for every validator; `𝓑_v`'s EUF-CMA experiment is `eufExp` (VCV-io's
`unforgeableExperiment` shape, deterministic verification); `G₁` answers a query at a vote
preimage lazily instead of programming it; `G₂` still evaluates the absent-only subtrees. -/
theorem thm_hidden_b [Fintype C] (QQ : Finset U) {q₁ q₂ N : ℕ}
    (hq₁ : ∀ pks, (A₁ pks).IsQueryBoundP AIdx.isHash q₁)
    (hq₂ : ∀ a x, (A₂ a x).IsQueryBoundP AIdx.isHash q₂)
    (hroot : ∀ β, hidden (lay β) k₀ 0 = true) (hl : ∀ β i v, lay β i = some v → v ∈ QQ)
    (hcorr : ∀ K ∈ support KG, ∀ v ∈ QQ, ∀ σ ∈ support (sgn (K v).2 mstar),
      vf (K v).1 mstar σ = true)
    (hKG : ∀ v, (do let kv ← kg; let K ← KG; pure (Function.update K v kv)) =ᵈ KG)
    (hN : 2 ^ k₀ < 2 * N) :
    Pr{let b ← hideExp KG sgn mstar k₀ certX lay A₁ A₂}[b = true] ≤
        2⁻¹ + (∑ v ∈ QQ, eufAdv kg sgn vf (redB KG sgn vf mstar k₀ certX lay A₁ A₂ v) +
          (((q₁ + q₂ + 4 * N) ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) ∧
      2⁻¹ ≤ Pr{let b ← hideExp KG sgn mstar k₀ certX lay A₁ A₂}[b = true] +
        (∑ v ∈ QQ, eufAdv kg sgn vf (redB KG sgn vf mstar k₀ certX lay A₁ A₂ v) +
          (((q₁ + q₂ + 4 * N) ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) := by
  classical
  let : MeasurableSpace (Bool × Bool) := ⊤
  set D := 2 ^ (k₀ + 1) - 1
  set ε : ℝ≥0∞ := (((q₁ + q₂) * D + (q₁ + q₂ + D).choose 2 : ℕ) : ℝ≥0∞) *
    (Fintype.card C : ℝ≥0∞)⁻¹
  have hε : ε ≤ (((q₁ + q₂ + 4 * N) ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
    refine mul_le_mul' (Nat.cast_le.2 ?_) le_rfl
    refine (hidden_pairs_local _ _).trans (Nat.pow_le_pow_left ?_ 2)
    have := padded_digests_lt_local k₀ N hN
    omega
  set bad : (U → PK × SK) → Bool × St U S C → Prop :=
    fun K r => ∃ x ∈ r.2.log, badPt QQ (okK vf mstar K) x = true
  -- the two games' (bit, guess) pairs are within `Pr[bad] + ε`
  have htv : measureETVDist (joint KG (G0K sgn mstar k₀ certX lay A₁ A₂))
      (joint KG (G2K sgn mstar k₀ certX lay A₁ A₂)) ≤
      ∑ v ∈ QQ, eufAdv kg sgn vf (redB KG sgn vf mstar k₀ certX lay A₁ A₂ v) + ε := by
    refine le_trans ?_ (add_le_add (hop_bad_le kg KG sgn vf mstar k₀ certX lay A₁ A₂ QQ hKG)
      le_rfl)
    unfold joint G1run
    refine (measureETVDist_bind_left_le_tsum _ _ _).trans ?_
    rw [prEvent_bind_eq_tsum]
    calc ∑' β, Pr{let z ← ($ᵗ Bool)}[z = β] * measureETVDist
            (KG >>= fun K => (fun b => (β, b)) <$> (Prod.fst <$>
              G0K sgn mstar k₀ certX lay A₁ A₂ K β))
            (KG >>= fun K => (fun b => (β, b)) <$> (Prod.fst <$>
              G2K sgn mstar k₀ certX lay A₁ A₂ K β))
        ≤ ∑' β, Pr{let z ← ($ᵗ Bool)}[z = β] * (∑' K, Pr{let z ← KG}[z = K] *
            Pr{let r ← G1K sgn mstar k₀ certX lay A₁ A₂ K β}[bad K r] + ε) := by
          refine tsum_le_tsum fun β => mul_le_mul' le_rfl ?_
          refine (measureETVDist_bind_left_le_tsum _ _ _).trans ?_
          calc ∑' K, Pr{let z ← KG}[z = K] * measureETVDist
                  ((fun b => (β, b)) <$> (Prod.fst <$> G0K sgn mstar k₀ certX lay A₁ A₂ K β))
                  ((fun b => (β, b)) <$> (Prod.fst <$> G2K sgn mstar k₀ certX lay A₁ A₂ K β))
              ≤ ∑' K, Pr{let z ← KG}[z = K] *
                  (Pr{let r ← G1K sgn mstar k₀ certX lay A₁ A₂ K β}[bad K r] + ε) := by
                refine tsum_le_tsum fun K => ?_
                by_cases hK : K ∈ support KG
                · refine mul_le_mul' le_rfl ?_
                  refine (measureETVDist_map_le _ _ _ (measurable_from_top)).trans ?_
                  exact tv_G0K_G2K sgn vf mstar k₀ certX lay A₁ A₂ QQ hq₁ hq₂ hroot hl K
                    (hcorr K hK) β
                · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz (e : z = K) => hK (e ▸ hz),
                    zero_mul, zero_mul]
            _ = _ := by
                simp only [mul_add]
                rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      _ = _ := by
          simp only [mul_add]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
          congr 1
          refine tsum_congr fun β => ?_
          congr 1
          rw [prEvent_bind_eq_tsum]
          refine tsum_congr fun K => ?_
          rw [LeanGames.Rej.prEvent_bind_pure']
  have hhalf := joint_half KG (G2K sgn mstar k₀ certX lay A₁ A₂) fun K =>
    hop_G2_indep (sgK sgn K) mstar k₀ certX (A₁ (pkOf K)) A₂ (lay true) (lay false)
  rw [hideExp_eq]
  have hm : Measurable fun p : Bool × Bool => p.2 = p.1 := measurable_from_top
  refine ⟨?_, ?_⟩
  · refine (prEvent_le_prEvent_add_measureETVDist _
      (joint KG (G2K sgn mstar k₀ certX lay A₁ A₂)) _ hm).trans ?_
    rw [hhalf]
    exact add_le_add le_rfl (htv.trans (add_le_add le_rfl hε))
  · rw [← hhalf]
    refine (prEvent_le_prEvent_add_measureETVDist (joint KG (G2K sgn mstar k₀ certX lay A₁ A₂))
      (joint KG (G0K sgn mstar k₀ certX lay A₁ A₂)) _ hm).trans ?_
    rw [measureETVDist_comm]
    exact add_le_add le_rfl (htv.trans (add_le_add le_rfl hε))

end LeanGames.HChain
