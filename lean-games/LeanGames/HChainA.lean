import LeanGames.HChainA3

/-!
# `thm:hidden(b)`, hop `G₁ → G₂`

`hop_G1_G2`: the outputs of `G₁` and `G₂` are within `(q·D + C(q + D, 2)) / |C|` in total
variation, `q = q₁ + q₂` the adversary's hash queries and `D = 2^(k₀+1) - 1` the digests of the
padded tree.

The chain: `G₁` = (`A₁`; real certification; `A₂` on the real table)
→ `H₁` = (`A₁`; ghost certification; `A₂` on the real table), within the pre-certificate hits
(`tv_certF_le`, `prehit_certF_le`)
→ `H₂` = (`A₁`; ghost certification; `A₂` on the table without the ghost entries), identical
until a guess (`tv_A2_le`, `guess_le`)
→ `G₂`, equal in distribution (`H2_evalDistEq_G2`: the ghost entries are never read and the
root's digest is uniform).
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

variable {U S C M X : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C] [Inhabited C]

lemma measureETVDist_congr_left {α : Type} [MeasurableSpace α] {mx my : ProbComp α}
    (h : mx =ᵈ my) (mz : ProbComp α) : measureETVDist mx mz = measureETVDist my mz := by
  unfold measureETVDist; rw [h.evalDist_eq]

lemma measureETVDist_congr_right {α : Type} [MeasurableSpace α] {mx my : ProbComp α}
    (h : mx =ᵈ my) (mz : ProbComp α) : measureETVDist mz mx = measureETVDist mz my := by
  unfold measureETVDist; rw [h.evalDist_eq]

variable (sg : U → M → ProbComp S) (mstar : M)

/-- `main` grows by at most one per hash query. -/
lemma main_length_le {α : Type} (vw : St U S C → List (TP U S C × C))
    (fl : St U S C → TP U S C → Bool) (oa : OracleComp (aspec U S C M) α) {q : ℕ}
    (hq : oa.IsQueryBoundP AIdx.isHash q) (s : St U S C) :
    ∀ r ∈ support ((simulateQ (aImpl sg mstar vw fl) oa).run s),
      r.2.main.length ≤ s.main.length + q := by
  intro r hr
  have := size_le_of_queryBound (aImpl sg mstar vw fl) (fun s => s.main.length) AIdx.isHash
    (fun _ => False) (fun t s z hz => ?_) oa hq (LeanGames.Hidden.queryBoundP_false oa) s r hr
  · simpa using this
  · cases t with
    | coin n =>
      simp only [aImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; simp
    | sign v m =>
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; simp
    | hash x =>
      simp only [aImpl, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [AIdx.isHash]
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; simp [AIdx.isHash]

variable (l : ℕ → Option U) (k₀ : ℕ) (certX : C → ProbComp X)

omit [DecidableEq M] [Inhabited C] in
/-- The root's digest in the ghost phase is uniform. -/
lemma ghostP_fst (pt : ℕ → ℕ → C) (k i : ℕ) (p : St U S C × Bool) (hh : hidden l k i = true) :
    Prod.fst <$> ghostP l pt k i p =ᵈ ($ᵗ C) := by
  cases k with
  | zero =>
    simp only [hidden, Option.isSome_iff_exists] at hh
    obtain ⟨v, hv⟩ := hh
    have : Prod.fst <$> ghostP l pt 0 i p = ($ᵗ C) := by
      simp [ghostP, hidP, hv, liftLf, unifLeaf]
    rw [this]
  | succ k =>
    rw [ghostP_succ l pt k i p hh, map_bind]
    have : ∀ w : TP U S C × (St U S C × Bool), Prod.fst <$> ghostNodeF w.1 w.2 = ($ᵗ C) := by
      intro w; simp [ghostNodeF]
    simp only [this]
    exact EvalDistEq.bind_const _ _

omit [DecidableEq M] in
/-- The ghost certification without its ghost entries is `G₂`'s. -/
lemma certF_ghost_proj (hroot : hidden l k₀ 0 = true) (s : St U S C) (hs : s.hid = [])
    (hf : s.flag = false) :
    (fun r => (r.1, ({ r.2.1 with hid := [], flag := false } : St U S C))) <$>
        certF l k₀ certX ghostNodeF s =ᵈ certify₂ l k₀ certX s := by
  simp only [certF, certify₂, map_bind, map_pure]
  refine EvalDistEq.bind_congr_of_support _ fun zp hzp => ?_
  obtain ⟨ezp, _⟩ := pubPhase_state l k₀ 0 s zp hzp
  have hreset : ∀ w ∈ support (hidP l (ptOf zp.1) (liftLf unifLeaf) ghostNodeF k₀ 0 (zp.2, false)),
      ({ w.2.1 with hid := [], flag := false } : St U S C) = zp.2 := by
    intro w hw
    obtain ⟨ew, _⟩ := ghostP_state l (ptOf zp.1) k₀ 0 (zp.2, false) w hw
    have zh : zp.2.hid = [] := by rw [ezp]; exact hs
    have zf : zp.2.flag = false := by rw [ezp]; exact hf
    have hreset : ∀ s : St U S C, s.hid = [] → s.flag = false →
        ({ s with hid := [], flag := false } : St U S C) = s := by
      rintro ⟨m, a, b, c, d⟩ h1 h2
      simp only at h1 h2
      subst h1 h2
      rfl
    rw [ew]
    exact hreset zp.2 zh zf
  have e1 : (hidP l (ptOf zp.1) (liftLf unifLeaf) ghostNodeF k₀ 0 (zp.2, false) >>= fun w =>
        certX w.1 >>= fun x => pure (x, ({ w.2.1 with hid := [], flag := false } : St U S C))) =ᵈ
      (hidP l (ptOf zp.1) (liftLf unifLeaf) ghostNodeF k₀ 0 (zp.2, false) >>= fun w =>
        certX w.1 >>= fun x => pure (x, zp.2)) :=
    EvalDistEq.bind_congr_of_support _ fun w hw => by rw [hreset w hw]
  refine e1.trans ?_
  have e2 : (hidP l (ptOf zp.1) (liftLf unifLeaf) ghostNodeF k₀ 0 (zp.2, false) >>= fun w =>
        certX w.1 >>= fun x => pure (x, zp.2)) =
      (Prod.fst <$> ghostP l (ptOf zp.1) k₀ 0 (zp.2, false)) >>= fun R =>
        certX R >>= fun x => pure (x, zp.2) := by
    rw [bind_map_left]
  rw [e2]
  exact (ghostP_fst l (ptOf zp.1) k₀ 0 (zp.2, false) hroot).bind fun _ => EvalDistEq.rfl

variable {Ta : Type} (A₁ : OracleComp (aspec U S C M) Ta)
  (A₂ : Ta → X → OracleComp (aspec U S C M) Bool)

/-- `H₂`: ghost certification, then `A₂` on the table without the ghost entries. -/
def H2full : ProbComp (Bool × St U S C) := do
  let z ← (simulateQ (cImpl sg mstar) A₁).run St.init
  let w ← certF l k₀ certX ghostNodeF z.2
  (simulateQ (idealF sg mstar) (A₂ z.1 w.1)).run w.2.1

lemma A1_init (z) (hz : z ∈ support ((simulateQ (cImpl sg mstar) A₁).run (St.init : St U S C))) :
    z.2.hid = [] ∧ z.2.flag = false := by
  obtain ⟨_, h₂, h₃⟩ := cImpl_fixed sg mstar A₁ St.init z hz
  exact ⟨h₂, h₃⟩

omit [Inhabited C] in
lemma certF_flag_hid (nd : TP U S C → St U S C × Bool → ProbComp (C × (St U S C × Bool)))
    (hnd : ∀ x p, ∀ z ∈ support (nd x p), z.2.1.flag = p.1.flag)
    (pt : ℕ → ℕ → C) : ∀ k i (p : St U S C × Bool),
      ∀ z ∈ support (hidP l pt (liftLf unifLeaf) nd k i p), z.2.1.flag = p.1.flag := by
  intro k
  induction k with
  | zero =>
    intro i p z hz
    simp only [hidP] at hz
    split at hz
    · simp only [liftLf, unifLeaf, map_bind, map_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; rfl
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
  | succ k ih =>
    intro i p z hz
    simp only [hidP] at hz
    split at hz
    · simp only [mem_support_bind_iff] at hz
      obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := hz
      rw [hnd _ _ z hz, ih _ _ z₂ hz₂, ih _ _ z₁ hz₁]
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl

lemma realNodeF_flag (x : TP U S C) (p : St U S C × Bool) :
    ∀ z ∈ support (realNodeF x p), z.2.1.flag = p.1.flag := by
  intro z hz
  simp only [realNodeF] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; rfl

lemma ghostNodeF_flag (x : TP U S C) (p : St U S C × Bool) :
    ∀ z ∈ support (ghostNodeF x p), z.2.1.flag = p.1.flag := by
  intro z hz
  simp only [ghostNodeF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, rfl⟩ := hz; rfl

omit [DecidableEq M] in
lemma certF_flag (nd : TP U S C → St U S C × Bool → ProbComp (C × (St U S C × Bool)))
    (hnd : ∀ x p, ∀ z ∈ support (nd x p), z.2.1.flag = p.1.flag) (s : St U S C) :
    ∀ r ∈ support (certF l k₀ certX nd s), r.2.1.flag = s.flag := by
  intro r hr
  simp only [certF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨zp, hzp, w, hw, x, _, rfl⟩ := hr
  rw [certF_flag_hid l nd hnd _ k₀ 0 _ w hw]
  obtain ⟨ezp, _⟩ := pubPhase_state l k₀ 0 s zp hzp
  simp only
  rw [ezp]

/-- `H₂` is `G₂` in distribution. -/
lemma H2_evalDistEq_G2 (hroot : hidden l k₀ 0 = true) :
    Prod.fst <$> H2full sg mstar l k₀ certX A₁ A₂ =ᵈ Prod.fst <$> G2 sg mstar k₀ certX l A₁ A₂ := by
  simp only [H2full, G2, runG, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  obtain ⟨hh, hf⟩ := A1_init sg mstar A₁ z hz
  have e : ∀ w : X × (St U S C × Bool),
      Prod.fst <$> (simulateQ (idealF sg mstar) (A₂ z.1 w.1)).run w.2.1 =
        (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run' { w.2.1 with hid := [], flag := false } :=
    fun w => run'_simulateQ_eq_of_query_map_eq _ _ _ (idealF_proj sg mstar) _ _
  simp only [e]
  calc (certF l k₀ certX ghostNodeF z.2 >>= fun w =>
        (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run' { w.2.1 with hid := [], flag := false })
      = ((fun r => (r.1, ({ r.2.1 with hid := [], flag := false } : St U S C))) <$>
          certF l k₀ certX ghostNodeF z.2) >>= fun w =>
            (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run' w.2 := by
        rw [bind_map_left]
    _ =ᵈ certify₂ l k₀ certX z.2 >>= fun w => (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run' w.2 :=
        (certF_ghost_proj l k₀ certX hroot z.2 hh hf).bind fun _ => EvalDistEq.rfl
    _ = _ := rfl

lemma G1_eq : Prod.fst <$> G1 sg mstar k₀ certX l A₁ A₂ =
    ((simulateQ (cImpl sg mstar) A₁).run St.init >>= fun z =>
      certF l k₀ certX realNodeF z.2 >>= fun w =>
        (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run' w.2.1) := by
  simp only [G1, runG, map_bind]
  refine bind_congr fun z => ?_
  rw [← certF_real_proj, bind_map_left]
  rfl

/-- `H₁`: ghost certification, then `A₂` on the real table. -/
def H1out : ProbComp Bool :=
  (simulateQ (cImpl sg mstar) A₁).run St.init >>= fun z =>
    certF l k₀ certX ghostNodeF z.2 >>= fun w =>
      (simulateQ (cImpl sg mstar) (A₂ z.1 w.1)).run' w.2.1

lemma tsum_prEvent_mul_le {α : Type} (mx : ProbComp α) (f : α → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ a ∈ support mx, f a ≤ B) : ∑' a, Pr{let z ← mx}[z = a] * f a ≤ B := by
  calc ∑' a, Pr{let z ← mx}[z = a] * f a ≤ ∑' a, Pr{let z ← mx}[z = a] * B := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ support mx
        · exact mul_le_mul' le_rfl (h a ha)
        · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz (e : z = a) => ha (e ▸ hz),
            zero_mul, zero_mul]
    _ = B := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

lemma tv_G1_H1 [Fintype C] {q₁ : ℕ} (hq₁ : A₁.IsQueryBoundP AIdx.isHash q₁)
    (hroot : hidden l k₀ 0 = true) :
    measureETVDist (Prod.fst <$> G1 sg mstar k₀ certX l A₁ A₂) (H1out sg mstar l k₀ certX A₁ A₂) ≤
      ((nh l k₀ 0 * (q₁ + np l k₀ 0) + (nh l k₀ 0).choose 2 : ℕ) : ℝ≥0∞) *
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [G1_eq, H1out]
  refine (measureETVDist_bind_left_le_tsum _ _ _).trans (tsum_prEvent_mul_le _ _ _ fun z hz => ?_)
  obtain ⟨hh, hf⟩ := A1_init sg mstar A₁ z hz
  have hmain : z.2.main.length ≤ q₁ := by
    simpa [St.init] using main_length_le sg mstar vAll (fun _ _ => false) A₁ hq₁ St.init z hz
  have hL : (vNoLv z.2).length ≤ q₁ := by simpa [vNoLv, hh] using hmain
  let : MeasurableSpace (X × (St U S C × Bool)) := ⊤
  have : DiscreteMeasurableSpace (X × (St U S C × Bool)) := ⟨fun _ => trivial⟩
  refine (measureETVDist_bind_right_le _ _ _).trans ?_
  refine (tv_certF_le l k₀ certX z.2).trans ((prehit_certF_le l k₀ certX hroot z.2).trans ?_)
  gcongr

lemma tv_H1_H2 [Fintype C] {q₁ q₂ : ℕ} (hq₁ : A₁.IsQueryBoundP AIdx.isHash q₁)
    (hq₂ : ∀ a x, (A₂ a x).IsQueryBoundP AIdx.isHash q₂) (hroot : hidden l k₀ 0 = true) :
    measureETVDist (H1out sg mstar l k₀ certX A₁ A₂)
        (Prod.fst <$> H2full sg mstar l k₀ certX A₁ A₂) ≤
      (((q₁ + q₂) * nh l k₀ 0 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have hH2 : Prod.fst <$> H2full sg mstar l k₀ certX A₁ A₂ =
      ((simulateQ (cImpl sg mstar) A₁).run St.init >>= fun z =>
        certF l k₀ certX ghostNodeF z.2 >>= fun w =>
          (simulateQ (idealF sg mstar) (A₂ z.1 w.1)).run' w.2.1) := by
    simp only [H2full, map_bind]; rfl
  rw [H1out, hH2]
  refine (measureETVDist_bind_left_le_tsum _ _ _).trans
    (le_trans ?_ (guess_le l sg mstar k₀ certX A₁ A₂ hq₁ hq₂ hroot))
  rw [prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ support ((simulateQ (cImpl sg mstar) A₁).run St.init)
  · refine mul_le_mul' le_rfl ((measureETVDist_bind_left_le_tsum _ _ _).trans ?_)
    obtain ⟨_, hf⟩ := A1_init sg mstar A₁ z hz
    rw [prEvent_bind_eq_tsum]
    refine tsum_le_tsum fun w => ?_
    by_cases hw : w ∈ support (certF l k₀ certX ghostNodeF z.2)
    · refine mul_le_mul' le_rfl ?_
      have hwf : w.2.1.flag = false := by
        rw [certF_flag l k₀ certX ghostNodeF ghostNodeF_flag z.2 w hw]; exact hf
      have hreset : ({ w.2.1 with flag := false } : St U S C) = w.2.1 := by
        revert hwf; generalize w.2.1 = s'; intro hwf
        cases s'; cases hwf; rfl
      have e := run'_simulateQ_eq_of_query_map_eq (realF sg mstar) (cImpl sg mstar)
        (fun s : St U S C => { s with flag := false }) (realF_proj sg mstar) (A₂ z.1 w.1) w.2.1
      rw [hreset] at e
      rw [← e]
      exact tv_A2_le sg mstar (A₂ z.1 w.1) w.2.1
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun r hr (e : r = w) => hw (e ▸ hr),
        zero_mul, zero_mul]
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun r hr (e : r = z) => hz (e ▸ hr),
      zero_mul, zero_mul]

lemma nat_hopA (q₁ q₂ h p D : ℕ) (hD : h + p ≤ D) :
    h * (q₁ + p) + h.choose 2 + (q₁ + q₂) * h ≤ (q₁ + q₂) * D + (q₁ + q₂ + D).choose 2 := by
  have h1 : h.choose 2 + h * p ≤ D.choose 2 := by
    have e := choose_two_add h p
    have m := Nat.choose_le_choose 2 hD
    omega
  have h2 : h * q₁ ≤ (q₁ + q₂) * D := by
    calc h * q₁ ≤ D * (q₁ + q₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := Nat.mul_comm _ _
  have h3 : (q₁ + q₂) * h ≤ (q₁ + q₂) * D := Nat.mul_le_mul_left _ (by omega)
  rw [choose_two_add]
  nlinarith [Nat.zero_le ((q₁ + q₂).choose 2)]

/-- **Hop `G₁ → G₂` of `thm:hidden(b)`** (paper.tex, proof of `thm:hidden`(b): "Until one of these
happens, `G₁` and `G₂` are identical", with the guess and collision events bounded by
`(q_H + 4N)² 2^{-256}`).

With `q₁` hash queries before the certificate and `q₂` after it, the adversary's output in `G₁`
and in `G₂` are within `(q·D + C(q + D, 2)) / |C|` in total variation, where `q = q₁ + q₂` and
`D = 2^(k₀+1) - 1` is the number of digests of the padded tree (`2^k₀` leaves).

The events, all in the game with ghost hidden digests: a pre-certificate hit (a hidden node's
preimage is already in the table when the challenger forms it: queried before the certificate, a
public subtree's preimage, or an earlier hidden node's preimage), at most
`(H·(q₁ + P) + C(H, 2)) / |C|`; a guess (a query, before or after the certificate, at a hidden
preimage), at most `q·H / |C|`; `H` hidden internal nodes, `P` public nodes, `H + P ≤ D`. The
proven bound `(H(q₁ + P) + C(H, 2) + qH)/|C|` (`hop_G1_G2_fine`) is weakened to
`(qD + C(q + D, 2))/|C|`.

Differences from the paper:
* the paper's collision event is not a separate event here: a preimage repeated among the
  challenger's evaluations is a pre-certificate hit, whose bound charges every pair;
* `G₁` answers a query at a vote preimage lazily instead of programming it to the leaf's digest
  (such a query is `bad`, where `G₀` and `G₁` may differ anyway);
* the challenger evaluates the absent-only subtrees first, then the hidden nodes bottom-up and
  left to right; any order computes the same root;
* `G₂` still evaluates the absent-only subtrees through `H`; its root is uniform;
* the quorums (the layout `l`) are fixed in advance, and the certificate is requested once,
  between the two adversary phases;
* `H` is a lazily sampled random oracle on the domain-separated tree preimages, digests uniform in
  a finite `C` (`|C| = 2^256` in the paper); signing never queries it (domain separation). -/
theorem hop_G1_G2_fine [Fintype C] {q₁ q₂ : ℕ} (hq₁ : A₁.IsQueryBoundP AIdx.isHash q₁)
    (hq₂ : ∀ a x, (A₂ a x).IsQueryBoundP AIdx.isHash q₂) (hroot : hidden l k₀ 0 = true) :
    measureETVDist (Prod.fst <$> G1 sg mstar k₀ certX l A₁ A₂)
        (Prod.fst <$> G2 sg mstar k₀ certX l A₁ A₂) ≤
      ((nh l k₀ 0 * (q₁ + np l k₀ 0) + (nh l k₀ 0).choose 2 + (q₁ + q₂) * nh l k₀ 0 : ℕ) :
        ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  refine (measureETVDist_triangle _ (H1out sg mstar l k₀ certX A₁ A₂) _).trans ?_
  rw [← measureETVDist_congr_right (H2_evalDistEq_G2 sg mstar l k₀ certX A₁ A₂ hroot),
    Nat.cast_add, add_mul]
  exact add_le_add (tv_G1_H1 sg mstar l k₀ certX A₁ A₂ hq₁ hroot)
    (tv_H1_H2 sg mstar l k₀ certX A₁ A₂ hq₁ hq₂ hroot)

/-- **Hop `G₁ → G₂` of `thm:hidden(b)`**, in the form `(q·D + C(q + D, 2)) / |C|`; see
`hop_G1_G2_fine` for the events and the differences from the paper. -/
theorem hop_G1_G2 [Fintype C] {q₁ q₂ : ℕ} (hq₁ : A₁.IsQueryBoundP AIdx.isHash q₁)
    (hq₂ : ∀ a x, (A₂ a x).IsQueryBoundP AIdx.isHash q₂) (hroot : hidden l k₀ 0 = true) :
    measureETVDist (Prod.fst <$> G1 sg mstar k₀ certX l A₁ A₂)
        (Prod.fst <$> G2 sg mstar k₀ certX l A₁ A₂) ≤
      (((q₁ + q₂) * (2 ^ (k₀ + 1) - 1) + (q₁ + q₂ + (2 ^ (k₀ + 1) - 1)).choose 2 : ℕ) :
        ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ :=
  (hop_G1_G2_fine sg mstar l k₀ certX A₁ A₂ hq₁ hq₂ hroot).trans
    (mul_le_mul' (Nat.cast_le.2 (nat_hopA q₁ q₂ _ _ _ (nh_add_np_le l k₀ 0))) le_rfl)

end LeanGames.HChain
