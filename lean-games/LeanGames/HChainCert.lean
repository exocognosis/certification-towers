import LeanGames.HChainModel

/-!
# `thm:hidden(b)`, hop `G₁ → G₂`: the certification step

The hidden phase run with a flag (`σ = St × Bool`):

* `realNodeF` is `G₁`'s node rule (`H` at the preimage); it raises the flag when the preimage is
  already in the table;
* `ghostNodeF` draws a fresh digest and keeps the preimage as a ghost entry in `hid`; it raises the
  flag when the preimage is already in the table (a *pre-certificate hit*: a query, a public
  subtree or an earlier hidden node had that preimage).

`agree_hidP`: the two runs agree on every event away from the flag. `prehit_le`: the ghost run
raises the flag with probability at most `(H·L + C(H, 2)) / |C|`, with `H` hidden internal nodes
and `L` table entries at the start. `spread_le`: a fixed point is a ghost preimage with
probability at most `H / |C|`.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.HChain

/-! ### Generic tools -/

section Tools

variable {α β : Type}

/-- Two computations agree on every event away from `bad`. -/
def Agree (mx my : ProbComp α) (bad : α → Prop) : Prop :=
  ∀ q : α → Prop, Pr{let z ← mx}[q z ∧ ¬ bad z] = Pr{let z ← my}[q z ∧ ¬ bad z]

lemma Agree.refl (mx : ProbComp α) (bad : α → Prop) : Agree mx mx bad := fun _ => rfl

lemma Agree.bind {mx my : ProbComp α} {f g : α → ProbComp β} {bad₁ : α → Prop} {bad₂ : β → Prop}
    (h : Agree mx my bad₁) (hfg : ∀ a, ¬ bad₁ a → Agree (f a) (g a) bad₂)
    (hf : ∀ a, bad₁ a → ∀ z ∈ support (f a), bad₂ z)
    (hg : ∀ a, bad₁ a → ∀ z ∈ support (g a), bad₂ z) :
    Agree (mx >>= f) (my >>= g) bad₂ := by
  classical
  intro q
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun a => ?_
  by_cases ha : bad₁ a
  · have e1 : Pr{let z ← f a}[q z ∧ ¬ bad₂ z] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (hf a ha z hz)
    have e2 : Pr{let z ← g a}[q z ∧ ¬ bad₂ z] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (hg a ha z hz)
    rw [e1, e2, mul_zero, mul_zero]
  · have h1 : Pr{let z ← mx}[z = a] = Pr{let z ← my}[z = a] := by
      have := h (· = a)
      have c1 : Pr{let z ← mx}[z = a ∧ ¬ bad₁ z] = Pr{let z ← mx}[z = a] :=
        prEvent_congr _ _ _ (fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, hz ▸ ha⟩⟩)
      have c2 : Pr{let z ← my}[z = a ∧ ¬ bad₁ z] = Pr{let z ← my}[z = a] :=
        prEvent_congr _ _ _ (fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, hz ▸ ha⟩⟩)
      rw [← c1, ← c2]; exact this
    rw [h1, hfg a ha q]

lemma Agree.prEvent_bad_eq {mx my : ProbComp α} {bad : α → Prop} (h : Agree mx my bad) :
    Pr{let z ← my}[bad z] = Pr{let z ← mx}[bad z] := by
  have hn := h (fun _ => True)
  simp only [true_and] at hn
  have h₁ := prEvent_add_prEvent_not_eq_prEvent_true mx bad
  have h₂ := prEvent_add_prEvent_not_eq_prEvent_true my bad
  rw [OracleComp.prEvent_true_eq_one] at h₁ h₂
  have hne : Pr{let z ← my}[¬ bad z] ≠ ⊤ := prEvent_ne_top _
  rw [ENNReal.eq_sub_of_add_eq (hn ▸ hne) h₁, ENNReal.eq_sub_of_add_eq hne h₂, hn]

/-- **Agreement until bad bounds total variation.** -/
lemma Agree.tv_le {mx my : ProbComp α} {bad : α → Prop} (h : Agree mx my bad) :
    let : MeasurableSpace α := ⊤
    measureETVDist mx my ≤ Pr{let z ← mx}[bad z] := by
  let : MeasurableSpace α := ⊤
  have := measureETVDist_map_le_prEvent_of_agree mx my id bad h h.prEvent_bad_eq.le
  simpa using this

/-- A bound on a bound event through a first step. -/
lemma prEvent_bind_le_tsum (mx : ProbComp α) (f : α → ProbComp β) (P : β → Prop) (g : α → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let z ← f a}[P z] ≤ g a) :
    Pr{let z ← (mx >>= f)}[P z] ≤ ∑' a, Pr{let z ← mx}[z = a] * g a := by
  rw [prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz (h : z = a) => ha (h ▸ hz), zero_mul,
      zero_mul]

lemma prEvent_bind_le_const (mx : ProbComp α) (f : α → ProbComp β) (P : β → Prop) (B : ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let z ← f a}[P z] ≤ B) :
    Pr{let z ← (mx >>= f)}[P z] ≤ B :=
  (prEvent_bind_le_tsum mx f P (fun _ => B) h).trans (by
    rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul])

/-- A first event plus a bound on the continuation away from it. -/
lemma prEvent_bind_le_add (mx : ProbComp α) (f : α → ProbComp β) (P : β → Prop) (A : α → Prop)
    (B : ℝ≥0∞) (h : ∀ a ∈ support mx, ¬ A a → Pr{let z ← f a}[P z] ≤ B) :
    Pr{let z ← (mx >>= f)}[P z] ≤ Pr{let z ← mx}[A z] + B := by
  classical
  refine (prEvent_bind_le_tsum mx f P (fun a => if A a then 1 else B) fun a ha => ?_).trans ?_
  · split_ifs with hA
    · exact prEvent_le_one _
    · exact h a ha hA
  · calc ∑' a, Pr{let z ← mx}[z = a] * (if A a then 1 else B)
        ≤ ∑' a, (Pr{let z ← mx}[z = a] * (if A a then 1 else 0) +
            Pr{let z ← mx}[z = a] * B) :=
          tsum_le_tsum fun a => by
            rw [← mul_add]
            refine mul_le_mul' le_rfl ?_
            split_ifs <;> simp
      _ = Pr{let z ← mx}[A z] + B := by
          rw [tsum_add, LeanGames.Batch.tsum_mul_ite_const, mul_one, ENNReal.tsum_mul_right,
            tsum_prEvent_eq_one, one_mul]

/-- A fresh uniform digest hits a fixed list of points through an injective map with
probability at most the list's length over `|C|`. -/
lemma prEvent_unif_lk_le {P C : Type} [DecidableEq P] [SampleableType C] [Fintype C]
    (f : C → P) (hf : Function.Injective f) (T : List (P × C)) :
    Pr{let d ← ($ᵗ C)}[lk T (f d) ≠ none] ≤ T.length * (Fintype.card C : ℝ≥0∞)⁻¹ :=
  prEvent_lk_ne_none_le ($ᵗ C) f (fun x => by
    by_cases hx : ∃ d₀, f d₀ = x
    · obtain ⟨d₀, rfl⟩ := hx
      refine le_of_eq ?_
      rw [prEvent_congr _ _ _ fun d => ⟨fun h => hf h, fun h => h ▸ rfl⟩]
      exact SampleableType.prEvent_uniformSample_eq_singleton d₀
    · rw [prEvent_eq_zero_of_forall_not _ _ fun d hd => hx ⟨d, hd⟩]
      exact zero_le) T

lemma lk_ne_none_iff {P C : Type} [DecidableEq P] (T : List (P × C)) (y : P) :
    lk T y ≠ none ↔ y ∈ T.map Prod.fst := by
  induction T with
  | nil => simp [lk]
  | cons e T ih =>
    simp only [lk, List.find?_cons] at ih ⊢
    by_cases h : e.1 = y
    · simp [h]
    · simp only [h, decide_false]
      simp [Ne.symm h]

/-- A fresh uniform digest lands, through an injective map, in a fixed list of points with
probability at most its length over `|C|`. -/
lemma prEvent_unif_mem_le {P C : Type} [SampleableType C] [Fintype C]
    (f : C → P) (hf : Function.Injective f) (T : List P) :
    Pr{let d ← ($ᵗ C)}[f d ∈ T] ≤ T.length * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  refine (prEvent_exists_list_le ($ᵗ C) T (fun y d => f d = y) |>.trans' (prEvent_mono _ _ _
    fun d hd => ⟨f d, hd, rfl⟩)).trans (list_sum_map_le T _ fun y _ => ?_)
  by_cases hx : ∃ d₀, f d₀ = y
  · obtain ⟨d₀, rfl⟩ := hx
    refine le_of_eq ?_
    rw [prEvent_congr _ _ _ fun d => ⟨fun h => hf h, fun h => h ▸ rfl⟩]
    exact SampleableType.prEvent_uniformSample_eq_singleton d₀
  · rw [prEvent_eq_zero_of_forall_not _ _ fun d hd => hx ⟨d, hd⟩]
    exact zero_le

end Tools

/-! ### The flagged hidden phase -/

variable {U S C M : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C]

/-- A leaf rule on the flagged state. -/
def liftLf (lf : ℕ → U → St U S C → ProbComp (C × St U S C)) (i : ℕ) (v : U)
    (p : St U S C × Bool) : ProbComp (C × (St U S C × Bool)) :=
  (fun z => (z.1, (z.2, p.2))) <$> lf i v p.1

/-- `G₁`'s node rule, raising the flag on a table hit. -/
def realNodeF (x : TP U S C) (p : St U S C × Bool) : ProbComp (C × (St U S C × Bool)) :=
  match lk (vNoLv p.1) x with
  | some d => pure (d, (p.1, true))
  | none => do
      let d ← $ᵗ C
      pure (d, ({ p.1 with hid := (x, d) :: p.1.hid }, p.2))

/-- The ghost node rule: a fresh digest, the preimage kept in `hid`, the flag on a table hit. -/
def ghostNodeF (x : TP U S C) (p : St U S C × Bool) : ProbComp (C × (St U S C × Bool)) := do
  let d ← $ᵗ C
  pure (d, ({ p.1 with hid := (x, d) :: p.1.hid }, p.2 || (lk (vNoLv p.1) x).isSome))

variable (l : ℕ → Option U) (pt : ℕ → ℕ → C)

/-- The flagged real phase projects onto `G₁`'s phase. -/
lemma hidP_realNodeF_proj (lf : ℕ → U → St U S C → ProbComp (C × St U S C)) :
    ∀ (k i : ℕ) (p : St U S C × Bool),
      (fun z => (z.1, z.2.1)) <$> hidP l pt (liftLf lf) realNodeF k i p =
        hidP l pt lf realNode k i p.1 := by
  intro k
  induction k with
  | zero =>
    intro i p
    simp only [hidP]
    split
    · simp [liftLf]
    · simp
  | succ k ih =>
    intro i p
    simp only [hidP]
    split
    · simp only [map_bind]
      rw [← ih (2 * i) p]
      simp only [bind_map_left]
      refine bind_congr fun z₁ => ?_
      rw [← ih (2 * i + 1) z₁.2]
      simp only [bind_map_left]
      refine bind_congr fun z₂ => ?_
      simp only [realNodeF, realNode]
      cases h : lk (vNoLv z₂.2.1) (TP.node z₁.1 z₂.1) <;> simp
    · simp

omit [DecidableEq U] [DecidableEq S] [DecidableEq C] [SampleableType C] in
/-- The flag only goes up. -/
lemma hidP_flag_mono (lf : ℕ → U → St U S C → ProbComp (C × St U S C))
    (nd : TP U S C → St U S C × Bool → ProbComp (C × (St U S C × Bool)))
    (hnd : ∀ x p, p.2 = true → ∀ z ∈ support (nd x p), z.2.2 = true) :
    ∀ (k i : ℕ) (p : St U S C × Bool), p.2 = true →
      ∀ z ∈ support (hidP l pt (liftLf lf) nd k i p), z.2.2 = true := by
  intro k
  induction k with
  | zero =>
    intro i p hp z hz
    simp only [hidP] at hz
    split at hz
    · simp only [liftLf, support_map, Set.mem_image] at hz
      obtain ⟨_, _, rfl⟩ := hz; exact hp
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hp
  | succ k ih =>
    intro i p hp z hz
    simp only [hidP] at hz
    split at hz
    · simp only [mem_support_bind_iff] at hz
      obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := hz
      exact hnd _ _ (ih _ _ (ih _ _ hp z₁ hz₁) z₂ hz₂) z hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hp

lemma realNodeF_mono (x : TP U S C) (p : St U S C × Bool) (hp : p.2 = true) :
    ∀ z ∈ support (realNodeF x p), z.2.2 = true := by
  intro z hz
  simp only [realNodeF] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact hp

lemma ghostNodeF_mono (x : TP U S C) (p : St U S C × Bool) (hp : p.2 = true) :
    ∀ z ∈ support (ghostNodeF x p), z.2.2 = true := by
  intro z hz
  simp only [ghostNodeF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, rfl⟩ := hz; simp [hp]

lemma agree_node (x : TP U S C) (p : St U S C × Bool) (_hp : ¬ p.2 = true) :
    Agree (realNodeF x p) (ghostNodeF x p) (fun z => z.2.2 = true) := by
  intro q
  simp only [realNodeF, ghostNodeF]
  split
  · rename_i d hd
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (by
        simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl),
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (by
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; simp [hd])]
  · rename_i hd
    simp [hd]

/-- **The real and ghost hidden phases agree away from the flag.** -/
lemma agree_hidP (lf : ℕ → U → St U S C → ProbComp (C × St U S C)) :
    ∀ (k i : ℕ) (p : St U S C × Bool), ¬ p.2 = true →
      Agree (hidP l pt (liftLf lf) realNodeF k i p) (hidP l pt (liftLf lf) ghostNodeF k i p)
        (fun z => z.2.2 = true) := by
  intro k
  induction k with
  | zero => intro i p _; exact Agree.refl _ _
  | succ k ih =>
    intro i p hp
    simp only [hidP]
    split
    · refine (ih _ p hp).bind (fun z₁ h₁ => (ih _ z₁.2 h₁).bind (fun z₂ h₂ => agree_node _ _ h₂)
        (fun z₂ h₂ => realNodeF_mono _ _ h₂) (fun z₂ h₂ => ghostNodeF_mono _ _ h₂))
        (fun z₁ h₁ z hz => ?_) (fun z₁ h₁ z hz => ?_)
      · simp only [mem_support_bind_iff] at hz
        obtain ⟨z₂, hz₂, hz⟩ := hz
        exact realNodeF_mono _ _ (hidP_flag_mono l pt lf realNodeF realNodeF_mono _ _ _ h₁ z₂ hz₂)
          z hz
      · simp only [mem_support_bind_iff] at hz
        obtain ⟨z₂, hz₂, hz⟩ := hz
        exact ghostNodeF_mono _ _
          (hidP_flag_mono l pt lf ghostNodeF ghostNodeF_mono _ _ _ h₁ z₂ hz₂) z hz
    · exact Agree.refl _ _

end LeanGames.HChain

namespace LeanGames.HChain

variable {U S C M : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C]

/-! ### Counting -/

/-- Hidden internal nodes of the subtree `(k, i)`. -/
def nh (l : ℕ → Option U) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => if hidden l (k + 1) i then nh l k (2 * i) + nh l k (2 * i + 1) + 1 else 0

/-- Nodes of the subtree `(k, i)` the public phase evaluates through `H`. -/
def np (l : ℕ → Option U) : ℕ → ℕ → ℕ
  | 0, i => if hidden l 0 i then 0 else 1
  | k + 1, i => if hidden l (k + 1) i then np l k (2 * i) + np l k (2 * i + 1) else 2 ^ (k + 2) - 1

omit [DecidableEq U] in
lemma nh_add_np_le (l : ℕ → Option U) : ∀ k i, nh l k i + np l k i ≤ 2 ^ (k + 1) - 1 := by
  intro k
  induction k with
  | zero => intro i; simp only [nh, np]; split <;> simp
  | succ k ih =>
    intro i
    simp only [nh, np]
    split
    · have h1 := ih (2 * i)
      have h2 := ih (2 * i + 1)
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [pow_succ 2 (k + 1)]
      omega
    · simp

lemma choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_one_right, ih, Nat.choose_succ_succ',
      Nat.choose_one_right]
    ring

omit [DecidableEq U] [DecidableEq S] [DecidableEq C] [SampleableType C] in
lemma hidP_public {σ : Type} (l : ℕ → Option U) (pt : ℕ → ℕ → C)
    (lf : ℕ → U → σ → ProbComp (C × σ)) (nd : TP U S C → σ → ProbComp (C × σ)) :
    ∀ k i (s : σ), hidden l k i = false → hidP l pt lf nd k i s = pure (pt k i, s) := by
  intro k i s h
  cases k with
  | zero =>
    simp only [hidden, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [hidP, h]
  | succ k => simp [hidP, h]

/-! ### The ghost phase -/

variable (l : ℕ → Option U) (pt : ℕ → ℕ → C)

/-- The ghost hidden phase (`G₂` with ghost entries), from vote leaves drawn uniformly. -/
abbrev ghostP (k i : ℕ) (p : St U S C × Bool) : ProbComp (C × (St U S C × Bool)) :=
  hidP l pt (liftLf unifLeaf) ghostNodeF k i p

omit [DecidableEq M] in
/-- The ghost phase only adds `nh` entries to `hid`. -/
lemma ghostP_state : ∀ k i (p : St U S C × Bool), ∀ z ∈ support (ghostP l pt k i p),
    z.2.1 = { p.1 with hid := z.2.1.hid } ∧ z.2.1.hid.length = p.1.hid.length + nh l k i := by
  intro k
  induction k with
  | zero =>
    intro i p z hz
    simp only [ghostP, hidP] at hz
    split at hz
    · simp only [liftLf, unifLeaf, map_bind, map_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; simp [nh]
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [nh]
  | succ k ih =>
    intro i p z hz
    simp only [ghostP, hidP] at hz
    split at hz
    · rename_i hh
      simp only [mem_support_bind_iff] at hz
      obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := hz
      obtain ⟨e₁, l₁⟩ := ih _ _ z₁ hz₁
      obtain ⟨e₂, l₂⟩ := ih _ _ z₂ hz₂
      simp only [ghostNodeF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨d, _, rfl⟩ := hz
      refine ⟨?_, ?_⟩
      · rw [e₂, e₁]
      · simp only [nh, hh, ite_true, List.length_cons, l₂, l₁]; ring
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [nh, *]

omit [DecidableEq U] [DecidableEq S] [DecidableEq C] [SampleableType C] in
lemma vNoLv_hid (s : St U S C) (h : List (TP U S C × C)) :
    vNoLv { s with hid := h } = h ++ s.main := rfl

/-- **Pre-certificate hits** (flag) and the parent's hit through the subtree's digest. -/
lemma prehit_PQ [Fintype C] : ∀ k i (p : St U S C × Bool), hidden l k i = true → p.2 = false →
    Pr{let z ← ghostP l pt k i p}[z.2.2 = true] ≤
      ((nh l k i * (vNoLv p.1).length + (nh l k i).choose 2 : ℕ) : ℝ≥0∞) *
        (Fintype.card C : ℝ≥0∞)⁻¹ ∧
    ∀ (f : C → TP U S C), Function.Injective f →
      Pr{let z ← ghostP l pt k i p}[z.2.2 = true ∨ lk (vNoLv z.2.1) (f z.1) ≠ none] ≤
        ((nh l k i * (vNoLv p.1).length + (nh l k i).choose 2 +
          ((vNoLv p.1).length + nh l k i) : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  intro k
  induction k with
  | zero =>
    intro i p hh hp
    simp only [hidden, Option.isSome_iff_exists] at hh
    obtain ⟨v, hv⟩ := hh
    have hrun : ghostP l pt 0 i p =
        (do let d ← $ᵗ C; pure (d, (p.1, p.2)) : ProbComp (C × (St U S C × Bool))) := by
      simp [ghostP, hidP, hv, liftLf, unifLeaf]
    refine ⟨?_, fun f hf => ?_⟩
    · rw [hrun, prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => by
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; simp [hp] at h]
      exact zero_le
    · rw [hrun]
      simp only [nh, zero_mul, Nat.choose_zero_succ, add_zero, zero_add]
      rw [LeanGames.Rej.prEvent_bind_pure']
      simp only [hp, Bool.false_eq_true, false_or]
      exact prEvent_unif_lk_le f hf _
  | succ k ih =>
    intro i p hh hp
    set L := (vNoLv p.1).length
    -- the node step: flag or hit before, or the fresh digest hits
    have hnode : ∀ (x : TP U S C) (q : St U S C × Bool) (f : C → TP U S C),
        Function.Injective f → (q.2 || (lk (vNoLv q.1) x).isSome) = false →
        Pr{let z ← ghostNodeF x q}[z.2.2 = true ∨ lk (vNoLv z.2.1) (f z.1) ≠ none] ≤
          (((vNoLv q.1).length + 1 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
      intro x q f hf hq
      simp only [ghostNodeF]
      rw [LeanGames.Rej.prEvent_bind_pure']
      simp only [hq, Bool.false_eq_true, false_or, vNoLv_hid]
      have := prEvent_unif_mem_le f hf (x :: (vNoLv q.1).map Prod.fst)
      refine (prEvent_mono _ _ _ fun d hd => ?_).trans (this.trans_eq ?_)
      · rw [lk_ne_none_iff] at hd
        simpa [vNoLv] using hd
      · simp
    have hh' := hh
    simp only [hidden, Bool.or_eq_true] at hh'
    set a := nh l k (2 * i)
    set b := nh l k (2 * i + 1)
    have hnh : nh l (k + 1) i = a + b + 1 := by simp [nh, hh, a, b]
    -- the run before the node's own draw
    set pre : ProbComp (TP U S C × (St U S C × Bool)) := do
      let z₁ ← ghostP l pt k (2 * i) p
      let z₂ ← ghostP l pt k (2 * i + 1) z₁.2
      pure (TP.node z₁.1 z₂.1, z₂.2) with hpre
    have hrun : ghostP l pt (k + 1) i p = pre >>= fun w => ghostNodeF w.1 w.2 := by
      simp [ghostP, hidP, hh, hpre]
    have hlen : ∀ w ∈ support pre, (vNoLv w.2.1).length = L + a + b := by
      intro w hw
      simp only [hpre, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hw
      obtain ⟨e₁, l₁⟩ := ghostP_state l pt _ _ _ z₁ hz₁
      obtain ⟨e₂, l₂⟩ := ghostP_state l pt _ _ _ z₂ hz₂
      have m₂ : z₂.2.1.main = p.1.main := by rw [e₂, e₁]
      simp only [vNoLv, List.length_append, m₂, l₂, l₁, L]
      ring
    have hpreP : Pr{let w ← pre}[(w.2.2 || (lk (vNoLv w.2.1) w.1).isSome) = true] ≤
        ((nh l (k + 1) i * L + (nh l (k + 1) i).choose 2 : ℕ) : ℝ≥0∞) *
          (Fintype.card C : ℝ≥0∞)⁻¹ := by
      have key : ∀ w : TP U S C × (St U S C × Bool),
          (w.2.2 || (lk (vNoLv w.2.1) w.1).isSome) = true ↔
            w.2.2 = true ∨ lk (vNoLv w.2.1) w.1 ≠ none := by
        intro w; simp [Option.isSome_iff_ne_none]
      simp only [key]
      by_cases h₁ : hidden l k (2 * i) = true <;> by_cases h₂ : hidden l k (2 * i + 1) = true
      · -- both children hidden
        refine (prEvent_bind_le_add _ _ _ (fun z₁ => z₁.2.2 = true)
          (((b * (L + a) + b.choose 2 + ((L + a) + b) : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹)
          fun z₁ hz₁ hf₁ => ?_).trans ?_
        · obtain ⟨e₁, l₁⟩ := ghostP_state l pt _ _ _ z₁ hz₁
          have hL₁ : (vNoLv z₁.2.1).length = L + a := by
            simp only [vNoLv, List.length_append, l₁, L]
            rw [e₁]; simp; ring
          rw [LeanGames.Rej.prEvent_bind_pure']
          have := (ih (2 * i + 1) z₁.2 h₂ (by simpa using hf₁)).2 (TP.node z₁.1)
            (fun x y h => by cases h; rfl)
          rwa [hL₁] at this
        · refine (add_le_add (ih (2 * i) p h₁ hp).1 le_rfl).trans (le_of_eq ?_)
          rw [← add_mul, ← Nat.cast_add, hnh, Nat.choose_succ_succ', Nat.choose_one_right,
            choose_two_add]
          congr 2; simp only [a, b, L]; ring
      · -- only the left child hidden
        have h₂' : hidden l k (2 * i + 1) = false := by simpa using h₂
        have hb : b = 0 := by
          cases k <;> simp [b, nh, h₂']
        simp only [hpre, ghostP, hidP_public l pt _ _ k (2 * i + 1) _ h₂', pure_bind]
        rw [LeanGames.Rej.prEvent_bind_pure']
        refine ((ih (2 * i) p h₁ hp).2 (fun c => TP.node c (pt k (2 * i + 1)))
          (fun x y h => by cases h; rfl)).trans (le_of_eq ?_)
        rw [hnh, hb, Nat.choose_succ_succ', Nat.choose_one_right]
        congr 2; simp only [a, L]; ring
      · -- only the right child hidden
        have h₁' : hidden l k (2 * i) = false := by simpa using h₁
        have ha : a = 0 := by
          cases k <;> simp [a, nh, h₁']
        simp only [hpre, ghostP, hidP_public l pt _ _ k (2 * i) _ h₁', pure_bind]
        rw [LeanGames.Rej.prEvent_bind_pure']
        refine ((ih (2 * i + 1) p h₂ hp).2 (fun c => TP.node (pt k (2 * i)) c)
          (fun x y h => by cases h; rfl)).trans (le_of_eq ?_)
        rw [hnh, ha, Nat.choose_succ_succ', Nat.choose_one_right]
        congr 2; simp only [b, L]; ring_nf
      · exact absurd hh' (by simp_all)
    refine ⟨?_, fun f hf => ?_⟩
    · rw [hrun]
      refine (prEvent_bind_le_add _ _ _ (fun w => (w.2.2 || (lk (vNoLv w.2.1) w.1).isSome) = true)
        0 fun w _ hw => ?_).trans (by simpa using hpreP)
      refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => hw ?_)
      simp only [ghostNodeF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact h
    · rw [hrun]
      refine (prEvent_bind_le_add _ _ _ (fun w => (w.2.2 || (lk (vNoLv w.2.1) w.1).isSome) = true)
        (((L + nh l (k + 1) i : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹)
          fun w hw hw' => ?_).trans ?_
      · refine (hnode w.1 w.2 f hf (by simpa using hw')).trans (le_of_eq ?_)
        rw [hlen w hw, hnh]; congr 2; ring
      · rw [Nat.cast_add (nh l (k + 1) i * L + _), add_mul]
        exact add_le_add hpreP le_rfl

lemma lk_cons_ne_none_iff {P C : Type} [DecidableEq P] (x : P) (c : C) (T : List (P × C)) (y : P) :
    lk ((x, c) :: T) y ≠ none ↔ x = y ∨ lk T y ≠ none := by
  rw [lk_ne_none_iff, lk_ne_none_iff]; simp [eq_comm]

omit [DecidableEq C] in
lemma prEvent_unif_eq_le [Fintype C] {P : Type} (f : C → P) (hf : Function.Injective f) (y : P) :
    Pr{let d ← ($ᵗ C)}[f d = y] ≤ (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have := prEvent_unif_mem_le f hf [y]
  simpa using this

/-- **Spread of the ghost preimages.** A fixed point becomes a ghost preimage with probability at
most `H / |C|`; with the subtree's own digest hitting it through an injective map, `(H + 1)/|C|`. -/
lemma spread_TS [Fintype C] : ∀ k i (p : St U S C × Bool) (y : TP U S C), hidden l k i = true →
    lk p.1.hid y = none →
    Pr{let z ← ghostP l pt k i p}[lk z.2.1.hid y ≠ none] ≤
      (nh l k i : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ ∧
    ∀ (f : C → TP U S C), Function.Injective f →
      Pr{let z ← ghostP l pt k i p}[lk z.2.1.hid y ≠ none ∨ f z.1 = y] ≤
        ((nh l k i + 1 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  intro k
  induction k with
  | zero =>
    intro i p y hh hy
    simp only [hidden, Option.isSome_iff_exists] at hh
    obtain ⟨v, hv⟩ := hh
    have hrun : ghostP l pt 0 i p =
        (do let d ← $ᵗ C; pure (d, (p.1, p.2)) : ProbComp (C × (St U S C × Bool))) := by
      simp [ghostP, hidP, hv, liftLf, unifLeaf]
    rw [hrun]
    refine ⟨?_, fun f hf => ?_⟩
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => by
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; exact h hy]
      exact zero_le
    · rw [LeanGames.Rej.prEvent_bind_pure']
      simp only [hy, ne_eq, not_true_eq_false, false_or, nh, zero_add, Nat.cast_one, one_mul]
      exact prEvent_unif_eq_le f hf y
  | succ k ih =>
    intro i p y hh hy
    have hh' := hh
    simp only [hidden, Bool.or_eq_true] at hh'
    set a := nh l k (2 * i)
    set b := nh l k (2 * i + 1)
    have hnh : nh l (k + 1) i = a + b + 1 := by simp [nh, hh, a, b]
    set pre : ProbComp (TP U S C × (St U S C × Bool)) := do
      let z₁ ← ghostP l pt k (2 * i) p
      let z₂ ← ghostP l pt k (2 * i + 1) z₁.2
      pure (TP.node z₁.1 z₂.1, z₂.2) with hpre
    have hrun : ghostP l pt (k + 1) i p = pre >>= fun w => ghostNodeF w.1 w.2 := by
      simp [ghostP, hidP, hh, hpre]
    have hpreT : Pr{let w ← pre}[w.1 = y ∨ lk w.2.1.hid y ≠ none] ≤
        (nh l (k + 1) i : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
      by_cases h₁ : hidden l k (2 * i) = true <;> by_cases h₂ : hidden l k (2 * i + 1) = true
      · refine (prEvent_bind_le_add _ _ _ (fun z₁ => lk z₁.2.1.hid y ≠ none)
          (((b + 1 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) fun z₁ _ hz₁ => ?_).trans ?_
        · rw [LeanGames.Rej.prEvent_bind_pure']
          refine le_trans (prEvent_mono _ _ _ fun z h => h.symm) ?_
          exact (ih (2 * i + 1) z₁.2 y h₂ (by simpa using hz₁)).2 (TP.node z₁.1)
            (fun x y h => by cases h; rfl)
        · refine (add_le_add (ih (2 * i) p y h₁ hy).1 le_rfl).trans (le_of_eq ?_)
          rw [← add_mul, hnh]; push_cast; ring
      · have h₂' : hidden l k (2 * i + 1) = false := by simpa using h₂
        have hb : b = 0 := by cases k <;> simp [b, nh, h₂']
        simp only [hpre, ghostP, hidP_public l pt _ _ k (2 * i + 1) _ h₂', pure_bind]
        rw [LeanGames.Rej.prEvent_bind_pure']
        refine (le_trans (prEvent_mono _ _ _ fun z h => h.symm)
          ((ih (2 * i) p y h₁ hy).2 (fun c => TP.node c (pt k (2 * i + 1)))
            (fun x y h => by cases h; rfl))).trans (le_of_eq ?_)
        rw [hnh, hb]
      · have h₁' : hidden l k (2 * i) = false := by simpa using h₁
        have ha : a = 0 := by cases k <;> simp [a, nh, h₁']
        simp only [hpre, ghostP, hidP_public l pt _ _ k (2 * i) _ h₁', pure_bind]
        rw [LeanGames.Rej.prEvent_bind_pure']
        refine (le_trans (prEvent_mono _ _ _ fun z h => h.symm)
          ((ih (2 * i + 1) p y h₂ hy).2 (fun c => TP.node (pt k (2 * i)) c)
            (fun x y h => by cases h; rfl))).trans (le_of_eq ?_)
        rw [hnh, ha]; push_cast; ring
      · exact absurd hh' (by simp_all)
    have hcons : ∀ (w : TP U S C × (St U S C × Bool)) (d : C),
        lk ({ w.2.1 with hid := (w.1, d) :: w.2.1.hid } : St U S C).hid y ≠ none ↔
          w.1 = y ∨ lk w.2.1.hid y ≠ none := fun w d => lk_cons_ne_none_iff _ _ _ _
    rw [hrun]
    refine ⟨?_, fun f hf => ?_⟩
    · refine (prEvent_bind_le_add _ _ _ (fun w => w.1 = y ∨ lk w.2.1.hid y ≠ none) 0
        fun w _ hw => ?_).trans (by simpa using hpreT)
      refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => hw ?_)
      simp only [ghostNodeF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨d, _, rfl⟩ := hz
      exact (hcons w d).1 h
    · refine (prEvent_bind_le_add _ _ _ (fun w => w.1 = y ∨ lk w.2.1.hid y ≠ none)
        (Fintype.card C : ℝ≥0∞)⁻¹ fun w _ hw => ?_).trans ?_
      · simp only [ghostNodeF]
        rw [LeanGames.Rej.prEvent_bind_pure']
        refine le_trans (prEvent_mono _ _ _ fun d h => ?_) (prEvent_unif_eq_le f hf y)
        rcases h with h | h
        · exact absurd ((hcons w d).1 h) hw
        · exact h
      · refine (add_le_add hpreT le_rfl).trans (le_of_eq ?_)
        push_cast; ring

end LeanGames.HChain
