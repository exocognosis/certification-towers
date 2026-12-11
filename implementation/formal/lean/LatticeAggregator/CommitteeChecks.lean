/-
Committee MPC security (`docs/cryptography/malicious-committee-security.md`): the algebraic and
counting cores of **Lemma 2** (product check soundness) and **Lemma 8** (inconsistent sharings
are caught).

Modelling. Probabilities are counts over the coin space, as in `ExactMPC.withhold_bound`: `θ` is
uniform on `E^N` and each `ρ_ℓ` uniform on `E ∖ {nodes}` (assumptions A1, A3 and Lemma 5 of the
note; the PRG expansion of `θ` is replaced by uniform values, as in hybrid H1). The product check
follows `scripts/committee_signing/dzk_model.py` (`verify`, `_compress`) with general fan-in `m`
(the note uses `m = 8`; `dzk_model.verify` defaults to `m = 2`): padding product with `θ₀ = 1`,
claim `X = (r, θ_j x_j)`, `Y = (s, y_j)`, `Z = c₀ + Σ θ_j z_j`; per level, split into `m` parts of
size `⌈n/m⌉` with zero padding, interpolate at the nodes, `h(m) = Z − Σ_{i<m} h(i)`, coin `ρ`,
new claim `(f(ρ), g(ρ), h(ρ))`; pass iff the last claim is true. Field elements stand for the
*values* of sharings (defined by `H₀`); the adversary's only freedom is the errors of the
recorded products and padding, fixed before `θ`, and the `h` values at each level, chosen
adaptively after seeing `θ` and earlier coins (`Adversary.causal`).

* Lemma 2, combination: `theta_step` (`≤ |E|^{N−1}` of `θ ∈ E^N`, multiplied out).
* Lemma 2, one level: `one_round` (`≤ 2(m−1)` bad `ρ`).
* Lemma 2, union bound: `union_bound` (abstract), `product_check_sound` and `product_check_eps`
  (the protocol): `Pr[pass] ≤ (1 + 2(m−1)L)/(|E| − m) = ε_prod`.
* Lemma 8: `mem_of_lift_mem_spanE` (descent: `v ∈ F^H`, `v ∈ span_E W ⇒ v ∈ W`),
  `inconsistent_caught`, `inconsistent_sharing_caught` (at most one `θ`),
  `opening_check_caught` (item 2: at most a `1/|E|` fraction of `θ`).
* Lemma 8, item 3 (repaired note, `b583c27`): share vectors in any `E`-module, consistency
  = membership in a submodule `S` (`spanE W`). `item3_X` (`1/|E|`), `item3_Y`
  (`L(m−1)/(|E|−m)`, level by level), `item3_Z` (`1/|E| + 2(m−1)L/(|E|−m)`, adaptive `h`),
  `item3_total` (`ε_8 ≤ (2 + 3(m−1)L)/(|E|−m)`), and `check_total` / `check_total_eps`
  (`ε_prod + ε_8 ≤ (3 + 5(m−1)L)/(|E|−m)`).

No named hypotheses: the remaining hypotheses (`hnode`, `hell_*`, `0 < m`, `m < |E|`) are
properties of public protocol constants; `lagrange_ell` discharges `hell_*` for the Lagrange
basis polynomial the protocol uses.
-/
import Mathlib

open Finset Polynomial

namespace LatticeAggregator.CommitteeChecks

/-! ### Counting engine -/

/-- **Slice counting.** `get`/`set` single out one coordinate of `Ω` with values in `α`. If every
slice through a point (all values of that coordinate, the others fixed) meets `S` in at most `b`
points, then `#S · |α| ≤ b · |Ω|`, i.e. `S` has density at most `b / |α|`. -/
theorem slice_count {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq Ω] [DecidableEq α]
    (get : Ω → α) (set : Ω → α → Ω)
    (h1 : ∀ ω, set ω (get ω) = ω) (h2 : ∀ ω a, get (set ω a) = a)
    (h3 : ∀ ω a b, set (set ω a) b = set ω b)
    (S : Finset Ω) (b : ℕ) (hb : ∀ ω, #{a | set ω a ∈ S} ≤ b) :
    #S * Fintype.card α ≤ b * Fintype.card Ω := by
  have hc : #(S ×ˢ (univ : Finset α)) = #({p : Ω × α | set p.1 p.2 ∈ S} : Finset (Ω × α)) := by
    refine card_nbij' (fun p => (set p.1 p.2, get p.1)) (fun p => (set p.1 p.2, get p.1))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_product, coe_univ, Set.mem_prod, mem_coe, Set.mem_univ, and_true] at hp
      simp [h3, h1, hp]
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simp [hp]
    · intro p _; simp [h1, h2, h3]
    · intro p _; simp [h1, h2, h3]
  have hs : #({p : Ω × α | set p.1 p.2 ∈ S} : Finset (Ω × α))
      = ∑ ω, #({a | set ω a ∈ S} : Finset α) := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    rw [card_filter]
  calc #S * Fintype.card α = #(S ×ˢ (univ : Finset α)) := by rw [card_product, card_univ]
    _ = ∑ ω, #({a | set ω a ∈ S} : Finset α) := by rw [hc, hs]
    _ ≤ ∑ _ω : Ω, b := sum_le_sum fun ω _ => hb ω
    _ = b * Fintype.card Ω := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- `slice_count` for a coordinate of a function space. -/
theorem slice_count_pi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (k : ι) (S : Finset (ι → α)) (b : ℕ)
    (hb : ∀ x, #{a | Function.update x k a ∈ S} ≤ b) :
    #S * Fintype.card α ≤ b * Fintype.card α ^ Fintype.card ι := by
  have := slice_count (fun x : ι → α => x k) (fun x a => Function.update x k a)
    (fun x => Function.update_eq_self k x) (fun x a => Function.update_self k a x)
    (fun x a b => Function.update_idem a b x) S b hb
  simpa [Fintype.card_fun] using this

/-! ### The claims of the product check -/

variable {E : Type*} [Field E]

/-- An inner-product claim `⟨X, Y⟩ = Z`. -/
def ClaimTrue {s : ℕ} (c : (Fin s → E) × (Fin s → E) × E) : Prop :=
  ∑ k, c.1 k * c.2.1 k = c.2.2

instance {s : ℕ} [DecidableEq E] (c : (Fin s → E) × (Fin s → E) × E) : Decidable (ClaimTrue c) :=
  inferInstanceAs (Decidable (_ = _))

/-- The combination step (`dzk_model.Committee.verify`): the padding product `(r, s, c₀)`, with
coefficient `θ₀ = 1`, and the recorded products `(x_j, y_j, z_j)`, with coefficients `θ_j`,
become `X = (r, θ₁ x₁, …)`, `Y = (s, y₁, …)`, `Z = c₀ + Σ θ_j z_j`. -/
def combine {N : ℕ} (θ : Fin N → E) (r s c₀ : E) (x y z : Fin N → E) :
    (Fin (N + 1) → E) × (Fin (N + 1) → E) × E :=
  (Fin.cons r (fun j => θ j * x j), Fin.cons s y, c₀ + ∑ j, θ j * z j)

/-- The combined claim is true iff its error `e₀ + Σ θ_j e_j` vanishes, where `e₀ = c₀ − r s` is
the padding's error and `e_j = z_j − x_j y_j` the product errors (note, Lemma 2, "Combination"). -/
theorem combine_true_iff {N : ℕ} (θ : Fin N → E) (r s c₀ : E) (x y z : Fin N → E) :
    ClaimTrue (combine θ r s c₀ x y z) ↔ (c₀ - r * s) + ∑ j, θ j * (z j - x j * y j) = 0 := by
  unfold ClaimTrue combine
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sub, sum_sub_distrib]
  have : ∑ j, θ j * x j * y j = ∑ j, θ j * (x j * y j) := by simp [mul_assoc]
  rw [this]
  constructor <;> intro h <;> linear_combination -h

/-- **Lemma 2, θ step.** If the padding claim or some recorded product claim is false, the
combined claim is true for at most a `1/|E|` fraction of `θ ∈ E^N`:
`#{θ | combined claim true} · |E| ≤ |E|^N`. (If only the padding is wrong, the set is empty.) -/
theorem theta_step [Fintype E] [DecidableEq E] {N : ℕ} (r s c₀ : E) (x y z : Fin N → E)
    (hfalse : c₀ ≠ r * s ∨ ∃ j, z j ≠ x j * y j) :
    #{θ : Fin N → E | ClaimTrue (combine θ r s c₀ x y z)} * Fintype.card E
      ≤ Fintype.card E ^ N := by
  simp_rw [combine_true_iff]
  by_cases hz : ∃ j, z j ≠ x j * y j
  · obtain ⟨k, hk⟩ := hz
    have := slice_count_pi k
      ({θ : Fin N → E | (c₀ - r * s) + ∑ j, θ j * (z j - x j * y j) = 0}) 1 ?_
    · simpa using this
    intro θ
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have key : ∀ a, ∑ j, Function.update θ k a j * (z j - x j * y j)
        = a * (z k - x k * y k) + ∑ j ∈ univ.erase k, θ j * (z j - x j * y j) := by
      intro a
      rw [← add_sum_erase _ _ (mem_univ k), Function.update_self]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [key] at ha hb
    have : (a - b) * (z k - x k * y k) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h) hk
  · push Not at hz
    have hc : c₀ - r * s ≠ 0 := sub_ne_zero.mpr (hfalse.resolve_right (by push Not; exact hz))
    have : ({θ : Fin N → E | (c₀ - r * s) + ∑ j, θ j * (z j - x j * y j) = 0} :
        Finset (Fin N → E)) = ∅ := by
      ext θ; simp [hz, hc]
    rw [this]; simp

/-! ### One compression round -/

/-- **Lemma 2, one level.** The claim is split into `m` parts `xs i, ys i` (with
`⟨X, Y⟩ = Σᵢ ⟨xs i, ys i⟩`), `f, g` are degree-`≤ m−1` vector polynomials through the parts at
the nodes, and `h'` is the degree-`≤ 2(m−1)` polynomial fixed by the parties' values, with
`Σᵢ h'(node i) = Z`. If the claim is false, `Z ≠ Σᵢ ⟨xs i, ys i⟩`, then the new claim
`(f(ρ), g(ρ), h'(ρ))` is true for at most `2(m−1)` values `ρ ≠ node i (all i)`. -/
theorem one_round {m d : ℕ} (node : Fin m → E) (xs ys : Fin m → Fin d → E) (f g : Fin d → E[X])
    (hf : ∀ k, (f k).natDegree ≤ m - 1) (hg : ∀ k, (g k).natDegree ≤ m - 1)
    (hfx : ∀ i k, (f k).eval (node i) = xs i k) (hgy : ∀ i k, (g k).eval (node i) = ys i k)
    (h' : E[X]) (hdeg : h'.natDegree ≤ 2 * (m - 1)) (Z : E)
    (hsum : ∑ i, h'.eval (node i) = Z) (hfalse : Z ≠ ∑ i, ∑ k, xs i k * ys i k)
    [Fintype E] [DecidableEq E] :
    #{ρ : {ρ : E // ∀ i, node i ≠ ρ} |
        ClaimTrue ((fun k => (f k).eval ρ.1), (fun k => (g k).eval ρ.1), h'.eval ρ.1)}
      ≤ 2 * (m - 1) := by
  set H : E[X] := ∑ k, f k * g k with hH
  have hHeval : ∀ x, H.eval x = ∑ k, (f k).eval x * (g k).eval x := by
    intro x; simp [hH, eval_finsetSum]
  have hHdeg : H.natDegree ≤ 2 * (m - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (natDegree_mul_le).trans (by have := hf k; have := hg k; omega)
  have hP : h' - H ≠ 0 := by
    intro h0
    apply hfalse
    rw [← hsum, sub_eq_zero.mp h0]
    simp [hHeval, hfx, hgy]
  have hPdeg : (h' - H).natDegree ≤ 2 * (m - 1) :=
    (natDegree_sub_le _ _).trans (max_le hdeg hHdeg)
  refine le_trans ?_ hPdeg
  rw [← card_map (Function.Embedding.subtype _)]
  apply card_le_degree_of_subset_roots
  intro x hx
  rw [Finset.mem_val, mem_map] at hx
  obtain ⟨ρ, hρ, rfl⟩ := hx
  simp only [mem_filter, mem_univ, true_and, ClaimTrue] at hρ
  rw [mem_roots hP, IsRoot, eval_sub, hHeval, Function.Embedding.coe_subtype, hρ, sub_self]

/-! ### Splitting with zero padding, and interpolation -/

/-- The part size after one level: `⌈n / m⌉`. -/
def nextSize (m n : ℕ) : ℕ := (n + m - 1) / m

theorem le_mul_nextSize {m : ℕ} (hm : 0 < m) (n : ℕ) : n ≤ m * nextSize m n := by
  unfold nextSize
  have h1 := Nat.div_add_mod (n + m - 1) m
  have h2 := Nat.mod_lt (n + m - 1) hm
  omega

/-- Part `i` of a vector of length `n`, as `dzk_model._compress` cuts it: entries
`i·d, …, i·d + d − 1`, padded with zeros. -/
def part {α : Type*} [Zero α] {n : ℕ} (m d : ℕ) (X : Fin n → α) (i : Fin m) (k : Fin d) : α :=
  if h : i.val * d + k.val < n then X ⟨_, h⟩ else 0

/-- Splitting (with padding) preserves the inner product: `Σᵢ ⟨Xᵢ, Yᵢ⟩ = ⟨X, Y⟩`. -/
theorem sum_parts {n m d : ℕ} (hn : n ≤ m * d) (X Y : Fin n → E) :
    ∑ i, ∑ k, part m d X i k * part m d Y i k = ∑ j, X j * Y j := by
  set g : ℕ → E := fun j => if h : j < n then X ⟨j, h⟩ * Y ⟨j, h⟩ else 0 with hg
  have hpart : ∀ i k, part m d X i k * part m d Y i k = g (i.val * d + k.val) := by
    intro i k; unfold part; simp only [hg]; split_ifs <;> simp
  simp_rw [hpart]
  rw [← Fintype.sum_prod_type',
    ← Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin m × Fin d => g (p.1.val * d + p.2.val))]
  have hval : ∀ j : Fin (m * d), (finProdFinEquiv.symm j).1.val * d + (finProdFinEquiv.symm j).2.val
      = j.val := by
    intro j
    have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
    rw [finProdFinEquiv_apply_val] at this
    linarith
  simp_rw [hval]
  rw [Fin.sum_univ_eq_sum_range (fun j => g j),
    ← sum_subset (s₁ := range n) (s₂ := range (m * d))
      (fun j hj => by simp only [mem_range] at hj ⊢; omega)]
  · rw [← Fin.sum_univ_eq_sum_range (fun j => g j)]
    refine sum_congr rfl fun j _ => ?_
    simp [hg, j.isLt]
  · intro j _ hj
    simp only [mem_range, not_lt] at hj
    simp [hg, show ¬ j < n by omega]

/-- The degree-`≤ m−1` interpolation through `m` values at the nodes. -/
noncomputable def interp {m : ℕ} (node : Fin m → E) (v : Fin m → E) : E[X] :=
  Lagrange.interpolate univ node v

theorem interp_natDegree {m : ℕ} {node : Fin m → E} (hnode : Function.Injective node)
    (v : Fin m → E) : (interp node v).natDegree ≤ m - 1 := by
  by_cases h0 : interp node v = 0
  · simp [h0]
  · have := Lagrange.degree_interpolate_lt (s := univ) (r := v) hnode.injOn
    rw [card_univ, Fintype.card_fin] at this
    have := (natDegree_lt_iff_degree_lt h0).mpr this
    omega

theorem interp_eval {m : ℕ} {node : Fin m → E} (hnode : Function.Injective node)
    (v : Fin m → E) (i : Fin m) : (interp node v).eval (node i) = v i :=
  Lagrange.eval_interpolate_at_node v hnode.injOn (mem_univ i)

/-! ### Union bound over the combination and the levels -/

omit [Field E] in
/-- **Lemma 2, union bound (abstract).** The sample space is `θ ∈ E^N` and `ρ ∈ D^L`. `T ℓ` is
"the claim after level `ℓ` is true"; the check passes iff `T L` (the last claim is opened with
full error detection, Lemma 4, so `Z = X Y` is exact). Assume:
* `h0`: the combined claim is true for at most a `1/|E|` fraction of `θ`;
* `hcausal`: claim `ℓ` is fixed before `ρ_ℓ` is opened;
* `hstep`: a false claim `ℓ` becomes true for at most `d` values of `ρ_ℓ`.
Then `#{pass} · |D| ≤ (1 + d L) · |Ω|`. -/
theorem union_bound [Fintype E] [DecidableEq E] {D : Type*} [Fintype D] [DecidableEq D]
    {N L : ℕ} (d : ℕ) (T : ℕ → (Fin N → E) × (Fin L → D) → Prop) [∀ ℓ, DecidablePred (T ℓ)]
    (h0 : ∀ ρ, #{θ | T 0 (θ, ρ)} * Fintype.card E ≤ Fintype.card E ^ N)
    (hcausal : ∀ ℓ (h : ℓ < L) θ ρ a, T ℓ (θ, Function.update ρ ⟨ℓ, h⟩ a) ↔ T ℓ (θ, ρ))
    (hstep : ∀ ℓ (h : ℓ < L) θ ρ, ¬ T ℓ (θ, ρ) →
      #{a | T (ℓ + 1) (θ, Function.update ρ ⟨ℓ, h⟩ a)} ≤ d)
    (hDE : Fintype.card D ≤ Fintype.card E) :
    #{ω | T L ω} * Fintype.card D
      ≤ (1 + d * L) * (Fintype.card E ^ N * Fintype.card D ^ L) := by
  set B : ℕ → Finset ((Fin N → E) × (Fin L → D)) := fun ℓ => {ω | ¬ T ℓ ω ∧ T (ℓ + 1) ω}
    with hBdef
  have cover : ∀ L' ≤ L, #{ω | T L' ω} ≤ #{ω | T 0 ω} + ∑ ℓ ∈ range L', #(B ℓ) := by
    intro L' hL'
    induction L' with
    | zero => simp
    | succ L' ih =>
      rw [sum_range_succ, ← add_assoc]
      refine le_trans (card_le_card ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_right (ih (by omega)) _))
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      by_cases h : T L' ω
      · exact mem_union_left _ (by simp [h])
      · exact mem_union_right _ (by simp [hBdef, h, hω])
  have hΩ : Fintype.card ((Fin N → E) × (Fin L → D))
      = Fintype.card E ^ N * Fintype.card D ^ L := by
    simp [Fintype.card_prod]
  have hT0 : #{ω | T 0 ω} * Fintype.card E ≤ Fintype.card E ^ N * Fintype.card D ^ L := by
    have : #({ω | T 0 ω} : Finset ((Fin N → E) × (Fin L → D)))
        = ∑ ρ : Fin L → D, #({θ | T 0 (θ, ρ)} : Finset (Fin N → E)) := by
      rw [card_filter, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun ρ _ => ?_
      rw [card_filter]
    rw [this, sum_mul]
    calc ∑ ρ : Fin L → D, #{θ | T 0 (θ, ρ)} * Fintype.card E
        ≤ ∑ _ρ : Fin L → D, Fintype.card E ^ N := sum_le_sum fun ρ _ => h0 ρ
      _ = _ := by simp [mul_comm]
  have hB : ∀ ℓ ∈ range L,
      #(B ℓ) * Fintype.card D ≤ d * (Fintype.card E ^ N * Fintype.card D ^ L) := by
    intro ℓ hℓ
    have hℓ' : ℓ < L := mem_range.mp hℓ
    rw [← hΩ]
    refine slice_count (fun ω => ω.2 ⟨ℓ, hℓ'⟩)
      (fun ω a => (ω.1, Function.update ω.2 ⟨ℓ, hℓ'⟩ a)) ?_ ?_ ?_ (B ℓ) d ?_
    · intro ω; simp
    · intro ω a; simp
    · intro ω a b; simp
    · intro ω
      by_cases h : T ℓ ω
      · have : ({a | (ω.1, Function.update ω.2 ⟨ℓ, hℓ'⟩ a) ∈ B ℓ} : Finset D) = ∅ := by
          ext a; simp [hBdef, hcausal, h]
        simp [this]
      · refine le_trans (card_le_card ?_) (hstep ℓ hℓ' ω.1 ω.2 h)
        intro a ha
        simp only [hBdef, mem_filter, mem_univ, true_and] at ha ⊢
        exact ha.2
  calc #{ω | T L ω} * Fintype.card D
      ≤ (#{ω | T 0 ω} + ∑ ℓ ∈ range L, #(B ℓ)) * Fintype.card D :=
        Nat.mul_le_mul_right _ (cover L le_rfl)
    _ = #{ω | T 0 ω} * Fintype.card D + ∑ ℓ ∈ range L, #(B ℓ) * Fintype.card D := by
        rw [add_mul, sum_mul]
    _ ≤ #{ω | T 0 ω} * Fintype.card E
          + ∑ _ℓ ∈ range L, d * (Fintype.card E ^ N * Fintype.card D ^ L) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hDE) (sum_le_sum hB)
    _ ≤ _ := by
        rw [sum_const, card_range, smul_eq_mul]
        nlinarith [hT0]

/-! ### The product check, level by level (`dzk_model.Committee.verify`) -/

section Protocol

variable [Fintype E] [DecidableEq E] {m : ℕ} (node : Fin m → E)

/-- The coin space of one level: `ρ ∈ E` outside the nodes (`dzk_model` redraws until
`ρ ∉ {1, …, m}`, so `ρ` is uniform on this set). -/
abbrev Coin := {ρ : E // ∀ i, node i ≠ ρ}

/-- Vector length after `ℓ` levels, starting from `n`. -/
def sz (m n : ℕ) : ℕ → ℕ
  | 0 => n
  | ℓ + 1 => nextSize m (sz m n ℓ)

/-- What the adversary controls in one product check, with `N` recorded products and `L`
levels. The products `(x_j, y_j, z_j)` and the padding claim `c₀` (the padding product
`r s` with its error) are fixed before `θ` is drawn. At level `ℓ` it picks the polynomial
`poly ℓ` of degree `≤ 2(m−1)` whose values at the nodes other than node `m` are the inner
products `h(1), …, h(m−1), h(m+1), …, h(2m−1)` the parties hold, errors included. It may depend
on `θ` and on the coins `ρ_j` of the earlier levels `j < ℓ` only (`causal`). -/
structure Adversary (N L : ℕ) where
  r : E
  s : E
  c₀ : E
  x : Fin N → E
  y : Fin N → E
  z : Fin N → E
  poly : ℕ → (Fin N → E) → (Fin L → Coin node) → E[X]
  poly_deg : ∀ ℓ θ ρ, (poly ℓ θ ρ).natDegree ≤ 2 * (m - 1)
  causal : ∀ ℓ θ ρ ρ', (∀ j : Fin L, j.val < ℓ → ρ j = ρ' j) → poly ℓ θ ρ = poly ℓ θ ρ'

variable (ell : E[X])

/-- The polynomial the parties actually use at one level: `h(m)` is not sent but set to
`Z − Σ_{i<m} h(i)`. With `ell` the Lagrange basis polynomial of node `m` on the `2m − 1`
evaluation points, `p + (Z − Σ_{i≤m} p(node i)) · ell` agrees with `p` at every point except
node `m`, where it takes the value `Z − Σ_{i<m} p(node i)`; it is therefore exactly the
interpolation of the parties' values. The soundness proof only uses
`Σ_{i≤m} ell(node i) = 1` and `deg ell ≤ 2(m−1)`. -/
noncomputable def fixSum (Z : E) (p : E[X]) : E[X] :=
  p + C (Z - ∑ i, p.eval (node i)) * ell

/-- One compression level: split into `m` parts of size `⌈n/m⌉`, interpolate, and replace the
claim by `(f(ρ), g(ρ), h(ρ))`. -/
noncomputable def compress {n : ℕ} (c : (Fin n → E) × (Fin n → E) × E) (p : E[X]) (ρ : E) :
    (Fin (nextSize m n) → E) × (Fin (nextSize m n) → E) × E :=
  (fun k => (interp node (fun i => part m (nextSize m n) c.1 i k)).eval ρ,
   fun k => (interp node (fun i => part m (nextSize m n) c.2.1 i k)).eval ρ,
   (fixSum node ell c.2.2 p).eval ρ)

/-- The claim after `ℓ` levels, as a function of the coins `θ` and `ρ`. -/
noncomputable def claim {N L : ℕ} (A : Adversary node N L) :
    (ℓ : ℕ) → (Fin N → E) × (Fin L → Coin node) →
      (Fin (sz m (N + 1) ℓ) → E) × (Fin (sz m (N + 1) ℓ) → E) × E
  | 0, ω => combine ω.1 A.r A.s A.c₀ A.x A.y A.z
  | ℓ + 1, ω =>
    if h : ℓ < L then compress node ell (claim A ℓ ω) (A.poly ℓ ω.1 ω.2) (ω.2 ⟨ℓ, h⟩).1
    else (0, 0, 0)

omit [Fintype E] [DecidableEq E] in
theorem claim_succ {N L : ℕ} (A : Adversary node N L) (ℓ : ℕ) (h : ℓ < L)
    (ω : (Fin N → E) × (Fin L → Coin node)) :
    claim node ell A (ℓ + 1) ω
      = compress node ell (claim node ell A ℓ ω) (A.poly ℓ ω.1 ω.2) (ω.2 ⟨ℓ, h⟩).1 := by
  simp only [claim]
  exact dite_eq_left_of_eq_true (eq_true h)

omit [Fintype E] [DecidableEq E] in
theorem claim_succ_of_ge {N L : ℕ} (A : Adversary node N L) (ℓ : ℕ) (h : ¬ ℓ < L)
    (ω : (Fin N → E) × (Fin L → Coin node)) :
    claim node ell A (ℓ + 1) ω = (0, 0, 0) := by
  simp only [claim]
  exact dite_eq_right_of_eq_false (eq_false h)

omit [Fintype E] [DecidableEq E] in
/-- The claim after level `ℓ` depends only on `θ` and on `ρ_j` for `j < ℓ`. -/
theorem claim_congr {N L : ℕ} (A : Adversary node N L) (ℓ : ℕ) (θ : Fin N → E)
    (ρ ρ' : Fin L → Coin node) (hρ : ∀ j : Fin L, j.val < ℓ → ρ j = ρ' j) :
    claim node ell A ℓ (θ, ρ) = claim node ell A ℓ (θ, ρ') := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    by_cases h : ℓ < L
    · rw [claim_succ node ell A ℓ h, claim_succ node ell A ℓ h,
        ih (fun j hj => hρ j (by omega))]
      dsimp only
      rw [A.causal ℓ θ ρ ρ' (fun j hj => hρ j (by omega)), hρ ⟨ℓ, h⟩ (by simp)]
    · rw [claim_succ_of_ge node ell A ℓ h, claim_succ_of_ge node ell A ℓ h]

omit [Field E] in
theorem card_coin_ge : Fintype.card E - m ≤ Fintype.card (Coin node) := by
  rw [Fintype.card_subtype]
  have : (univ : Finset E) ⊆ ({ρ | ∀ i, node i ≠ ρ} : Finset E) ∪ univ.image node := by
    intro ρ _
    by_cases h : ∀ i, node i ≠ ρ
    · exact mem_union_left _ (by simp [h])
    · push Not at h
      obtain ⟨i, rfl⟩ := h
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have h1 := (card_le_card this).trans (card_union_le _ _)
  have h2 : #(univ.image node) ≤ m := card_image_le.trans (by simp)
  rw [card_univ] at h1
  omega

/-- One level of the protocol, as in `one_round`. -/
theorem claim_step {N L : ℕ} (hm : 0 < m) (hnode : Function.Injective node)
    (hell_deg : ell.natDegree ≤ 2 * (m - 1)) (hell : ∑ i, ell.eval (node i) = 1)
    (A : Adversary node N L) (ℓ : ℕ) (h : ℓ < L) (θ : Fin N → E) (ρ : Fin L → Coin node)
    (hfalse : ¬ ClaimTrue (claim node ell A ℓ (θ, ρ))) :
    #{a | ClaimTrue (claim node ell A (ℓ + 1) (θ, Function.update ρ ⟨ℓ, h⟩ a))}
      ≤ 2 * (m - 1) := by
  set c := claim node ell A ℓ (θ, ρ) with hc
  set p := A.poly ℓ θ ρ with hp
  have hupd : ∀ a, claim node ell A (ℓ + 1) (θ, Function.update ρ ⟨ℓ, h⟩ a)
      = compress node ell c p a.1 := by
    intro a
    have hagree : ∀ j : Fin L, j.val < ℓ → Function.update ρ ⟨ℓ, h⟩ a j = ρ j := by
      intro j hj
      rw [Function.update_of_ne]
      intro hj'; rw [hj'] at hj; simp at hj
    rw [claim_succ node ell A ℓ h]
    dsimp only
    rw [Function.update_self]
    rw [claim_congr node ell A ℓ θ _ ρ hagree, A.causal ℓ θ _ ρ hagree]
  have hset : (univ.filter fun a : Coin node =>
        ClaimTrue (claim node ell A (ℓ + 1) (θ, Function.update ρ ⟨ℓ, h⟩ a)))
      = univ.filter fun a : Coin node => ClaimTrue (compress node ell c p a.1) := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    rw [hupd]
    exact Iff.rfl
  rw [hset]
  set d := nextSize m (sz m (N + 1) ℓ)
  refine one_round node (fun i k => part m d c.1 i k) (fun i k => part m d c.2.1 i k)
    (fun k => interp node (fun i => part m d c.1 i k))
    (fun k => interp node (fun i => part m d c.2.1 i k))
    (fun k => interp_natDegree hnode _) (fun k => interp_natDegree hnode _)
    (fun i k => interp_eval hnode _ i) (fun i k => interp_eval hnode _ i)
    (fixSum node ell c.2.2 p) ?_ c.2.2 ?_ ?_
  · unfold fixSum
    refine (natDegree_add_le _ _).trans (max_le (A.poly_deg _ _ _) ?_)
    exact (natDegree_C_mul_le _ _).trans hell_deg
  · simp only [fixSum, eval_add, eval_mul, eval_C, sum_add_distrib, ← mul_sum, hell]
    ring
  · rw [sum_parts (le_mul_nextSize hm _)]
    exact fun h' => hfalse h'.symm

/-- **Lemma 2 (product check soundness), counting form.** Over any finite field `E`, with fan-in
`m`, distinct nodes, `N` recorded products and `L` levels: if the padding product or some
recorded product is wrong, then the number of coin choices `(θ, ρ₁, …, ρ_L)` under which the
final claim is true (the check passes) satisfies
`#{pass} · (|E| − m) ≤ (1 + 2(m−1)L) · |E|^N · |E ∖ nodes|^L`. -/
theorem product_check_sound {N L : ℕ} (hm : 0 < m) (hnode : Function.Injective node)
    (hell_deg : ell.natDegree ≤ 2 * (m - 1)) (hell : ∑ i, ell.eval (node i) = 1)
    (A : Adversary node N L) (hfalse : A.c₀ ≠ A.r * A.s ∨ ∃ j, A.z j ≠ A.x j * A.y j) :
    #{ω | ClaimTrue (claim node ell A L ω)} * (Fintype.card E - m)
      ≤ (1 + 2 * (m - 1) * L) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) := by
  have hDE : Fintype.card (Coin node) ≤ Fintype.card E := Fintype.card_subtype_le _
  have := union_bound (2 * (m - 1)) (fun ℓ ω => ClaimTrue (claim node ell A ℓ ω))
    (fun ρ => theta_step A.r A.s A.c₀ A.x A.y A.z hfalse)
    (fun ℓ h θ ρ a => by
      rw [claim_congr node ell A ℓ θ _ ρ (fun j hj => by
        rw [Function.update_of_ne]; intro hj'; rw [hj'] at hj; simp at hj)])
    (fun ℓ h θ ρ hf => claim_step node ell hm hnode hell_deg hell A ℓ h θ ρ hf) hDE
  exact (Nat.mul_le_mul_left _ (card_coin_ge node)).trans this

/-- **Lemma 2, `ε_prod`.** The fraction of coin choices under which a false claim passes is at
most `(1 + 2(m−1)L) / (|E| − m)`. -/
theorem product_check_eps {N L : ℕ} (hm : 0 < m) (hnode : Function.Injective node)
    (hmE : m < Fintype.card E)
    (hell_deg : ell.natDegree ≤ 2 * (m - 1)) (hell : ∑ i, ell.eval (node i) = 1)
    (A : Adversary node N L) (hfalse : A.c₀ ≠ A.r * A.s ∨ ∃ j, A.z j ≠ A.x j * A.y j) :
    (#{ω | ClaimTrue (claim node ell A L ω)} : ℚ)
        / Fintype.card ((Fin N → E) × (Fin L → Coin node))
      ≤ (1 + 2 * (m - 1) * L) / (Fintype.card E - m) := by
  have h := product_check_sound node ell hm hnode hell_deg hell A hfalse
  have hΩ : Fintype.card ((Fin N → E) × (Fin L → Coin node))
      = Fintype.card E ^ N * Fintype.card (Coin node) ^ L := by
    simp [Fintype.card_prod]
  have hpos : (0 : ℚ) < Fintype.card E - m := by
    have : (m : ℚ) < Fintype.card E := by exact_mod_cast hmE
    linarith
  have hΩpos : (0 : ℚ) < Fintype.card ((Fin N → E) × (Fin L → Coin node)) := by
    have : 0 < Fintype.card (Coin node) := lt_of_lt_of_le (by omega) (card_coin_ge node)
    have : Nonempty (Coin node) := Fintype.card_pos_iff.mp this
    exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hΩpos hpos, hΩ]
  push_cast
  have h' : ((#{ω | ClaimTrue (claim node ell A L ω)} * (Fintype.card E - m) : ℕ) : ℚ)
      ≤ (((1 + 2 * (m - 1) * L) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) : ℕ) : ℚ) :=
    by exact_mod_cast h
  push_cast [Nat.cast_sub hmE.le, Nat.cast_sub hm] at h'
  linarith

omit [Fintype E] [DecidableEq E] in
/-- The protocol's `ell`, the Lagrange basis polynomial of node `m` on `2m − 1` distinct
evaluation points whose first `m` are the nodes, satisfies the two hypotheses on `ell`. -/
theorem lagrange_ell (hm : 0 < m) (pts : Fin (2 * m - 1) → E) (hpts : Function.Injective pts)
    (hnode : ∀ i : Fin m, node i = pts ⟨i.val, by omega⟩) :
    (Lagrange.basis univ pts ⟨m - 1, by omega⟩).natDegree ≤ 2 * (m - 1) ∧
      ∑ i, (Lagrange.basis univ pts ⟨m - 1, by omega⟩).eval (node i) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Lagrange.natDegree_basis hpts.injOn (mem_univ _), card_univ, Fintype.card_fin]
    omega
  · rw [sum_eq_single ⟨m - 1, by omega⟩]
    · rw [hnode]
      exact Lagrange.eval_basis_self hpts.injOn (mem_univ _)
    · intro i _ hi
      rw [hnode]
      refine Lagrange.eval_basis_of_ne ?_ (mem_univ _)
      intro h; apply hi; ext; simp only [Fin.mk.injEq] at h; simp [h]
    · simp

end Protocol

/-! ### Lemma 8: inconsistent sharings are caught -/

section Lemma8

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] {H : Type*}

/-- A share vector over `F` (`F_q`), read coordinatewise in the extension `K` (the note's `E`). -/
def liftE (v : H → F) : H → K := fun h => algebraMap F K (v h)

/-- `W ⊗ K`: the `K`-span of the code `W ⊆ F^H` inside `K^H`. -/
def spanE (W : Submodule F (H → F)) : Submodule K (H → K) :=
  Submodule.span K (Set.image (liftE (K := K)) (W : Set (H → F)))

/-- **Descent.** A vector over `F` that lies in the `K`-span of an `F`-subspace `W` already lies
in `W`. (Apply an `F`-linear `π : K → F` with `π 1 = 1` coordinatewise.) -/
theorem mem_of_lift_mem_spanE (W : Submodule F (H → F)) (v : H → F)
    (hv : liftE (K := K) v ∈ spanE W) : v ∈ W := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F K, φ 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff F (1 : K)).mp hc)
  set π : Module.Dual F K := (φ 1)⁻¹ • φ with hπ
  have hπ1 : π 1 = 1 := by simp [hπ, hφ]
  have hπa : ∀ (e : K) (a : F), π (e * algebraMap F K a) = a * π e := by
    intro e a
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  let P : (H → K) → (H → F) := fun y h => π (y h)
  have key : ∀ y ∈ spanE (K := K) W, ∀ e : K, P (e • y) ∈ W := by
    intro y hy
    unfold spanE at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      intro e
      have : P (e • liftE w) = π e • w := by
        funext h; simp [P, liftE, hπa, mul_comm]
      rw [this]; exact W.smul_mem _ hw
    | zero =>
      intro e
      have : P (e • 0) = 0 := by funext h; simp [P]
      rw [this]; exact W.zero_mem
    | add x y _ _ hx hy =>
      intro e
      have : P (e • (x + y)) = P (e • x) + P (e • y) := by funext h; simp [P]
      rw [this]; exact W.add_mem (hx e) (hy e)
    | smul a x _ hx =>
      intro e
      rw [smul_smul]; exact hx (e * a)
  have := key _ hv 1
  have hP : P ((1 : K) • liftE v) = v := by
    funext h
    have := hπa 1 (v h)
    simpa [P, liftE, hπ1] using this
  exact hP ▸ this

theorem lift_notMem_spanE (W : Submodule F (H → F)) {v : H → F} (hv : v ∉ W) :
    liftE (K := K) v ∉ spanE W := fun h => hv (mem_of_lift_mem_spanE W v h)

/-- On any affine line `θ ↦ θ u + c` with direction `u ∉ S`, at most one point lies in `S`. -/
theorem line_subsingleton {M : Type*} [AddCommGroup M] [Module K M] (S : Submodule K M)
    {u : M} (hu : u ∉ S) (c : M) : {θ : K | θ • u + c ∈ S}.Subsingleton := by
  intro θ hθ θ' hθ'
  by_contra hne
  have hd : (θ - θ') • u ∈ S := by
    have := S.sub_mem hθ hθ'
    rwa [add_sub_add_right_eq_sub, ← sub_smul] at this
  apply hu
  have := S.smul_mem (θ - θ')⁻¹ hd
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this

/-- **Lemma 8 core.** If the honest share vector `v ∈ F^H` is off the code `W`, then for any
offset `c ∈ K^H`, at most one `θ ∈ K` puts `θ v + c` into `W ⊗ K`. -/
theorem inconsistent_caught (W : Submodule F (H → F)) {v : H → F} (hv : v ∉ W) (c : H → K) :
    {θ : K | θ • liftE v + c ∈ spanE W}.Subsingleton :=
  line_subsingleton _ (lift_notMem_spanE W hv) c

theorem inconsistent_caught_card [Fintype K] [DecidableEq K] [DecidableEq H] [Fintype H]
    (W : Submodule F (H → F)) [DecidablePred (· ∈ spanE (K := K) W)]
    {v : H → F} (hv : v ∉ W) (c : H → K) :
    #{θ : K | θ • liftE v + c ∈ spanE W} ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact inconsistent_caught W hv c ha hb

/-- **Lemma 8, item 2 (opening check).** Values `u_i ∈ F^H` are combined with coefficients
`θ ∈ K^ι`. If some `u_k ∉ W`, the combination `Σ θ_i u_i` lies in `W ⊗ K` for at most a
`1/|K|` fraction of `θ`. -/
theorem opening_check_caught {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
    (W : Submodule F (H → F)) [DecidablePred (· ∈ spanE (K := K) W)]
    (u : ι → H → F) (k : ι) (hk : u k ∉ W) :
    #{θ : ι → K | ∑ i, θ i • liftE (K := K) (u i) ∈ spanE W} * Fintype.card K
      ≤ Fintype.card K ^ Fintype.card ι := by
  refine (slice_count_pi (α := K) k _ 1 fun θ => ?_).trans (by rw [one_mul])
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have hsplit : ∀ a : K, ∑ i, Function.update θ k a i • liftE (K := K) (u i)
      = a • liftE (u k) + ∑ i ∈ univ.erase k, θ i • liftE (u i) := by
    intro a
    rw [← add_sum_erase _ _ (mem_univ k), Function.update_self]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hsplit] at ha hb
  exact inconsistent_caught W hk _ ha hb

/-- The note's `W`: share vectors at the honest points `x : H → F` that lie on a polynomial of
degree `≤ t`. -/
noncomputable def shareCode (x : H → F) (t : ℕ) : Submodule F (H → F) :=
  (degreeLT F (t + 1)).map (LinearMap.pi fun h => Polynomial.leval (x h))

theorem mem_shareCode (x : H → F) (t : ℕ) (v : H → F) :
    v ∈ shareCode x t ↔ ∃ p : F[X], p.degree < (t + 1 : ℕ) ∧ ∀ h, p.eval (x h) = v h := by
  simp only [shareCode, Submodule.mem_map, mem_degreeLT, funext_iff, LinearMap.pi_apply,
    Polynomial.leval_apply]

/-- **Lemma 8 core for the note's `W`.** If the honest shares of a sharing are not on one
degree-`≤ t` polynomial, at most one `θ ∈ K` makes `θ v + c` consistent (in `W ⊗ K`). -/
theorem inconsistent_sharing_caught (x : H → F) (t : ℕ) {v : H → F} (hv : v ∉ shareCode x t)
    (c : H → K) : {θ : K | θ • liftE v + c ∈ spanE (shareCode x t)}.Subsingleton :=
  inconsistent_caught _ hv c

end Lemma8

/-! ### Lemma 8, item 3: inconsistencies in the product check

Share vectors live in an `E`-module `V` (the honest share vectors `E^H`); the consistent ones form
a submodule `S` (`spanE W`). The check's local operations act on share vectors by the same
`E`-linear maps as on values (`compress_fst_eq`), so the final `X`, `Y`, `Z` share vectors are
`iterC` / `zchain` of the recorded ones. Item 1 says a final opening is passed only if its share
vector is in `S`; so the inconsistency survives iff all final share vectors are in `S`. -/

section Item3

/-! #### Counting helpers -/

omit [Field E] in
/-- If every `ρ`-fibre has `θ`-density at most `1/|E|`, so has the whole set. -/
theorem theta_fiber_count [Fintype E] [DecidableEq E] {N : ℕ} {R : Type*} [Fintype R]
    [DecidableEq R] (P : (Fin N → E) × R → Prop) [DecidablePred P]
    (h : ∀ ρ, #{θ | P (θ, ρ)} * Fintype.card E ≤ Fintype.card E ^ N) :
    #{ω | P ω} * Fintype.card E ≤ Fintype.card E ^ N * Fintype.card R := by
  have : #({ω | P ω} : Finset ((Fin N → E) × R))
      = ∑ ρ : R, #({θ | P (θ, ρ)} : Finset (Fin N → E)) := by
    rw [card_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun ρ _ => ?_
    rw [card_filter]
  rw [this, sum_mul]
  calc ∑ ρ : R, #{θ | P (θ, ρ)} * Fintype.card E
      ≤ ∑ _ρ : R, Fintype.card E ^ N := sum_le_sum fun ρ _ => h ρ
    _ = _ := by simp [mul_comm]

omit [Field E] in
/-- One level of a union bound: if `Sℓ` is fixed before `ρ_ℓ` is opened and, whenever it holds,
`T'` holds for at most `d` values of `ρ_ℓ`, then `#{Sℓ ∧ T'} · |D| ≤ d · |Ω|`. -/
theorem step_count [Fintype E] [DecidableEq E] {D : Type*} [Fintype D] [DecidableEq D]
    {N L : ℕ} (d ℓ : ℕ) (hℓ : ℓ < L) (Sℓ T' : (Fin N → E) × (Fin L → D) → Prop)
    [DecidablePred Sℓ] [DecidablePred T']
    (hcausal : ∀ θ ρ a, Sℓ (θ, Function.update ρ ⟨ℓ, hℓ⟩ a) ↔ Sℓ (θ, ρ))
    (hstep : ∀ θ ρ, Sℓ (θ, ρ) → #{a | T' (θ, Function.update ρ ⟨ℓ, hℓ⟩ a)} ≤ d) :
    #{ω | Sℓ ω ∧ T' ω} * Fintype.card D
      ≤ d * (Fintype.card E ^ N * Fintype.card D ^ L) := by
  have hΩ : Fintype.card ((Fin N → E) × (Fin L → D))
      = Fintype.card E ^ N * Fintype.card D ^ L := by
    simp [Fintype.card_prod]
  rw [← hΩ]
  refine slice_count (fun ω => ω.2 ⟨ℓ, hℓ⟩)
    (fun ω a => (ω.1, Function.update ω.2 ⟨ℓ, hℓ⟩ a)) ?_ ?_ ?_ _ d ?_
  · intro ω; simp
  · intro ω a; simp
  · intro ω a b; simp
  · intro ω
    by_cases h : Sℓ ω
    · refine le_trans (card_le_card ?_) (hstep ω.1 ω.2 h)
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact ha.2
    · calc _ = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro a _
            simp [hcausal, h]
        _ ≤ d := Nat.zero_le _

omit [Field E] in
/-- The covering behind every chain argument: a claim true at the end was true at the start
or turned true at some level. -/
theorem cover_chain [Fintype E] [DecidableEq E] {D : Type*} [Fintype D] [DecidableEq D]
    {N L : ℕ} (T : ℕ → (Fin N → E) × (Fin L → D) → Prop) [∀ ℓ, DecidablePred (T ℓ)] :
    #{ω | T L ω} ≤ #{ω | T 0 ω} + ∑ ℓ ∈ range L, #{ω | ¬ T ℓ ω ∧ T (ℓ + 1) ω} := by
  induction L with
  | zero => simp
  | succ L ih => ?_
  -- `ih` is about a different sample space; redo the induction on the level instead.
  · clear ih
    have key : ∀ L' ≤ L + 1, #{ω | T L' ω}
        ≤ #{ω | T 0 ω} + ∑ ℓ ∈ range L', #{ω | ¬ T ℓ ω ∧ T (ℓ + 1) ω} := by
      intro L' _
      induction L' with
      | zero => simp
      | succ L' ih' =>
        rw [sum_range_succ, ← add_assoc]
        refine le_trans (card_le_card ?_)
          ((card_union_le _ _).trans (Nat.add_le_add_right (ih' (by omega)) _))
        intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω
        by_cases h : T L' ω
        · exact mem_union_left _ (by simp [h])
        · exact mem_union_right _ (by simp [h, hω])
    exact key (L + 1) le_rfl

/-! #### One level: a nonzero off-code part survives for few `ρ` -/

variable [Fintype E] [DecidableEq E] {m : ℕ} (node : Fin m → E)
variable {V : Type*} [AddCommGroup V] [Module E V]

theorem card_root_coin {P : E[X]} (hP : P ≠ 0) {k : ℕ} (hk : P.natDegree ≤ k) :
    #{a : Coin node | P.eval a.1 = 0} ≤ k := by
  refine le_trans ?_ hk
  rw [← card_map (Function.Embedding.subtype _)]
  apply card_le_degree_of_subset_roots
  intro x hx
  rw [Finset.mem_val, mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  simp only [mem_filter, mem_univ, true_and] at ha
  rw [mem_roots hP, IsRoot, Function.Embedding.coe_subtype, ha]

omit [Fintype E] [DecidableEq E] in
theorem interp_eval_sum {K : ℕ} (q : Fin K → E) (v : Fin K → E) (a : E) :
    (interp q v).eval a = ∑ i, v i * (Lagrange.basis univ q i).eval a := by
  simp [interp, Lagrange.interpolate_apply, eval_finsetSum]

/-- **One level, share vectors.** `K` distinct points `q`, share vectors `w`, one of them off
`S`. Then `Σᵢ Lᵢ(ρ) wᵢ ∈ S` for at most `K − 1` values `ρ ∉ {nodes}`. (A linear functional
vanishing on `S` and not at `w_{i₀}` turns this into a nonzero scalar polynomial of degree
`≤ K − 1`.) -/
theorem level_count (S : Submodule E V) [DecidablePred (· ∈ S)] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (q : κ → E) (hq : Function.Injective q)
    (w : κ → V) (i₀ : κ) (hw : w i₀ ∉ S) :
    #{a : Coin node | ∑ i, (Lagrange.basis univ q i).eval a.1 • w i ∈ S}
      ≤ Fintype.card κ - 1 := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  have hfS : ∀ v ∈ S, f v = 0 := by
    intro v hv
    have : f v ∈ S.map f := Submodule.mem_map_of_mem hv
    rw [hmap] at this
    simpa using this
  set P := Lagrange.interpolate univ q (fun i => f (w i)) with hPdef
  have hP : P ≠ 0 := by
    intro h0
    apply hf
    rw [← Lagrange.eval_interpolate_at_node (fun i => f (w i)) hq.injOn (mem_univ i₀), ← hPdef,
      h0, eval_zero]
  have hdeg : P.natDegree ≤ Fintype.card κ - 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · have := Lagrange.degree_interpolate_lt (s := univ) (r := fun i => f (w i)) hq.injOn
      rw [card_univ] at this
      have := (natDegree_lt_iff_degree_lt h0).mpr this
      omega
  refine le_trans (card_le_card ?_) (card_root_coin node hP hdeg)
  intro a ha
  simp only [mem_filter, mem_univ, true_and] at ha ⊢
  rw [hPdef, Lagrange.interpolate_apply, eval_finsetSum, ← hfS _ ha, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, eval_mul, eval_C, mul_comm]

/-! #### The `X` and `Y` side: iterated local compression of share vectors -/

/-- The Lagrange basis values `L_i(ρ)` on the nodes. -/
noncomputable def lag (ρ : E) (i : Fin m) : E := (Lagrange.basis univ node i).eval ρ

omit [Fintype E] [DecidableEq E] in
theorem lag_ne_zero (hnode : Function.Injective node) {ρ : E} (hρ : ∀ i, node i ≠ ρ)
    (i : Fin m) : lag node ρ i ≠ 0 := by
  unfold lag
  rw [Lagrange.eval_basis_not_at_node (mem_univ i) (fun h => hρ i h.symm)]
  refine mul_ne_zero (Lagrange.eval_nodal_not_at_node fun j _ h => hρ j h.symm)
    (mul_ne_zero (Lagrange.nodalWeight_ne_zero hnode.injOn (mem_univ i))
      (inv_ne_zero (sub_ne_zero.mpr fun h => hρ i h.symm)))

/-- One compression level applied to share vectors: the parties compute
`f(ρ)_k = Σᵢ Lᵢ(ρ) · part_i[k]` locally. -/
noncomputable def compressVec {n : ℕ} (U : Fin n → V) (ρ : E) : Fin (nextSize m n) → V :=
  fun k => ∑ i, lag node ρ i • part m (nextSize m n) U i k

omit [Fintype E] [DecidableEq E] in
/-- On values (`V = E`) this is exactly the `X` (and `Y`) component of `compress`. -/
theorem compress_fst_eq (ell : E[X]) {n : ℕ} (c : (Fin n → E) × (Fin n → E) × E) (p : E[X])
    (ρ : E) : (compress node ell c p ρ).1 = compressVec node c.1 ρ := by
  funext k
  simp [compress, compressVec, interp_eval_sum, lag, mul_comm]

omit [Fintype E] [DecidableEq E] in
theorem compressVec_add {n : ℕ} (U U' : Fin n → V) (ρ : E) :
    compressVec node (U + U') ρ = compressVec node U ρ + compressVec node U' ρ := by
  funext k
  simp only [compressVec, Pi.add_apply, ← sum_add_distrib, ← smul_add]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  unfold part; split_ifs <;> simp

omit [Fintype E] [DecidableEq E] in
theorem compressVec_smul {n : ℕ} (c : E) (U : Fin n → V) (ρ : E) :
    compressVec node (c • U) ρ = c • compressVec node U ρ := by
  funext k
  simp only [compressVec, Pi.smul_apply, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_comm]
  congr 1
  unfold part; split_ifs <;> simp

omit [Fintype E] [DecidableEq E] in
theorem compressVec_mem (S : Submodule E V) {n : ℕ} (U : Fin n → V) (hU : ∀ p, U p ∈ S)
    (ρ : E) (k : Fin (nextSize m n)) : compressVec node U ρ k ∈ S := by
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  unfold part; split_ifs
  · exact hU _
  · exact S.zero_mem

theorem div_mod_parts {n d : ℕ} (hn : n ≤ m * d) (p : Fin n) :
    ∃ (i : Fin m) (k : Fin d), i.val * d + k.val = p.val ∧
      ∀ (i' : Fin m) (k' : Fin d), i'.val * d + k'.val = p.val → i' = i ∧ k' = k := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; have := p.isLt; simp at hn; omega
    · exact h
  refine ⟨⟨p.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (lt_of_lt_of_le p.isLt hn)⟩,
    ⟨p.val % d, Nat.mod_lt _ hd⟩, Nat.div_add_mod' p.val d, ?_⟩
  intro i' k' h
  have h1 : (k'.val + i'.val * d) / d = i'.val := by
    rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt k'.isLt, zero_add]
  have h2 : (k'.val + i'.val * d) % d = k'.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k'.isLt]
  constructor
  · ext; simp only; rw [← h, add_comm, h1]
  · ext; simp only; rw [← h, add_comm, h2]

omit [Fintype E] [DecidableEq E] in
theorem compressVec_single (hm : 0 < m) {n : ℕ} (p : Fin n) (v : V) (ρ : E) :
    ∃ (i : Fin m) (k : Fin (nextSize m n)),
      compressVec node (Pi.single p v) ρ = Pi.single k (lag node ρ i • v) := by
  classical
  obtain ⟨i, k, hik, huniq⟩ := div_mod_parts (le_mul_nextSize hm n) p
  refine ⟨i, k, ?_⟩
  have hpart : ∀ i' k', part m (nextSize m n) (Pi.single p v) i' k'
      = if i' = i ∧ k' = k then v else 0 := by
    intro i' k'
    unfold part
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hik]
    · rw [Pi.single_apply, ite_eq_right_iff.mpr]
      intro h; exact absurd (huniq i' k' (congrArg Fin.val h)) h2
    · obtain ⟨rfl, rfl⟩ := h2
      exact absurd (hik ▸ p.isLt) h1
    · rfl
  funext k'
  simp only [compressVec, hpart]
  by_cases hk : k' = k
  · subst hk; simp
  · simp [hk]

/-- Iterated compression of a vector of share vectors, level by level. -/
noncomputable def iterC {n₀ L : ℕ} (U₀ : Fin n₀ → V) :
    (ℓ : ℕ) → (Fin L → Coin node) → (Fin (sz m n₀ ℓ) → V)
  | 0, _ => U₀
  | ℓ + 1, ρ => if h : ℓ < L then compressVec node (iterC U₀ ℓ ρ) (ρ ⟨ℓ, h⟩).1 else 0

omit [Fintype E] [DecidableEq E] in
theorem iterC_succ {n₀ L : ℕ} (U₀ : Fin n₀ → V) (ℓ : ℕ) (h : ℓ < L) (ρ : Fin L → Coin node) :
    iterC node U₀ (ℓ + 1) ρ = compressVec node (iterC node U₀ ℓ ρ) (ρ ⟨ℓ, h⟩).1 := by
  simp only [iterC]
  exact dite_eq_left_of_eq_true (eq_true h)

omit [Fintype E] [DecidableEq E] in
theorem iterC_succ_of_ge {n₀ L : ℕ} (U₀ : Fin n₀ → V) (ℓ : ℕ) (h : ¬ ℓ < L)
    (ρ : Fin L → Coin node) : iterC node U₀ (ℓ + 1) ρ = 0 := by
  simp only [iterC]
  exact dite_eq_right_of_eq_false (eq_false h)

omit [Fintype E] [DecidableEq E] in
theorem iterC_congr {n₀ L : ℕ} (U₀ : Fin n₀ → V) (ℓ : ℕ) (ρ ρ' : Fin L → Coin node)
    (hρ : ∀ j : Fin L, j.val < ℓ → ρ j = ρ' j) : iterC node U₀ ℓ ρ = iterC node U₀ ℓ ρ' := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    by_cases h : ℓ < L
    · rw [iterC_succ node U₀ ℓ h, iterC_succ node U₀ ℓ h, ih (fun j hj => hρ j (by omega)),
        hρ ⟨ℓ, h⟩ (by simp)]
    · rw [iterC_succ_of_ge node U₀ ℓ h, iterC_succ_of_ge node U₀ ℓ h]

omit [Fintype E] [DecidableEq E] in
theorem iterC_add {n₀ L : ℕ} (U U' : Fin n₀ → V) (ℓ : ℕ) (ρ : Fin L → Coin node) :
    iterC node (U + U') ℓ ρ = iterC node U ℓ ρ + iterC node U' ℓ ρ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    by_cases h : ℓ < L
    · rw [iterC_succ node _ ℓ h, iterC_succ node _ ℓ h, iterC_succ node _ ℓ h, ih,
        compressVec_add]
      rfl
    · rw [iterC_succ_of_ge node _ ℓ h, iterC_succ_of_ge node _ ℓ h,
        iterC_succ_of_ge node _ ℓ h, add_zero]

omit [Fintype E] [DecidableEq E] in
theorem iterC_smul {n₀ L : ℕ} (c : E) (U : Fin n₀ → V) (ℓ : ℕ) (ρ : Fin L → Coin node) :
    iterC node (c • U) ℓ ρ = c • iterC node U ℓ ρ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    by_cases h : ℓ < L
    · rw [iterC_succ node _ ℓ h, iterC_succ node _ ℓ h, ih, compressVec_smul]
      rfl
    · rw [iterC_succ_of_ge node _ ℓ h, iterC_succ_of_ge node _ ℓ h, smul_zero]

omit [Fintype E] [DecidableEq E] in
theorem iterC_mem (S : Submodule E V) {n₀ L : ℕ} (U : Fin n₀ → V) (hU : ∀ p, U p ∈ S)
    (ℓ : ℕ) (ρ : Fin L → Coin node) (k : Fin (sz m n₀ ℓ)) : iterC node U ℓ ρ k ∈ S := by
  induction ℓ with
  | zero => exact hU k
  | succ ℓ ih =>
    by_cases h : ℓ < L
    · rw [iterC_succ node _ ℓ h]; exact compressVec_mem node S _ ih _ k
    · rw [iterC_succ_of_ge node _ ℓ h]; exact S.zero_mem

omit [Fintype E] [DecidableEq E] in
/-- A single share vector is carried to a single position with a product of Lagrange values,
which is nonzero because no `ρ_ℓ` is a node: the coefficient `a_j(ρ)` of the note. -/
theorem iterC_single (hm : 0 < m) (hnode : Function.Injective node) {n₀ L : ℕ}
    (ρ : Fin L → Coin node) (p : Fin n₀) (v : V) :
    ∀ ℓ ≤ L, ∃ a : E, a ≠ 0 ∧ ∃ k, iterC node (Pi.single p v) ℓ ρ = Pi.single k (a • v) := by
  intro ℓ hℓ
  induction ℓ with
  | zero => exact ⟨1, one_ne_zero, p, by rw [one_smul]; rfl⟩
  | succ ℓ ih =>
    have h : ℓ < L := by omega
    obtain ⟨a, ha, k, hk⟩ := ih (by omega)
    rw [iterC_succ node _ ℓ h, hk]
    obtain ⟨i, k', hk'⟩ := compressVec_single node hm k (a • v) (ρ ⟨ℓ, h⟩).1
    exact ⟨lag node (ρ ⟨ℓ, h⟩).1 i * a, mul_ne_zero (lag_ne_zero node hnode (ρ ⟨ℓ, h⟩).2 i) ha,
      k', by rw [hk', mul_smul]; rfl⟩

/-- One level for `Y`: if the share vectors before a level are not all consistent, all of
them after it are consistent for at most `m − 1` values of `ρ`. -/
theorem compressVec_count (S : Submodule E V) [DecidablePred (· ∈ S)] (hm : 0 < m) (hnode : Function.Injective node)
    {n : ℕ} (U : Fin n → V) (p : Fin n) (hp : U p ∉ S) :
    #{a : Coin node | ∀ k, compressVec node U a.1 k ∈ S} ≤ m - 1 := by
  obtain ⟨i, k, hik, -⟩ := div_mod_parts (le_mul_nextSize hm n) p
  have hpart : part m (nextSize m n) U i k = U p := by
    unfold part; rw [dite_eq_left_of_eq_true (eq_true (hik ▸ p.isLt))]
    exact congrArg U (Fin.ext hik)
  refine le_trans (card_le_card ?_)
    ((level_count node S node hnode (fun i' => part m (nextSize m n) U i' k) i
      (hpart ▸ hp)).trans (by simp))
  intro a ha
  simp only [mem_filter, mem_univ, true_and] at ha ⊢
  exact ha k

omit [Fintype E] [DecidableEq E] in
theorem cons_update {N : ℕ} (r : V) (x : Fin N → V) (θ : Fin N → E) (j : Fin N) (a : E) :
    (Fin.cons r (fun i => Function.update θ j a i • x i) : Fin (N + 1) → V)
      = (Fin.cons r (fun i => Function.update θ j 0 i • x i) : Fin (N + 1) → V)
        + a • (Pi.single j.succ (x j) : Fin (N + 1) → V) := by
  funext p
  refine Fin.cases ?_ (fun i => ?_) p
  · simp [(Fin.succ_ne_zero j).symm]
  · by_cases h : i = j
    · subst h; simp
    · simp [h]

omit [Fintype E] [DecidableEq E] in
theorem cons_split {N : ℕ} (r : V) (u : Fin N → V) :
    (Fin.cons r u : Fin (N + 1) → V) = Pi.single 0 r + (Fin.cons 0 u : Fin (N + 1) → V) := by
  funext p
  refine Fin.cases ?_ (fun i => ?_) p
  · simp
  · simp [Fin.succ_ne_zero]

omit [Fintype E] [DecidableEq E] in
theorem single_notMem_pi (S : Submodule E V) {n : ℕ} (k : Fin n) {a : E} (ha : a ≠ 0) {v : V}
    (hv : v ∉ S) : Pi.single k (a • v) ∉ Submodule.pi Set.univ (fun _ : Fin n => S) := by
  intro h
  have h1 := (Submodule.mem_pi.mp h) k (Set.mem_univ _)
  simp only [Pi.single_eq_same] at h1
  apply hv
  have := S.smul_mem a⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this

omit [Fintype E] [DecidableEq E] in
theorem mem_pi_iff (S : Submodule E V) {n : ℕ} (U : Fin n → V) :
    U ∈ Submodule.pi Set.univ (fun _ : Fin n => S) ↔ ∀ k, U k ∈ S := by
  simp [Submodule.mem_pi]

/-- **Lemma 8, item 3, `X` side.** The final `X` share vector is
`a_0(ρ) r + Σ_j θ_j a_j(ρ) x_j` (`iterC` of `X = (r, θ_j x_j)`). If `r` or some `x_j` is
inconsistent, the final `X` is consistent for at most a `1/|E|` fraction of `(θ, ρ)`. -/
theorem item3_X (S : Submodule E V) [DecidablePred (· ∈ S)] (hm : 0 < m)
    (hnode : Function.Injective node) {N L : ℕ} (r : V) (x : Fin N → V)
    (hx : r ∉ S ∨ ∃ j, x j ∉ S) :
    #{ω : (Fin N → E) × (Fin L → Coin node) |
        ∀ k, iterC node (Fin.cons r (fun j => ω.1 j • x j) : Fin (N + 1) → V) L ω.2 k ∈ S}
      * Fintype.card E ≤ Fintype.card E ^ N * Fintype.card (Coin node) ^ L := by
  have hR : Fintype.card (Fin L → Coin node) = Fintype.card (Coin node) ^ L := by simp
  rw [← hR]
  refine theta_fiber_count _ fun ρ => ?_
  set Spi := Submodule.pi Set.univ (fun _ : Fin (sz m (N + 1) L) => S)
  by_cases hj : ∃ j, x j ∉ S
  · obtain ⟨j, hj⟩ := hj
    refine (slice_count_pi (α := E) j _ 1 fun θ => ?_).trans (by simp)
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨c, hc, k, hk⟩ := iterC_single node hm hnode ρ j.succ (x j) L le_rfl
    have hu : iterC node (Pi.single j.succ (x j)) L ρ ∉ Spi := hk ▸ single_notMem_pi S k hc hj
    have key : ∀ a, iterC node (Fin.cons r (fun i => Function.update θ j a i • x i) :
        Fin (N + 1) → V) L ρ = a • iterC node (Pi.single j.succ (x j)) L ρ
          + iterC node (Fin.cons r (fun i => Function.update θ j 0 i • x i) :
            Fin (N + 1) → V) L ρ := by
      intro a; rw [cons_update, iterC_add, iterC_smul]; exact add_comm _ _
    apply line_subsingleton Spi hu
    · show _ ∈ Spi; rw [← key, mem_pi_iff]; exact ha
    · show _ ∈ Spi; rw [← key, mem_pi_iff]; exact hb
  · push Not at hj
    have hr := hx.resolve_right (by push Not; exact hj)
    obtain ⟨c, hc, k, hk⟩ := iterC_single node hm hnode ρ (0 : Fin (N + 1)) r L le_rfl
    have : ({θ : Fin N → E | ∀ k, iterC node (Fin.cons r (fun j => θ j • x j) :
        Fin (N + 1) → V) L ρ k ∈ S} : Finset (Fin N → E)) = ∅ := by
      ext θ
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hall
      have hrest : ∀ k', iterC node (Fin.cons 0 (fun j => θ j • x j) : Fin (N + 1) → V) L ρ k'
          ∈ S := by
        refine iterC_mem node S _ (fun p => ?_) L ρ
        refine Fin.cases ?_ (fun i => ?_) p
        · simp
        · simpa using S.smul_mem (θ i) (hj i)
      apply single_notMem_pi S k hc hr
      rw [← hk, mem_pi_iff]
      intro k'
      have h1 := hall k'
      rw [cons_split, iterC_add] at h1
      have := S.sub_mem h1 (hrest k')
      simpa using this
    rw [this]; simp

/-- **Lemma 8, item 3, `Y` side.** `Y = (s, y_j)` carries no `θ`. If `s` or some `y_j` is
inconsistent, the final `Y` is consistent for at most `(m − 1) L` of every `|E ∖ nodes|`
choices: `#{…} · |E ∖ nodes| ≤ (m−1) L · |Ω|`. This is the note's `L(m−1)/(|E|−m)`
Schwartz–Zippel bound, proved level by level (a nonzero off-code part survives one level
for at most `m − 1` values of `ρ_ℓ`) instead of through the tensor basis `b_j(ρ)`. -/
theorem item3_Y (S : Submodule E V) [DecidablePred (· ∈ S)] (hm : 0 < m)
    (hnode : Function.Injective node) {N L : ℕ} (s : V) (y : Fin N → V)
    (hy : s ∉ S ∨ ∃ j, y j ∉ S) :
    #{ω : (Fin N → E) × (Fin L → Coin node) |
        ∀ k, iterC node (Fin.cons s y : Fin (N + 1) → V) L ω.2 k ∈ S} * Fintype.card (Coin node)
      ≤ (m - 1) * L * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) := by
  set Y₀ : Fin (N + 1) → V := Fin.cons s y
  have hcov := cover_chain (E := E) (D := Coin node) (N := N) (L := L)
    (fun ℓ ω => ∀ k, iterC node Y₀ ℓ ω.2 k ∈ S)
  have h0 : #({ω | ∀ k, iterC node Y₀ 0 ω.2 k ∈ S} :
      Finset ((Fin N → E) × (Fin L → Coin node))) = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro ω _ hall
    have hall' : ∀ p : Fin (N + 1), Y₀ p ∈ S := hall
    rcases hy with hs | ⟨j, hj⟩
    · exact hs (by simpa [Y₀] using hall' 0)
    · exact hj (by simpa [Y₀] using hall' j.succ)
  rw [h0, zero_add] at hcov
  calc _ ≤ (∑ ℓ ∈ range L, #({ω | ¬ (∀ k, iterC node Y₀ ℓ ω.2 k ∈ S) ∧
          ∀ k, iterC node Y₀ (ℓ + 1) ω.2 k ∈ S} :
            Finset ((Fin N → E) × (Fin L → Coin node)))) * Fintype.card (Coin node) :=
        Nat.mul_le_mul_right _ hcov
    _ = ∑ ℓ ∈ range L, #({ω | ¬ (∀ k, iterC node Y₀ ℓ ω.2 k ∈ S) ∧
          ∀ k, iterC node Y₀ (ℓ + 1) ω.2 k ∈ S} :
            Finset ((Fin N → E) × (Fin L → Coin node))) * Fintype.card (Coin node) := sum_mul ..
    _ ≤ ∑ _ℓ ∈ range L, (m - 1) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) := by
        refine sum_le_sum fun ℓ hℓ => ?_
        have hℓ' : ℓ < L := mem_range.mp hℓ
        have hagree : ∀ (ρ : Fin L → Coin node) a (j : Fin L), j.val < ℓ →
            Function.update ρ ⟨ℓ, hℓ'⟩ a j = ρ j := by
          intro ρ a j hj
          rw [Function.update_of_ne]; intro hj'; rw [hj'] at hj; simp at hj
        refine step_count (m - 1) ℓ hℓ' _ _ ?_ ?_
        · intro θ ρ a
          simp only
          rw [iterC_congr node Y₀ ℓ _ ρ (hagree ρ a)]
        · intro θ ρ hnot
          push Not at hnot
          obtain ⟨p, hp⟩ := hnot
          refine le_trans (card_le_card ?_) (compressVec_count node S hm hnode _ p hp)
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha ⊢
          intro k
          have := ha k
          rw [iterC_succ node Y₀ ℓ hℓ', Function.update_self,
            iterC_congr node Y₀ ℓ _ ρ (hagree ρ a)] at this
          exact this
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

/-! #### The `Z` side -/

omit [Fintype E] [DecidableEq E] in
/-- **Combination for `Z`.** If `c₀` or some `z_j` is inconsistent, `c₀ + Σ θ_j z_j` is
consistent for at most a `1/|E|` fraction of `θ`. -/
theorem affine_count [Fintype E] [DecidableEq E] (S : Submodule E V) [DecidablePred (· ∈ S)]
    {N : ℕ} (c₀ : V) (z : Fin N → V) (hz : c₀ ∉ S ∨ ∃ j, z j ∉ S) :
    #{θ : Fin N → E | c₀ + ∑ j, θ j • z j ∈ S} * Fintype.card E ≤ Fintype.card E ^ N := by
  by_cases hj : ∃ j, z j ∉ S
  · obtain ⟨k, hk⟩ := hj
    refine (slice_count_pi (α := E) k _ 1 fun θ => ?_).trans (by simp)
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have key : ∀ a, c₀ + ∑ j, Function.update θ k a j • z j
        = a • z k + (c₀ + ∑ j ∈ univ.erase k, θ j • z j) := by
      intro a
      rw [← add_sum_erase _ _ (mem_univ k), Function.update_self]
      have : ∑ j ∈ univ.erase k, Function.update θ k a j • z j
          = ∑ j ∈ univ.erase k, θ j • z j :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [this]; abel
    rw [key] at ha hb
    exact line_subsingleton S hk _ ha hb
  · push Not at hj
    have hc := hz.resolve_right (by push Not; exact hj)
    have : ({θ : Fin N → E | c₀ + ∑ j, θ j • z j ∈ S} : Finset (Fin N → E)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro θ _ h
      apply hc
      have hs : ∑ j, θ j • z j ∈ S := S.sum_mem fun j _ => S.smul_mem (θ j) (hj j)
      have := S.sub_mem h hs
      simpa using this
    rw [this]; simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (pts : ι → E) (last : ι) (nodeIdx : Finset ι)

/-- The `2m − 1` share vectors interpolated at one level: the parties' `h(i)` (`hv i`), except
that `h(m)` (index `last`) is `Z − Σ_{i<m} h(i)`, computed locally. `nodeIdx` is the set of the
first `m` points `1, …, m`. -/
def wfix (Z : V) (hv : ι → V) : ι → V :=
  hv + Pi.single last (Z - ∑ i ∈ nodeIdx, hv i)

omit [Fintype E] [DecidableEq E] [Fintype ι] in
/-- If `π(Z_{ℓ−1}) ≠ 0` or some `π(h(i)) ≠ 0` (`i ≠ m`), then some `w_i` is off the code. -/
theorem wfix_notMem (S : Submodule E V) (hlast : last ∈ nodeIdx) (Z : V) (hv : ι → V)
    (h : Z ∉ S ∨ ∃ i ≠ last, hv i ∉ S) : ∃ i, wfix last nodeIdx Z hv i ∉ S := by
  by_contra hall
  push Not at hall
  have hother : ∀ i, i ≠ last → hv i ∈ S := fun i hi => by
    simpa [wfix, Pi.single_apply, hi] using hall i
  have hZ := h.resolve_right (by push Not; exact hother)
  apply hZ
  have hl : wfix last nodeIdx Z hv last = Z - ∑ i ∈ nodeIdx.erase last, hv i := by
    simp only [wfix, Pi.add_apply, Pi.single_eq_same]
    rw [← add_sum_erase _ _ hlast]; abel
  have hs : ∑ i ∈ nodeIdx.erase last, hv i ∈ S :=
    S.sum_mem fun i hi => hother i (ne_of_mem_erase hi)
  have := S.add_mem (hall last) hs
  rwa [hl, sub_add_cancel] at this

/-- The final `Z` share vector, level by level: `Z_ℓ = Σᵢ Lᵢ(ρ_ℓ) w_i`, with `w = wfix` of the
adversary's `h` share vectors `hsh ℓ θ ρ` (chosen after `θ` and the earlier coins). -/
noncomputable def zchain {N L : ℕ} (c₀ : V) (z : Fin N → V)
    (hsh : ℕ → (Fin N → E) → (Fin L → Coin node) → ι → V) :
    ℕ → (Fin N → E) × (Fin L → Coin node) → V
  | 0, ω => c₀ + ∑ j, ω.1 j • z j
  | ℓ + 1, ω =>
    if h : ℓ < L then
      ∑ i, (Lagrange.basis univ pts i).eval (ω.2 ⟨ℓ, h⟩).1 •
        wfix last nodeIdx (zchain c₀ z hsh ℓ ω) (hsh ℓ ω.1 ω.2) i
    else 0

omit [Fintype E] [DecidableEq E] in
theorem zchain_congr {N L : ℕ} (c₀ : V) (z : Fin N → V)
    (hsh : ℕ → (Fin N → E) → (Fin L → Coin node) → ι → V)
    (hcausal : ∀ ℓ θ ρ ρ', (∀ j : Fin L, j.val < ℓ → ρ j = ρ' j) → hsh ℓ θ ρ = hsh ℓ θ ρ')
    (ℓ : ℕ) (θ : Fin N → E) (ρ ρ' : Fin L → Coin node)
    (hρ : ∀ j : Fin L, j.val < ℓ → ρ j = ρ' j) :
    zchain node pts last nodeIdx c₀ z hsh ℓ (θ, ρ) = zchain node pts last nodeIdx c₀ z hsh ℓ (θ, ρ') := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    simp only [zchain]
    split_ifs with h
    · rw [ih (fun j hj => hρ j (by omega)), hcausal ℓ θ ρ ρ' (fun j hj => hρ j (by omega)),
        hρ ⟨ℓ, h⟩ (by simp)]
    · rfl

/-- **Lemma 8, item 3, `Z` side.** Suppose `c₀` or some `z_j` is inconsistent, or the
adversary makes some `h(i)` (`i ≠ m`) inconsistent at some level. Then the final `Z` is
consistent for at most `1/|E| + (K−1) L/|E ∖ nodes|` of the coins, where `K = 2m − 1` is the
number of interpolation points: `#{…} · |E ∖ nodes| ≤ (1 + (K − 1) L) · |Ω|`. -/
theorem item3_Z (S : Submodule E V) [DecidablePred (· ∈ S)] (hpts : Function.Injective pts)
    (hlast : last ∈ nodeIdx) {N L : ℕ} (c₀ : V) (z : Fin N → V)
    (hsh : ℕ → (Fin N → E) → (Fin L → Coin node) → ι → V)
    (hcausal : ∀ ℓ θ ρ ρ', (∀ j : Fin L, j.val < ℓ → ρ j = ρ' j) → hsh ℓ θ ρ = hsh ℓ θ ρ') :
    #{ω : (Fin N → E) × (Fin L → Coin node) |
        ((c₀ ∉ S ∨ ∃ j, z j ∉ S) ∨ ∃ ℓ : Fin L, ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S) ∧
        zchain node pts last nodeIdx c₀ z hsh L ω ∈ S} * Fintype.card (Coin node)
      ≤ (1 + (Fintype.card ι - 1) * L) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) := by
  classical
  set Zc := zchain node pts last nodeIdx c₀ z hsh with hZc
  set init : Prop := c₀ ∉ S ∨ ∃ j, z j ∉ S with hinit
  set inc : ℕ → (Fin N → E) × (Fin L → Coin node) → Prop :=
    fun ℓ ω => ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S with hinc
  have key : ∀ L' ≤ L, #({ω | (init ∨ ∃ ℓ, ℓ < L' ∧ inc ℓ ω) ∧ Zc L' ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node)))
      ≤ #({ω | init ∧ Zc 0 ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node)))
        + ∑ ℓ ∈ range L', #({ω | (Zc ℓ ω ∉ S ∨ inc ℓ ω) ∧ Zc (ℓ + 1) ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node))) := by
    intro L' _
    induction L' with
    | zero =>
      refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      refine ⟨hω.1.resolve_right ?_, hω.2⟩
      rintro ⟨ℓ, hℓ, -⟩; omega
    | succ L' ih =>
      rw [sum_range_succ, ← add_assoc]
      refine le_trans (card_le_card ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_right (ih (by omega)) _))
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      by_cases hS : Zc L' ω ∉ S ∨ inc L' ω
      · exact mem_union_right _ (by simp only [mem_filter, mem_univ, true_and]; exact ⟨hS, hω.2⟩)
      · push Not at hS
        refine mem_union_left _ ?_
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨?_, hS.1⟩
        rcases hω.1 with h | ⟨ℓ, hℓ, hinc⟩
        · exact Or.inl h
        · refine Or.inr ⟨ℓ, ?_, hinc⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with h | h
          · exact h
          · subst h; exact absurd hinc hS.2
  have hsub : ({ω | ((c₀ ∉ S ∨ ∃ j, z j ∉ S) ∨ ∃ ℓ : Fin L, ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S) ∧
        Zc L ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node)))
      ⊆ ({ω | (init ∨ ∃ ℓ, ℓ < L ∧ inc ℓ ω) ∧ Zc L ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node))) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    refine ⟨?_, hω.2⟩
    rcases hω.1 with h | ⟨ℓ, hℓ⟩
    · exact Or.inl h
    · exact Or.inr ⟨ℓ.val, ℓ.isLt, hℓ⟩
  have h0 : #({ω | init ∧ Zc 0 ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node))) * Fintype.card E
      ≤ Fintype.card E ^ N * Fintype.card (Coin node) ^ L := by
    have hR : Fintype.card (Fin L → Coin node) = Fintype.card (Coin node) ^ L := by simp
    rw [← hR]
    refine theta_fiber_count _ fun ρ => ?_
    by_cases hi : init
    · refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (affine_count S c₀ z hi)
      intro θ hθ
      simp only [mem_filter, mem_univ, true_and] at hθ ⊢
      rw [hZc] at hθ
      exact hθ.2
    · have : ({θ | init ∧ Zc 0 (θ, ρ) ∈ S} : Finset (Fin N → E)) = ∅ := by
        rw [filter_eq_empty_iff]; intro θ _ h; exact hi h.1
      rw [this]; simp
  have hstep : ∀ ℓ ∈ range L,
      #({ω | (Zc ℓ ω ∉ S ∨ inc ℓ ω) ∧ Zc (ℓ + 1) ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node))) * Fintype.card (Coin node)
        ≤ (Fintype.card ι - 1) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) := by
    intro ℓ hℓ
    have hℓ' : ℓ < L := mem_range.mp hℓ
    have hagree : ∀ (ρ : Fin L → Coin node) a (j : Fin L), j.val < ℓ →
        Function.update ρ ⟨ℓ, hℓ'⟩ a j = ρ j := by
      intro ρ a j hj
      rw [Function.update_of_ne]; intro hj'; rw [hj'] at hj; simp at hj
    refine step_count _ ℓ hℓ' _ _ ?_ ?_
    · intro θ ρ a
      simp only [hinc, hZc]
      rw [zchain_congr node pts last nodeIdx c₀ z hsh hcausal ℓ θ _ ρ (hagree ρ a),
        hcausal ℓ θ _ ρ (hagree ρ a)]
    · intro θ ρ hS
      simp only [hinc, hZc] at hS
      obtain ⟨i₀, hi₀⟩ := wfix_notMem last nodeIdx S hlast _ _ hS
      refine le_trans (card_le_card ?_) (level_count node S pts hpts _ i₀ hi₀)
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      simp only [hZc, zchain, hℓ', ↓reduceDIte, Function.update_self] at ha
      rwa [zchain_congr node pts last nodeIdx c₀ z hsh hcausal ℓ θ _ ρ (hagree ρ a),
        hcausal ℓ θ _ ρ (hagree ρ a)] at ha
  have hD : Fintype.card (Coin node) ≤ Fintype.card E := Fintype.card_subtype_le _
  calc _ ≤ #({ω | (init ∨ ∃ ℓ, ℓ < L ∧ inc ℓ ω) ∧ Zc L ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node)))
        * Fintype.card (Coin node) := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (#({ω | init ∧ Zc 0 ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node)))
        + ∑ ℓ ∈ range L, #({ω | (Zc ℓ ω ∉ S ∨ inc ℓ ω) ∧ Zc (ℓ + 1) ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node))))
          * Fintype.card (Coin node) := Nat.mul_le_mul_right _ (key L le_rfl)
    _ = #({ω | init ∧ Zc 0 ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node))) * Fintype.card (Coin node)
        + ∑ ℓ ∈ range L, #({ω | (Zc ℓ ω ∉ S ∨ inc ℓ ω) ∧ Zc (ℓ + 1) ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node)))
          * Fintype.card (Coin node) := by rw [add_mul, sum_mul]
    _ ≤ #({ω | init ∧ Zc 0 ω ∈ S} : Finset ((Fin N → E) × (Fin L → Coin node))) * Fintype.card E
        + ∑ _ℓ ∈ range L, (Fintype.card ι - 1)
          * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hD) (sum_le_sum hstep)
    _ ≤ _ := by
        rw [sum_const, card_range, smul_eq_mul]
        nlinarith [h0]

/-! #### Union bound per check -/

/-- **Lemma 8, item 3, total (`ε_8`).** Let `K = 2m − 1` points interpolate `h`. If some
padding or recorded share vector is inconsistent, or the adversary makes some `h(i)` (`i ≠ m`)
inconsistent at some level, then all three final share vectors `X, Y, Z` are consistent for at
most a `(2 + 3(m−1)L)/(|E| − m)` fraction of the coins. -/
theorem item3_total (S : Submodule E V) [DecidablePred (· ∈ S)] (hm : 0 < m)
    (hnode : Function.Injective node) (hpts : Function.Injective pts) (hlast : last ∈ nodeIdx)
    (hK : Fintype.card ι = 2 * m - 1) {N L : ℕ} (r s c₀ : V) (x y z : Fin N → V)
    (hsh : ℕ → (Fin N → E) → (Fin L → Coin node) → ι → V)
    (hcausal : ∀ ℓ θ ρ ρ', (∀ j : Fin L, j.val < ℓ → ρ j = ρ' j) → hsh ℓ θ ρ = hsh ℓ θ ρ') :
    #{ω : (Fin N → E) × (Fin L → Coin node) |
        ((r ∉ S ∨ ∃ j, x j ∉ S) ∨ (s ∉ S ∨ ∃ j, y j ∉ S) ∨
          ((c₀ ∉ S ∨ ∃ j, z j ∉ S) ∨ ∃ ℓ : Fin L, ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S)) ∧
        (∀ k, iterC node (Fin.cons r (fun j => ω.1 j • x j) : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        (∀ k, iterC node (Fin.cons s y : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        zchain node pts last nodeIdx c₀ z hsh L ω ∈ S} * (Fintype.card E - m)
      ≤ (2 + 3 * (m - 1) * L) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) := by
  set AX := ({ω : (Fin N → E) × (Fin L → Coin node) | (r ∉ S ∨ ∃ j, x j ∉ S) ∧
      ∀ k, iterC node (Fin.cons r (fun j => ω.1 j • x j) : Fin (N + 1) → V) L ω.2 k ∈ S} :
      Finset _) with hAX
  set AY := ({ω : (Fin N → E) × (Fin L → Coin node) | (s ∉ S ∨ ∃ j, y j ∉ S) ∧
      ∀ k, iterC node (Fin.cons s y : Fin (N + 1) → V) L ω.2 k ∈ S} : Finset _) with hAY
  set AZ := ({ω : (Fin N → E) × (Fin L → Coin node) |
      ((c₀ ∉ S ∨ ∃ j, z j ∉ S) ∨ ∃ ℓ : Fin L, ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S) ∧
        zchain node pts last nodeIdx c₀ z hsh L ω ∈ S} : Finset _) with hAZ
  set W := Fintype.card E ^ N * Fintype.card (Coin node) ^ L
  have hD : Fintype.card (Coin node) ≤ Fintype.card E := Fintype.card_subtype_le _
  have hD' : Fintype.card E - m ≤ Fintype.card (Coin node) := card_coin_ge node
  have hX : #AX * Fintype.card (Coin node) ≤ W := by
    by_cases hi : r ∉ S ∨ ∃ j, x j ∉ S
    · refine le_trans (Nat.mul_le_mul (card_le_card ?_) hD) (item3_X node S hm hnode r x hi)
      intro ω hω; simp only [hAX, mem_filter, mem_univ, true_and] at hω ⊢; exact hω.2
    · have : AX = ∅ := by
        rw [hAX, filter_eq_empty_iff]; intro ω _ h; exact hi h.1
      rw [this]; simp
  have hY : #AY * Fintype.card (Coin node) ≤ (m - 1) * L * W := by
    by_cases hi : s ∉ S ∨ ∃ j, y j ∉ S
    · refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (item3_Y node S hm hnode s y hi)
      intro ω hω; simp only [hAY, mem_filter, mem_univ, true_and] at hω ⊢; exact hω.2
    · have : AY = ∅ := by
        rw [hAY, filter_eq_empty_iff]; intro ω _ h; exact hi h.1
      rw [this]; simp
  have hZ : #AZ * Fintype.card (Coin node) ≤ (1 + 2 * (m - 1) * L) * W := by
    have := item3_Z node pts last nodeIdx S hpts hlast c₀ z hsh hcausal
    rw [hK, show 2 * m - 1 - 1 = 2 * (m - 1) by omega] at this
    simpa [hAZ, W, mul_assoc] using this
  have hsub : ({ω : (Fin N → E) × (Fin L → Coin node) |
        ((r ∉ S ∨ ∃ j, x j ∉ S) ∨ (s ∉ S ∨ ∃ j, y j ∉ S) ∨
          ((c₀ ∉ S ∨ ∃ j, z j ∉ S) ∨ ∃ ℓ : Fin L, ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S)) ∧
        (∀ k, iterC node (Fin.cons r (fun j => ω.1 j • x j) : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        (∀ k, iterC node (Fin.cons s y : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        zchain node pts last nodeIdx c₀ z hsh L ω ∈ S} : Finset _) ⊆ AX ∪ AY ∪ AZ := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨hinc, hXo, hYo, hZo⟩ := hω
    rcases hinc with h | h | h
    · exact mem_union_left _ (mem_union_left _ (by simp [hAX, h, hXo]))
    · exact mem_union_left _ (mem_union_right _ (by simp [hAY, h, hYo]))
    · exact mem_union_right _ (by simp only [hAZ, mem_filter, mem_univ, true_and]; exact ⟨h, hZo⟩)
  have hU := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  calc _ ≤ (#AX + #AY + #AZ) * Fintype.card (Coin node) :=
        Nat.mul_le_mul hU hD'
    _ = #AX * Fintype.card (Coin node) + #AY * Fintype.card (Coin node)
        + #AZ * Fintype.card (Coin node) := by ring
    _ ≤ W + (m - 1) * L * W + (1 + 2 * (m - 1) * L) * W := by omega
    _ = _ := by ring

/-- **Lemma 2 and Lemma 8, item 3, together.** If the values are wrong (Lemma 2's
hypothesis) or some share vector is inconsistent (Lemma 8's), the product check passes
(last claim true on the values and all three final share vectors consistent) for at most
`#{…} · (|E| − m) ≤ (3 + 5(m−1)L) · |Ω|` of the coins. -/
theorem check_total (S : Submodule E V) [DecidablePred (· ∈ S)] (hm : 0 < m)
    (hnode : Function.Injective node) (hpts : Function.Injective pts) (hlast : last ∈ nodeIdx)
    (hK : Fintype.card ι = 2 * m - 1) (ell : E[X]) (hell_deg : ell.natDegree ≤ 2 * (m - 1))
    (hell : ∑ i, ell.eval (node i) = 1) {N L : ℕ} (A : Adversary node N L)
    (r s c₀ : V) (x y z : Fin N → V)
    (hsh : ℕ → (Fin N → E) → (Fin L → Coin node) → ι → V)
    (hcausal : ∀ ℓ θ ρ ρ', (∀ j : Fin L, j.val < ℓ → ρ j = ρ' j) → hsh ℓ θ ρ = hsh ℓ θ ρ') :
    #{ω : (Fin N → E) × (Fin L → Coin node) |
        ((A.c₀ ≠ A.r * A.s ∨ ∃ j, A.z j ≠ A.x j * A.y j) ∨
          ((r ∉ S ∨ ∃ j, x j ∉ S) ∨ (s ∉ S ∨ ∃ j, y j ∉ S) ∨
            ((c₀ ∉ S ∨ ∃ j, z j ∉ S) ∨ ∃ ℓ : Fin L, ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S))) ∧
        ClaimTrue (claim node ell A L ω) ∧
        (∀ k, iterC node (Fin.cons r (fun j => ω.1 j • x j) : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        (∀ k, iterC node (Fin.cons s y : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        zchain node pts last nodeIdx c₀ z hsh L ω ∈ S} * (Fintype.card E - m)
      ≤ (3 + 5 * (m - 1) * L) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) := by
  set B8 := ({ω : (Fin N → E) × (Fin L → Coin node) |
        ((r ∉ S ∨ ∃ j, x j ∉ S) ∨ (s ∉ S ∨ ∃ j, y j ∉ S) ∨
          ((c₀ ∉ S ∨ ∃ j, z j ∉ S) ∨ ∃ ℓ : Fin L, ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S)) ∧
        (∀ k, iterC node (Fin.cons r (fun j => ω.1 j • x j) : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        (∀ k, iterC node (Fin.cons s y : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        zchain node pts last nodeIdx c₀ z hsh L ω ∈ S} : Finset _) with hB8
  set B2 := ({ω : (Fin N → E) × (Fin L → Coin node) |
        (A.c₀ ≠ A.r * A.s ∨ ∃ j, A.z j ≠ A.x j * A.y j) ∧
        ClaimTrue (claim node ell A L ω)} : Finset _) with hB2
  have h8 := item3_total node pts last nodeIdx S hm hnode hpts hlast hK r s c₀ x y z hsh hcausal
  rw [← hB8] at h8
  have h2 : #B2 * (Fintype.card E - m)
      ≤ (1 + 2 * (m - 1) * L) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) := by
    by_cases hv : A.c₀ ≠ A.r * A.s ∨ ∃ j, A.z j ≠ A.x j * A.y j
    · refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
        (product_check_sound node ell hm hnode hell_deg hell A hv)
      intro ω hω; simp only [hB2, mem_filter, mem_univ, true_and] at hω ⊢; exact hω.2
    · have : B2 = ∅ := by
        rw [hB2, filter_eq_empty_iff]; intro ω _ h; exact hv h.1
      rw [this]; simp
  have hsub : ({ω : (Fin N → E) × (Fin L → Coin node) |
        ((A.c₀ ≠ A.r * A.s ∨ ∃ j, A.z j ≠ A.x j * A.y j) ∨
          ((r ∉ S ∨ ∃ j, x j ∉ S) ∨ (s ∉ S ∨ ∃ j, y j ∉ S) ∨
            ((c₀ ∉ S ∨ ∃ j, z j ∉ S) ∨ ∃ ℓ : Fin L, ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S))) ∧
        ClaimTrue (claim node ell A L ω) ∧
        (∀ k, iterC node (Fin.cons r (fun j => ω.1 j • x j) : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        (∀ k, iterC node (Fin.cons s y : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        zchain node pts last nodeIdx c₀ z hsh L ω ∈ S} : Finset _) ⊆ B2 ∪ B8 := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨hinc, hC, hXo, hYo, hZo⟩ := hω
    rcases hinc with h | h
    · exact mem_union_left _ (by simp only [hB2, mem_filter, mem_univ, true_and]; exact ⟨h, hC⟩)
    · exact mem_union_right _
        (by simp only [hB8, mem_filter, mem_univ, true_and]; exact ⟨h, hXo, hYo, hZo⟩)
  calc _ ≤ (#B2 + #B8) * (Fintype.card E - m) :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
    _ = #B2 * (Fintype.card E - m) + #B8 * (Fintype.card E - m) := by ring
    _ ≤ (1 + 2 * (m - 1) * L) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L)
        + (2 + 3 * (m - 1) * L) * (Fintype.card E ^ N * Fintype.card (Coin node) ^ L) :=
        Nat.add_le_add h2 h8
    _ = _ := by ring

/-- `check_total` as a probability: `≤ (3 + 5(m−1)L)/(|E| − m) = ε_prod + ε_8`. -/
theorem check_total_eps (S : Submodule E V) [DecidablePred (· ∈ S)] (hm : 0 < m)
    (hnode : Function.Injective node) (hpts : Function.Injective pts) (hlast : last ∈ nodeIdx)
    (hK : Fintype.card ι = 2 * m - 1) (hmE : m < Fintype.card E) (ell : E[X])
    (hell_deg : ell.natDegree ≤ 2 * (m - 1))
    (hell : ∑ i, ell.eval (node i) = 1) {N L : ℕ} (A : Adversary node N L)
    (r s c₀ : V) (x y z : Fin N → V)
    (hsh : ℕ → (Fin N → E) → (Fin L → Coin node) → ι → V)
    (hcausal : ∀ ℓ θ ρ ρ', (∀ j : Fin L, j.val < ℓ → ρ j = ρ' j) → hsh ℓ θ ρ = hsh ℓ θ ρ') :
    (#{ω : (Fin N → E) × (Fin L → Coin node) |
        ((A.c₀ ≠ A.r * A.s ∨ ∃ j, A.z j ≠ A.x j * A.y j) ∨
          ((r ∉ S ∨ ∃ j, x j ∉ S) ∨ (s ∉ S ∨ ∃ j, y j ∉ S) ∨
            ((c₀ ∉ S ∨ ∃ j, z j ∉ S) ∨ ∃ ℓ : Fin L, ∃ i ≠ last, hsh ℓ ω.1 ω.2 i ∉ S))) ∧
        ClaimTrue (claim node ell A L ω) ∧
        (∀ k, iterC node (Fin.cons r (fun j => ω.1 j • x j) : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        (∀ k, iterC node (Fin.cons s y : Fin (N + 1) → V) L ω.2 k ∈ S) ∧
        zchain node pts last nodeIdx c₀ z hsh L ω ∈ S} : ℚ)
        / Fintype.card ((Fin N → E) × (Fin L → Coin node))
      ≤ (3 + 5 * (m - 1) * L) / (Fintype.card E - m) := by
  have h := check_total node pts last nodeIdx S hm hnode hpts hlast hK ell hell_deg hell A
    r s c₀ x y z hsh hcausal
  have hΩ : Fintype.card ((Fin N → E) × (Fin L → Coin node))
      = Fintype.card E ^ N * Fintype.card (Coin node) ^ L := by
    simp [Fintype.card_prod]
  have hpos : (0 : ℚ) < Fintype.card E - m := by
    have : (m : ℚ) < Fintype.card E := by exact_mod_cast hmE
    linarith
  have hΩpos : (0 : ℚ) < Fintype.card ((Fin N → E) × (Fin L → Coin node)) := by
    have : 0 < Fintype.card (Coin node) := lt_of_lt_of_le (by omega) (card_coin_ge node)
    have : Nonempty (Coin node) := Fintype.card_pos_iff.mp this
    exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hΩpos hpos, hΩ]
  push_cast
  have h' := (Nat.cast_le (α := ℚ)).mpr h
  push_cast [Nat.cast_sub hmE.le, Nat.cast_sub hm] at h'
  linarith

end Item3

end LatticeAggregator.CommitteeChecks
