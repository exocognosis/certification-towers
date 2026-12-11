import CertTowers.CascadeId

/-!
# Steps 4 and 5 of cascade domination, and the premise-free level step

Randomness is modelled exactly by finite uniform spaces:
* each child has the same finite space `ΩP × ΩY`: the support of its edge weight
  (`ΩP`, with `P π` of size `α`) and the randomness of its subtree (`ΩY`), which
  are independent;
* the `M` children are independent: the joint space is `Fin M → ΩP × ΩY`.

`indep_moment_le` (step 4) bounds the moments of a sum of independent children by
the binomial convolution `convPow`. `support_moment_le` (step 5, via the power-mean
form of Jensen in place of Minkowski) bounds a child's `E Q^k` by `α^k μ(k)`.
`level_step_model` then derives the level-`ℓ+1` bound from the children's level-`ℓ`
bounds with no further premise, and `node_step_model` adds the edge signs and
Khintchine (steps 2–3).

Step 1, writing a coefficient of `Σ w_c Y_c` in a negacyclic ring as
`Σ_c Σ_{t ∈ P_c} ε_{c,t} a_{c,t}`, is the modelling step: `a_{c,t} = ±Y_c[j-t]`.
-/

namespace CertTowers

open Finset

variable {Ω A B : Type*}

/-- Uniform average over a finite type. -/
noncomputable def uavg [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

theorem uavg_nonneg [Fintype Ω] {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ uavg f :=
  div_nonneg (sum_nonneg fun ω _ => hf ω) (Nat.cast_nonneg _)

theorem uavg_mono [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : uavg f ≤ uavg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

theorem uavg_const [Fintype Ω] [Nonempty Ω] (c : ℝ) : uavg (fun _ : Ω => c) = c := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by have := Fintype.card_pos (α := Ω); positivity
  simp [uavg, Finset.sum_const, Finset.card_univ]

theorem uavg_sum [Fintype Ω] {ι : Type*} (s : Finset ι) (g : ι → Ω → ℝ) :
    uavg (fun ω => ∑ k ∈ s, g k ω) = ∑ k ∈ s, uavg (g k) := by
  unfold uavg; rw [Finset.sum_comm, Finset.sum_div]

theorem uavg_const_mul [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    uavg (fun ω => c * f ω) = c * uavg f := by
  unfold uavg; rw [← Finset.mul_sum, mul_div_assoc]

/-- Fubini for finite uniform averages. -/
theorem uavg_prod [Fintype A] [Fintype B] (g : A → B → ℝ) :
    uavg (fun x : A × B => g x.1 x.2) = uavg (fun a => uavg (fun b => g a b)) := by
  unfold uavg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul, div_div,
    mul_comm ((Fintype.card A : ℕ) : ℝ)]

/-- Fubini, stated for any function on the product. -/
theorem uavg_prod' [Fintype A] [Fintype B] (g : A × B → ℝ) :
    uavg g = uavg (fun a => uavg (fun b => g (a, b))) :=
  uavg_prod (fun a b => g (a, b))

/-- Independence: the average of a product of functions of independent
coordinates is the product of the averages. -/
theorem uavg_prod_mul [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    uavg (fun x : A × B => f x.1 * g x.2) = uavg f * uavg g := by
  have h := uavg_prod (fun a b => f a * g b)
  rw [h]
  simp only [uavg_const_mul]
  unfold uavg
  rw [← Finset.sum_mul]
  ring

/-- Splitting off the first of `M+1` independent coordinates. -/
theorem uavg_cons [Fintype Ω] {M : ℕ} (F : (Fin (M + 1) → Ω) → ℝ) :
    uavg F = uavg (fun x : Ω × (Fin M → Ω) => F (Fin.cons x.1 x.2)) := by
  unfold uavg
  have hs := Fintype.sum_equiv (Fin.consEquiv fun _ => Ω)
    (fun x : Ω × (Fin M → Ω) => F (Fin.cons x.1 x.2)) F (fun x => rfl)
  have hc := Fintype.card_congr (Fin.consEquiv fun _ : Fin (M + 1) => Ω)
  rw [← hs, hc]

/-- **Step 4 (independence across children).** If every child's `Q_c ≥ 0` has
`E Q_c^k ≤ y k`, the moments of `Σ_c Q_c` over independent children are at most the
binomial convolution `convPow M y`. -/
theorem indep_moment_le [Fintype Ω] [Nonempty Ω] (y : ℕ → ℝ) :
    ∀ (M : ℕ) (Q : Fin M → Ω → ℝ), (∀ c ω, 0 ≤ Q c ω) →
      (∀ c k, uavg (fun ω => Q c ω ^ k) ≤ y k) →
      ∀ p, uavg (fun ω : Fin M → Ω => (∑ c, Q c (ω c)) ^ p) ≤ convPow M y p := by
  intro M
  induction M with
  | zero =>
    intro Q _ _ p
    rcases p with _ | p
    · simp [uavg, convPow]
    · simp [uavg, convPow]
  | succ M ih =>
    intro Q hQ hy p
    have hy0 : ∀ k, 0 ≤ y k := fun k =>
      (uavg_nonneg fun ω => pow_nonneg (hQ 0 ω) k).trans (hy 0 k)
    set Q' : Fin M → Ω → ℝ := fun c => Q c.succ
    have hrest : ∀ j, uavg (fun ω : Fin M → Ω => (∑ c, Q' c (ω c)) ^ j) ≤ convPow M y j :=
      ih Q' (fun c ω => hQ _ ω) (fun c k => hy _ k)
    have hrest0 : ∀ j, 0 ≤ uavg (fun ω : Fin M → Ω => (∑ c, Q' c (ω c)) ^ j) := fun j =>
      uavg_nonneg fun ω => pow_nonneg (sum_nonneg fun c _ => hQ _ _) j
    rw [uavg_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [add_pow]
    rw [uavg_sum, convPow]
    apply Finset.sum_le_sum
    intro k _
    have hsplit : uavg (fun x : Ω × (Fin M → Ω) =>
        Q 0 x.1 ^ k * (∑ c : Fin M, Q c.succ (x.2 c)) ^ (p - k) * (p.choose k : ℝ)) =
        (p.choose k : ℝ) * (uavg (fun a => Q 0 a ^ k) *
          uavg (fun ω : Fin M → Ω => (∑ c, Q' c (ω c)) ^ (p - k))) := by
      rw [← uavg_prod_mul, ← uavg_const_mul]
      congr 1; ext x; simp only [Q']; ring
    rw [hsplit, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (hy 0 k) (hrest _) (hrest0 _) (hy0 k)

/-- **Step 5 (the random support).** A child's `Q = Σ_{t ∈ P} Y_t²`, with a support
`P` of size `α` independent of `Y`, has `E Q^k ≤ α^k μ(k)` whenever every
coefficient has `E Y_t^{2k} ≤ μ(k)` (and `μ(0) ≥ 1`). -/
theorem support_moment_le {ΩP ΩY T : Type*} [Fintype ΩP] [Nonempty ΩP] [Fintype ΩY]
    [Nonempty ΩY] (P : ΩP → Finset T) (α : ℕ) (hP : ∀ π, (P π).card = α)
    (Y : ΩY → T → ℝ) (μ : ℕ → ℝ) (hμ0 : 1 ≤ μ 0)
    (hY : ∀ t k, uavg (fun ω => Y ω t ^ (2 * k)) ≤ μ k) (k : ℕ) :
    uavg (fun x : ΩP × ΩY => (∑ t ∈ P x.1, Y x.2 t ^ 2) ^ k) ≤ (α : ℝ) ^ k * μ k := by
  rcases k with _ | n
  · simp only [pow_zero, uavg_const, one_mul]; exact hμ0
  · have hpt : ∀ x : ΩP × ΩY, (∑ t ∈ P x.1, Y x.2 t ^ 2) ^ (n + 1) ≤
        (α : ℝ) ^ n * ∑ t ∈ P x.1, Y x.2 t ^ (2 * (n + 1)) := by
      intro x
      have := pow_sum_le_card_mul_sum_pow (s := P x.1) (f := fun t => Y x.2 t ^ 2)
        (fun t _ => sq_nonneg _) n
      rw [hP x.1] at this
      simpa [← pow_mul, mul_comm] using this
    calc uavg (fun x : ΩP × ΩY => (∑ t ∈ P x.1, Y x.2 t ^ 2) ^ (n + 1))
        ≤ uavg (fun x : ΩP × ΩY => (α : ℝ) ^ n * ∑ t ∈ P x.1, Y x.2 t ^ (2 * (n + 1))) :=
          uavg_mono hpt
      _ = (α : ℝ) ^ n * uavg (fun π => ∑ t ∈ P π, uavg (fun ω => Y ω t ^ (2 * (n + 1)))) := by
          have h := uavg_prod (fun π ω => ∑ t ∈ P π, Y ω t ^ (2 * (n + 1)))
          rw [uavg_const_mul, h]
          congr 1; congr 1; ext π; rw [uavg_sum]
      _ ≤ (α : ℝ) ^ n * uavg (fun π => ∑ t ∈ P π, μ (n + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact uavg_mono fun π => sum_le_sum fun t _ => hY t (n + 1)
      _ = (α : ℝ) ^ (n + 1) * μ (n + 1) := by
          simp only [Finset.sum_const, hP, nsmul_eq_mul, uavg_const]
          ring

theorem convPow_zero_eq (x : ℕ → ℝ) (hx : x 0 = 1) : ∀ M, convPow M x 0 = 1 := by
  intro M; induction M with
  | zero => simp [convPow]
  | succ M ih => simp [convPow, hx, ih]

theorem zMom_zero (Ms : ℕ → ℕ) : ∀ ℓ, zMom Ms ℓ 0 = 1 := by
  intro ℓ; induction ℓ with
  | zero => simp [zMom]
  | succ ℓ ih =>
    simp only [zMom, pow_zero, div_one]
    exact convPow_zero_eq _ (by simp [odf, ih]) _

theorem zMom_nonneg (Ms : ℕ → ℕ) : ∀ ℓ k, 0 ≤ zMom Ms ℓ k := by
  intro ℓ; induction ℓ with
  | zero => intro k; simp [zMom]
  | succ ℓ ih =>
    intro k
    simp only [zMom]
    exact div_nonneg (convPow_nonneg (fun j => mul_nonneg (by positivity) (ih j)) _ _)
      (by positivity)

/-- **The level step, premise-free.** `M` independent children, each with an
independent support of size `α` and coefficients obeying the level-`ℓ` bound
`E Y_t^{2k} ≤ (2k-1)!! σ^{2k} E Z_ℓ^k`, give
`E V^p ≤ (α M σ²)^p E Z_{ℓ+1}^p` for `V = Σ_c Σ_{t ∈ P_c} Y_{c,t}²`. -/
theorem level_step_model (Ms : ℕ → ℕ) (hMs : ∀ ℓ, 0 < Ms ℓ) (ℓ α : ℕ) (σ2 : ℝ) (hσ : 0 ≤ σ2)
    {ΩP ΩY T : Type*} [Fintype ΩP] [Nonempty ΩP] [Fintype ΩY] [Nonempty ΩY]
    (P : Fin (Ms ℓ) → ΩP → Finset T) (hP : ∀ c π, (P c π).card = α)
    (Y : Fin (Ms ℓ) → ΩY → T → ℝ)
    (hY : ∀ c t k, uavg (fun ω => Y c ω t ^ (2 * k)) ≤ (odf k : ℝ) * σ2 ^ k * zMom Ms ℓ k)
    (p : ℕ) :
    uavg (fun ω : Fin (Ms ℓ) → ΩP × ΩY => (∑ c, ∑ t ∈ P c (ω c).1, Y c (ω c).2 t ^ 2) ^ p)
      ≤ ((α : ℝ) * Ms ℓ * σ2) ^ p * zMom Ms (ℓ + 1) p := by
  have hM : (Ms ℓ : ℝ) ≠ 0 := by have := hMs ℓ; positivity
  set μ : ℕ → ℝ := fun k => (odf k : ℝ) * σ2 ^ k * zMom Ms ℓ k
  have hμ0 : 1 ≤ μ 0 := by simp [μ, odf, zMom_zero]
  set Q : Fin (Ms ℓ) → ΩP × ΩY → ℝ := fun c x => ∑ t ∈ P c x.1, Y c x.2 t ^ 2
  have hQ : ∀ c x, 0 ≤ Q c x := fun c x => sum_nonneg fun t _ => sq_nonneg _
  have hQk : ∀ c k, uavg (fun x => Q c x ^ k) ≤ (α : ℝ) ^ k * μ k := fun c k =>
    support_moment_le (P c) α (hP c) (Y c) μ hμ0 (hY c) k
  have h4 := indep_moment_le (fun k => (α : ℝ) ^ k * μ k) (Ms ℓ) Q hQ hQk p
  have hb : ∀ k, (α : ℝ) ^ k * μ k ≤ ((odf k : ℝ) * zMom Ms ℓ k) * ((α : ℝ) * σ2) ^ k := by
    intro k; simp only [μ]; rw [mul_pow]; ring_nf; exact le_rfl
  have hnn : ∀ k, 0 ≤ (α : ℝ) ^ k * μ k := fun k =>
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hσ k))
      (zMom_nonneg Ms ℓ k))
  calc _ ≤ convPow (Ms ℓ) (fun k => (α : ℝ) ^ k * μ k) p := h4
    _ ≤ convPow (Ms ℓ) (fun k => ((odf k : ℝ) * zMom Ms ℓ k) * ((α : ℝ) * σ2) ^ k) p :=
        convPow_mono hnn hb _ _
    _ = ((α : ℝ) * σ2) ^ p * convPow (Ms ℓ) (fun k => (odf k : ℝ) * zMom Ms ℓ k) p :=
        convPow_smul _ _ _ _
    _ = ((α : ℝ) * Ms ℓ * σ2) ^ p * zMom Ms (ℓ + 1) p := by
        simp only [zMom]; rw [mul_pow, mul_pow, mul_pow]; field_simp

/-- Khintchine over any finite index type, as a uniform average over sign vectors. -/
theorem khintchine_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (p : ℕ) :
    uavg (fun e : ι → Bool => (∑ i, a i * sgn (e i)) ^ (2 * p)) ≤
      (odf p : ℝ) * (∑ i, a i ^ 2) ^ p := by
  set n := Fintype.card ι
  set eqv := Fintype.equivFin ι
  set a' : Fin n → ℝ := fun j => a (eqv.symm j)
  have hk := khintchine n a' p
  have hsq : ∑ j, a' j ^ 2 = ∑ i, a i ^ 2 := Equiv.sum_comp eqv.symm (fun i => a i ^ 2)
  have hsum : ∀ e : ι → Bool, ∑ i, a i * sgn (e i) = rsum a' (fun j => e (eqv.symm j)) := by
    intro e
    unfold rsum
    exact (Equiv.sum_comp eqv.symm (fun i => a i * sgn (e i))).symm
  have harr : (ι → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr eqv (Equiv.refl Bool)
  have hav : uavg (fun e : ι → Bool => (∑ i, a i * sgn (e i)) ^ (2 * p)) =
      ravg n (fun e => rsum a' e ^ (2 * p)) := by
    unfold uavg ravg
    have hs := Fintype.sum_equiv (Equiv.arrowCongr eqv (Equiv.refl Bool))
      (fun e : ι → Bool => (∑ i, a i * sgn (e i)) ^ (2 * p))
      (fun e => rsum a' e ^ (2 * p))
      (fun e => by rw [hsum]; try rfl)
    rw [hs, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  rw [hav, ← hsq]
  exact hk

/-- **The node bound (steps 2–6 of cascade domination, in the finite model).**
The coefficient of a node is `Σ_c Σ_{t ∈ P_c} ε_{c,t} a_{c,t}`, with independent
children (support `P_c` of size `α`, subtree randomness) and independent uniform
edge signs. If every child coefficient obeys the level-`ℓ` bound, the node obeys
the level-`ℓ+1` bound:
`E[(node)^{2p}] ≤ (2p-1)!! (α M σ²)^p E[Z_{ℓ+1}^p]`. -/
theorem node_step_model (Ms : ℕ → ℕ) (hMs : ∀ ℓ, 0 < Ms ℓ) (ℓ α : ℕ) (σ2 : ℝ) (hσ : 0 ≤ σ2)
    {ΩP ΩY T : Type*} [Fintype ΩP] [Nonempty ΩP] [Fintype ΩY] [Nonempty ΩY]
    [Fintype T] [DecidableEq T]
    (P : Fin (Ms ℓ) → ΩP → Finset T) (hP : ∀ c π, (P c π).card = α)
    (Y : Fin (Ms ℓ) → ΩY → T → ℝ)
    (hY : ∀ c t k, uavg (fun ω => Y c ω t ^ (2 * k)) ≤ (odf k : ℝ) * σ2 ^ k * zMom Ms ℓ k)
    (p : ℕ) :
    uavg (fun x : (Fin (Ms ℓ) → ΩP × ΩY) × (Fin (Ms ℓ) × T → Bool) =>
        (∑ c, ∑ t ∈ P c (x.1 c).1, sgn (x.2 (c, t)) * Y c (x.1 c).2 t) ^ (2 * p))
      ≤ (odf p : ℝ) * ((α : ℝ) * Ms ℓ * σ2) ^ p * zMom Ms (ℓ + 1) p := by
  set coef : (Fin (Ms ℓ) → ΩP × ΩY) → Fin (Ms ℓ) × T → ℝ :=
    fun ω i => if i.2 ∈ P i.1 (ω i.1).1 then Y i.1 (ω i.1).2 i.2 else 0
  have hval : ∀ (ω : Fin (Ms ℓ) → ΩP × ΩY) (e : Fin (Ms ℓ) × T → Bool),
      (∑ c, ∑ t ∈ P c (ω c).1, sgn (e (c, t)) * Y c (ω c).2 t) =
      ∑ i, coef ω i * sgn (e i) := by
    intro ω e
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c _
    simp only [coef, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    apply Finset.sum_congr rfl; intro t _; ring
  have hsq : ∀ ω, ∑ i, coef ω i ^ 2 = ∑ c, ∑ t ∈ P c (ω c).1, Y c (ω c).2 t ^ 2 := by
    intro ω
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c _
    simp only [coef, ite_pow, zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [uavg_prod']
  dsimp only
  calc _
      ≤ uavg (fun ω : Fin (Ms ℓ) → ΩP × ΩY =>
          (odf p : ℝ) * (∑ c, ∑ t ∈ P c (ω c).1, Y c (ω c).2 t ^ 2) ^ p) := by
        apply uavg_mono; intro ω
        simp only [hval ω]
        rw [← hsq ω]
        exact khintchine_fintype (coef ω) p
    _ = (odf p : ℝ) * uavg (fun ω : Fin (Ms ℓ) → ΩP × ΩY =>
          (∑ c, ∑ t ∈ P c (ω c).1, Y c (ω c).2 t ^ 2) ^ p) := uavg_const_mul _ _
    _ ≤ (odf p : ℝ) * (((α : ℝ) * Ms ℓ * σ2) ^ p * zMom Ms (ℓ + 1) p) :=
        mul_le_mul_of_nonneg_left (level_step_model Ms hMs ℓ α σ2 hσ P hP Y hY p) (by positivity)
    _ = (odf p : ℝ) * ((α : ℝ) * Ms ℓ * σ2) ^ p * zMom Ms (ℓ + 1) p := by ring

end CertTowers
