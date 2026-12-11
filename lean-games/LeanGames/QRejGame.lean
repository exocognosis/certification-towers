import LeanGames.QO2H

/-!
# The games of `thm:qrej` and `cor:qbatch` (sec-minent.tex) in the basis-permutation model

The QROM games `G₀ … G₃` for rejected attempts, on the finite-dimensional query model of
`QModel` / `QHybrid` / `QO2H`, for an arbitrary adversary making `q_H` quantum hash queries and
`A_all` signing attempts.

## Model

* **Registers.** One finite register with basis labels `Lbl = (Mu × W) × C × G`: the hash query's
  input `x = (μ, w)` (`μ` the message representative, `w` the HighBits part), its output `y : C`
  (`C` an additive group, `y ⊕ H x` is `y + H x`), and everything else `G` (the adversary's work
  register and the game's own registers, e.g. the recorded `μ` of each attempt).
* **Game randomness** is a finite mixture: the base oracle `H : Mu × W → C` (uniform) and, per
  attempt `i : I`, a mask `y` (weights `dy`) and a fresh challenge `c̃` (uniform on `C`); in `G₃`
  the simulator's `c̃` and its simulated opening `o` (weights `sa c̃ o`). The distinguisher `D` of
  the paper holds all of it classically, so each sample `j` gives a unitary algorithm (`dAlg`)
  making exactly `q_H` hash queries, and acceptance probabilities are averaged over the samples
  (as in `o2h_avg`, JST21 Thm. 1 with a finite distribution). This is equivalent, for acceptance
  probabilities, to purifying the randomness into extra registers.
* **Attempts** (`Att`): mask weights `dy`, `wOf y` (HighBits of `A y`), `respond y c̃ = (b, z)`;
  `realOut y c̃ = some (z, wOf y)` if `b`, else `none`. Per-attempt classical data is
  `Dat = C × Option (Z × W)`: `(c̃, realOut)`.
* **Signing units** `u : Un` (one attempt for `thm:qrej`, one batch for `cor:qbatch`) are run at a
  fixed position of the query sequence: before hash query `slot u`, the adversary applies `V u`
  (preparing `μ`), then the functionality's step `sgn u fo` (a basis permutation of the register)
  reads `μ` and writes the unit's output `fo μ` (`Out`: `(c̃, opening)` resp. the batch's `c̃`'s
  with `(i*, z)`) into the adversary's registers and records `μ`, read back by `muOf i` for each
  attempt `i` of the unit. Attempt `i`'s point is `(muOf i g, w_i)`; it is active from hash query
  `act i` on. Units in a slot run in the order `uord`; programmed entries are looked up in the
  order `prio` (most recent first). `sgn`, `muOf`, `act`, `prio`, `slot`, `uord` are parameters
  (`Iface`): the theorems hold for every choice.
* **Game logic** (`Logic`): how a unit's output and its programmed entries depend on the
  attempts' data (`outD`, `entD`). For `thm:qrej` (`rejLogic`): output `(c̃, z if accepted)`,
  program `H(μ ‖ w) := c̃` iff accepted. For `cor:qbatch` (`batchLogic`): output all `c̃`'s and
  `(i*, z)` for the first accepted attempt `i*`, program only `i*`.
* **Hash oracle at query `n`** (`orc`): `|x, y, g⟩ ↦ |x, y + O_n(x; g), g⟩`, where `O_n(x; g)` is
  the most recent (by `prio`) active programmed entry at `x`, else `H x`: the paper's
  `P_j(X, Y : st) = (X, Y ⊕ O_j(X; st), st)`.

## Games (`accG0 … accG3`, acceptance probability of the final measurement `K`)

* `G₀` (`accG0`): real. Unit outputs use `c̃_i = H(μ, w_i)`; nothing is programmed.
* `G₁` (`accG1`): every attempt programs `H(μ, w_i) := c̃_i` with `c̃_i` fresh.
* `G₂` (`accG2`): only the entries `entD` programs (accepted attempts, resp. each batch's `i*`).
* `G₃` (`accG3`): the simulator: `(c̃, o)` from `sa`, the point `simPoint z c̃`; it uses neither
  the masks nor `respond`.

## Results

* `g2_eq_g3`: `G₂ = G₃` exactly, from the shift lemma as an identity of finite distributions
  (`hshift`, the same form as `Rej.thm_rej`'s hypothesis; in the classical development it is also
  a hypothesis, there is no proved version to reuse).
* `guess_att_le` (the conditioning step, proved) and `guess_le` (its sum over attempts and queries): in the `P₀` (= `G₂`) world the probability that a
  query hits an unprogrammed attempt's point is at most `|I| ε` (`ε = 2^{-H∞}`). This is tighter
  than the paper's `A_all ε / p₀`: on the event that attempt `i` is unprogrammed, the `G₂` state
  equals a state independent of `y_i` (`hforce`), so the joint probability is at most `ε`; the
  paper bounds the conditional probability given rejection by `ε / p₀` and drops the factor
  `Pr[b_i = 0]`. `guess_le_p0` restates it with `/ p₀` (using only `p₀ ≤ 1`).
* `g1_g2_le`: `|G₁ - G₂| ≤ 2 q_H √(|I| ε)` by `o2h_avg` (fixed-permutation O2H, JST21 Thm. 1),
  measured in the `P₀` world.
* `core_bound`: with `hrepro` (`G₀ → G₁`, GHHM21 Thm. 1, a hypothesis) the paper's bound.
* `QROM.qrej_bound`, `QROM.qbatch_bound`: the instances.
* `hrepro` is discharged in `LeanGames.QRejGhhm` (`QROM.qrej_G01`, `QROM.qbatch_G01`, from
  `ghhm_uniform_dist`), giving `QROM.qrej_bound_full`, `QROM.qbatch_bound_full`; the obligations
  below become the structural hypotheses listed there.

## Obligations for discharging `hrepro` by `ghhm_uniform`

`hrepro` is `|accG0 - accG1| ≤ A_all (√(Q ε) + Q ε / 2)` with `Q = q_H + A_all`. To discharge it:
(a) the classical-`H` mixture here equals the superposition-oracle purification over `C^(Mu × W)`;
(b) the functionality's own `A_all` evaluations of `H` in `G₀` (inside `sgn` via `fo`) become
oracle queries (the `+ A_all` in `Q`); (c) each reprogramming instruction's `X`-marginal has
max-probability `≤ ε` with the mask as side information (from `hent`, since `x = (μ, wOf y)` with
`μ` fixed by the adversary); (d) structural conditions on the parameters, which the theorems here
do not need: `sgn` copies `μ` in the computational basis into a register nothing touches afterwards (so `μ` is classical by deferred measurement and each reprogrammed point is classical, as GHHM21 requires); the adversary's unitaries `U`, `V` do not touch the game's registers (so `muOf i`
keeps the recorded `μ`), `sgn` writes `fo μ` by XOR and records `μ`, `act` is the time of the
attempt's unit, `prio` lists attempts most recent first, `outD u` reads only unit `u`'s attempts.
-/

set_option linter.unusedSectionVars false

namespace QROM

namespace QRej

open scoped InnerProductSpace

/-! ## Finite product weights -/

section Weights

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]

/-- The product weight of an assignment `x : I → T` of independent per-index samples. -/
def pw (d : T → ℝ) (x : I → T) : ℝ := ∏ i, d (x i)

theorem pw_nonneg (d : T → ℝ) (hd : ∀ t, 0 ≤ d t) (x : I → T) : 0 ≤ pw d x :=
  Finset.prod_nonneg fun i _ => hd (x i)

theorem sum_pw (d : T → ℝ) (h1 : ∑ t, d t = 1) : ∑ x : I → T, pw d x = 1 :=
  (Fintype.prod_sum (fun (_ : I) (t : T) => d t)).symm.trans (by simp [h1])

/-- An expectation of a function of the per-index images `D (x i)` is an expectation over the
images, with the pushed-forward weights. -/
theorem sum_pw_eq_fiber {V : Type*} [Fintype V] [DecidableEq V] (d : T → ℝ) (D : T → V)
    (Φ : (I → V) → ℝ) :
    ∑ x : I → T, pw d x * Φ (fun i => D (x i)) =
      ∑ v : I → V, (∏ i, ∑ t with D t = v i, d t) * Φ v := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x : I → T => fun i => D (x i))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hS : (Finset.univ.filter fun x : I → T => (fun i => D (x i)) = v) =
      Fintype.piFinset fun i => Finset.univ.filter fun t => D t = v i := by
    ext x; simp [Fintype.mem_piFinset, funext_iff]
  rw [Finset.prod_univ_sum, ← hS, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2]
  rfl

/-- **Product pushforward**: if two per-index distributions have the same image distribution
under `D`, `D'`, then every function of the images has the same expectation. -/
theorem sum_pw_comp {T' V : Type*} [Fintype T'] [Fintype V] [DecidableEq V]
    (d : T → ℝ) (d' : T' → ℝ) (D : T → V) (D' : T' → V)
    (h : ∀ v, ∑ t with D t = v, d t = ∑ t with D' t = v, d' t) (Φ : (I → V) → ℝ) :
    ∑ x : I → T, pw d x * Φ (fun i => D (x i)) =
      ∑ x : I → T', pw d' x * Φ (fun i => D' (x i)) := by
  rw [sum_pw_eq_fiber, sum_pw_eq_fiber]
  simp only [h]

/-- **Independence step**: if `F` does not depend on the first component of coordinate `a`, and
`G` (a function of coordinate `a`) has `E_y[G(y, c)] ≤ ε` for every `c`, then
`E[G(x a) F x] ≤ ε E[F x]` for nonnegative `F`. -/
theorem sum_pw_indep {Y C : Type*} [Fintype Y] [Fintype C] (dy : Y → ℝ) (u : C → ℝ)
    (hdy : ∀ y, 0 ≤ dy y) (hdy1 : ∑ y, dy y = 1) (hu : ∀ c, 0 ≤ u c) (a : I)
    (Gf : Y × C → ℝ) (ε : ℝ) (hG : ∀ c, ∑ y, dy y * Gf (y, c) ≤ ε)
    (F : (I → Y × C) → ℝ) (hF : ∀ x, 0 ≤ F x)
    (hFi : ∀ x y, F (Function.update x a (y, (x a).2)) = F x) :
    ∑ x, pw (fun t : Y × C => dy t.1 * u t.2) x * (Gf (x a) * F x) ≤
      ε * ∑ x, pw (fun t : Y × C => dy t.1 * u t.2) x * F x := by
  obtain ⟨y0⟩ : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    simp at hdy1
  set e := Equiv.piSplitAt a (fun _ : I => Y × C) with he
  have he_a : ∀ p, e.symm p a = p.1 := by
    intro p; simp [e, Equiv.piSplitAt_symm_apply]
  have he_ne : ∀ p (j : {j // j ≠ a}), e.symm p j = p.2 j := by
    intro p j; simp [e, Equiv.piSplitAt_symm_apply, j.2]
  let F' : C → ({j // j ≠ a} → Y × C) → ℝ := fun c r => F (e.symm ((y0, c), r))
  let Pr : ({j // j ≠ a} → Y × C) → ℝ := fun r => ∏ j, dy (r j).1 * u (r j).2
  have hPr : ∀ r, 0 ≤ Pr r := fun r =>
    Finset.prod_nonneg fun j _ => mul_nonneg (hdy _) (hu _)
  have hsplit : ∀ y c r, e.symm ((y, c), r) = Function.update (e.symm ((y0, c), r)) a (y, c) := by
    intro y c r; funext j
    by_cases hj : j = a
    · subst hj; rw [Function.update_self, he_a]
    · rw [Function.update_of_ne hj, he_ne _ ⟨j, hj⟩, he_ne _ ⟨j, hj⟩]
  have hFe : ∀ y c r, F (e.symm ((y, c), r)) = F' c r := by
    intro y c r
    have h := hFi (e.symm ((y0, c), r)) y
    rw [he_a] at h
    rw [hsplit]; exact h
  have hpw : ∀ y c r, pw (fun t : Y × C => dy t.1 * u t.2) (e.symm ((y, c), r)) =
      dy y * u c * Pr r := by
    intro y c r
    unfold pw
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ a, he_a]
    simp only [he_ne, Pr]
  have key : ∀ g : Y × C → ℝ, ∑ x, pw (fun t : Y × C => dy t.1 * u t.2) x * (g (x a) * F x) =
      ∑ c, ∑ r, (u c * Pr r * F' c r) * ∑ y, dy y * g (y, c) := by
    intro g
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [hpw, hFe, he_a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have h1 := key Gf
  have h2 := key (fun _ => 1)
  simp only [one_mul, mul_one, hdy1] at h2
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hG c)
    (mul_nonneg (mul_nonneg (hu c) (hPr r)) (hF _))

end Weights
/-! ## The register, oracles and games -/

section Game

/-- Basis labels: hash input `(μ, w)`, hash output register `C`, and the rest `G`. -/
abbrev Lbl (Mu W C G : Type*) := (Mu × W) × C × G

/-- The state space. -/
abbrev Sp (Mu W C G : Type*) := EuclideanSpace ℂ (Lbl Mu W C G)

/-- The functionality-dependent part of the model (see the module docstring). -/
structure Iface (Mu W C G Out Un I : Type*) where
  /-- The functionality's step for unit `u`, given its output as a function of the `μ` read. -/
  sgn : Un → (Mu → Out) → Equiv.Perm (Lbl Mu W C G)
  /-- The `μ` recorded for attempt `i`, read from the rest of the register. -/
  muOf : I → G → Mu
  /-- The first hash query at which attempt `i`'s entry is active. -/
  act : I → ℕ
  /-- Attempts in lookup order, most recent first. -/
  prio : List I
  /-- Unit `u` runs just before hash query `slot u`. -/
  slot : Un → ℕ
  /-- Order of the units within a slot. -/
  uord : List Un

/-- An adversary: initial state, unitary `U n` before hash query `n` (and `U q_H` before the final
measurement), unitary `V u` before unit `u`, and the final projective measurement `K`. -/
structure Adv (Mu W C G Un : Type*) [Fintype Mu] [Fintype W] [Fintype C] [Fintype G] where
  init : Sp Mu W C G
  U : ℕ → Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G
  V : Un → Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G
  K : Submodule ℂ (Sp Mu W C G)

/-- Per-attempt classical data: the challenge `c̃` and, if accepted, `(z, point)`. -/
abbrev Dat (W C Z : Type*) := C × Option (Z × W)

/-- The game logic: a unit's output and the entries programmed, as functions of the data. -/
structure Logic (W C Z Out Un I : Type*) where
  outD : Un → (I → Dat W C Z) → Out
  entD : (I → Dat W C Z) → I → Option (W × C)

/-- An abstract attempt: mask weights, HighBits, and the response `(b, z)`. -/
structure Att (Mk W C Z : Type*) where
  dy : Mk → ℝ
  wOf : Mk → W
  respond : Mk → C → Bool × Z

/-- The simulator's attempt: weights `sa c̃ o` of the simulated opening and the point. -/
structure SimAtt (W C Z : Type*) where
  sa : C → Option Z → ℝ
  simPoint : Z → C → W

variable {Mu W C G Z Mk Out Un I : Type*}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Fintype Mk] [Fintype Un] [DecidableEq Un]
  [Fintype I] [DecidableEq I]

/-- `some (z, wOf y)` if the attempt accepts, `none` if it rejects. -/
def Att.realOut (P : Att Mk W C Z) (y : Mk) (c : C) : Option (Z × W) :=
  if (P.respond y c).1 then some ((P.respond y c).2, P.wOf y) else none

/-- The data of a real attempt with mask `y` and challenge `c̃`. -/
def Att.dat (P : Att Mk W C Z) (t : Mk × C) : Dat W C Z := (t.2, P.realOut t.1 t.2)

/-- The weight of `(y, c̃)`: `dy y` times uniform `c̃`. -/
noncomputable def Att.dR (P : Att Mk W C Z) (t : Mk × C) : ℝ :=
  P.dy t.1 * (Fintype.card C : ℝ)⁻¹

/-- The data of a simulated attempt. -/
def SimAtt.dat (S : SimAtt W C Z) (t : C × Option Z) : Dat W C Z :=
  (t.1, t.2.map fun z => (z, S.simPoint z t.1))

/-- The weight of a simulated `(c̃, o)`. -/
noncomputable def SimAtt.dS (S : SimAtt W C Z) (t : C × Option Z) : ℝ :=
  (Fintype.card C : ℝ)⁻¹ * S.sa t.1 t.2

/-- The oracle permutation `|x, y, g⟩ ↦ |x, y + O(x; g), g⟩`. -/
def hashEquiv (O : Mu × W → G → C) : Lbl Mu W C G ≃ Lbl Mu W C G where
  toFun m := (m.1, m.2.1 + O m.1 m.2.2, m.2.2)
  invFun m := (m.1, m.2.1 - O m.1 m.2.2, m.2.2)
  left_inv m := by simp
  right_inv m := by simp

/-- First match in an association list. -/
def look {α β : Type*} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | e :: l, x => if e.1 = x then some e.2 else look l x

/-- Two `filterMap`s give the same lookup at `x` if at each index they agree, or the second
drops an entry whose key is not `x`. -/
theorem look_filterMap_congr {α β ι : Type*} [DecidableEq α] (l : List ι)
    (F₁ F₂ : ι → Option (α × β)) (x : α)
    (h : ∀ i ∈ l, F₂ i = F₁ i ∨ (F₂ i = none ∧ ∀ e ∈ F₁ i, e.1 ≠ x)) :
    look (l.filterMap F₁) x = look (l.filterMap F₂) x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih' := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    rcases h i List.mem_cons_self with h2 | ⟨h2, hne⟩
    · rw [List.filterMap_cons, List.filterMap_cons, h2]
      cases F₁ i with
      | none => exact ih'
      | some e => simp only [look, ih']
    · rw [List.filterMap_cons, List.filterMap_cons, h2]
      cases hF : F₁ i with
      | none => exact ih'
      | some e =>
        have : e.1 ≠ x := hne e (by simp [hF])
        simp only [look, this, ite_false, ih']

variable (F : Iface Mu W C G Out Un I) (A : Adv Mu W C G Un) (L : Logic W C Z Out Un I)
  (P : Att Mk W C Z) (S : SimAtt W C Z) (qH : ℕ)

/-- The programmed entries active at hash query `n`, most recent first. -/
def entries (ent : I → Option (W × C)) (n : ℕ) (g : G) : List ((Mu × W) × C) :=
  F.prio.filterMap fun i =>
    if F.act i ≤ n then (ent i).map fun wc => ((F.muOf i g, wc.1), wc.2) else none

/-- The oracle's value at hash query `n`: the latest active programmed entry, else `H x`. -/
def progO (H : Mu × W → C) (ent : I → Option (W × C)) (n : ℕ) (x : Mu × W) (g : G) : C :=
  (look (entries F ent n g) x).getD (H x)

/-- The hash oracle at query `n`: `P_n(X, Y : st) = (X, Y ⊕ O_n(X; st), st)`. -/
noncomputable def orc (H : Mu × W → C) (ent : I → Option (W × C)) (n : ℕ) :
    Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G :=
  permU (hashEquiv (progO F H ent n))

/-- The units run before hash query `n`, each preceded by the adversary's `V u`. -/
noncomputable def blk (fo : Un → Mu → Out) (n : ℕ) : Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G :=
  F.uord.foldl (fun acc u => if F.slot u = n then
    acc.trans ((A.V u).trans (permU (F.sgn u (fo u)))) else acc) (LinearIsometryEquiv.refl ℂ _)

/-- The distinguisher `D` for one sample of the game randomness: a `q_H`-query algorithm whose
unitaries interleave the adversary's with the functionality's steps. -/
noncomputable def dAlg (fo : Un → Mu → Out) : QAlg (Sp Mu W C G) :=
  ⟨A.init, fun n => (blk F A fo n).trans (A.U n)⟩

/-- Acceptance probability for one sample: unit outputs `fo`, entries `ent`, base oracle `H`. -/
noncomputable def accRun (H : Mu × W → C) (fo : Un → Mu → Out) (ent : I → Option (W × C)) : ℝ :=
  acceptProb A.K ((dAlg F A fo).state (orc F H ent) qH)

/-- Uniform weight of the base oracle. -/
noncomputable def wH : ℝ := (Fintype.card (Mu × W → C) : ℝ)⁻¹

/-- Weight of a real sample `(H, (y_i, c̃_i)_i)`. -/
noncomputable def wR (j : (Mu × W → C) × (I → Mk × C)) : ℝ :=
  wH (Mu := Mu) (W := W) (C := C) * pw P.dR j.2

/-- `G₀` unit outputs: `c̃_i = H(μ, wOf y_i)` for the `μ` read. -/
def fo0 (H : Mu × W → C) (x : I → Mk × C) : Un → Mu → Out :=
  fun u μ => L.outD u fun i => P.dat ((x i).1, H (μ, P.wOf (x i).1))

/-- `G₁`/`G₂` unit outputs: fresh `c̃_i`. -/
def fo1 (x : I → Mk × C) : Un → Mu → Out := fun u _ => L.outD u fun i => P.dat (x i)

/-- `G₁` entries: every attempt programs `H(μ, wOf y_i) := c̃_i`. -/
def ent1 (x : I → Mk × C) : I → Option (W × C) := fun i => some (P.wOf (x i).1, (x i).2)

/-- Acceptance probability of the data-level run (`G₂`, `G₃`). -/
noncomputable def accD (H : Mu × W → C) (d : I → Dat W C Z) : ℝ :=
  accRun F A qH H (fun u _ => L.outD u d) (L.entD d)

/-- **`G₀`**: the real functionality. -/
noncomputable def accG0 : ℝ :=
  ∑ j : (Mu × W → C) × (I → Mk × C), wR P j * accRun F A qH j.1 (fo0 L P j.1 j.2) fun _ => none

/-- **`G₁`**: every attempt reprograms `H` at its point to a fresh `c̃`. -/
noncomputable def accG1 : ℝ :=
  ∑ j : (Mu × W → C) × (I → Mk × C), wR P j * accRun F A qH j.1 (fo1 L P j.2) (ent1 P j.2)

/-- **`G₂`**: only the entries of `entD` (accepted attempts / each batch's `i*`) are programmed. -/
noncomputable def accG2 : ℝ :=
  ∑ j : (Mu × W → C) × (I → Mk × C), wR P j * accD F A L qH j.1 fun i => P.dat (j.2 i)

/-- **`G₃`** `= Sim`: simulated `(c̃, o)` and points `simPoint z c̃`. -/
noncomputable def accG3 : ℝ :=
  ∑ j : (Mu × W → C) × (I → C × Option Z),
    (wH (Mu := Mu) (W := W) (C := C) * pw S.dS j.2) * accD F A L qH j.1 fun i => S.dat (j.2 i)

/-! ## `G₂ = G₃` -/

theorem dR_fiber (v : Dat W C Z) :
    ∑ t with P.dat t = v, P.dR t =
      (∑ y with P.realOut y v.1 = v.2, P.dy y) * (Fintype.card C : ℝ)⁻¹ := by
  obtain ⟨c, o⟩ := v
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Att.dat, Att.dR, Prod.mk.injEq]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc; simp [hc]
  · simp

theorem dS_fiber (v : Dat W C Z) :
    ∑ t with S.dat t = v, S.dS t =
      (Fintype.card C : ℝ)⁻¹ * ∑ o with o.map (fun z => (z, S.simPoint z v.1)) = v.2, S.sa v.1 o := by
  obtain ⟨c, o⟩ := v
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun o' _ => ?_
    simp [SimAtt.dat, SimAtt.dS]
  · intro c' _ hc
    refine Finset.sum_eq_zero fun o' _ => ?_
    simp [SimAtt.dat, hc]
  · simp

/-- **`G₂ = G₃`** from the shift lemma (`lem:shift`) as an identity of finite distributions: for
every `c̃`, the real `(b, z, point)` has the distribution of the simulator's. -/
theorem g2_eq_g3
    (hshift : ∀ c o, ∑ y with P.realOut y c = o, P.dy y =
      ∑ o' with o'.map (fun z => (z, S.simPoint z c)) = o, S.sa c o') :
    accG2 F A L P qH = accG3 F A L S qH := by
  unfold accG2 accG3
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  simp only [wR, mul_assoc, ← Finset.mul_sum]
  congr 1
  refine sum_pw_comp P.dR S.dS P.dat S.dat (fun v => ?_) (accD F A L qH H)
  rw [dR_fiber, dS_fiber, hshift, mul_comm]

end Game
/-! ## `G₁ → G₂`: fixed-permutation O2H and the conditioning step -/

section Hops

variable {Mu W C G Z Mk Out Un I : Type*}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Fintype Mk] [Fintype Un] [DecidableEq Un]
  [Fintype I] [DecidableEq I]
variable (F : Iface Mu W C G Out Un I) (A : Adv Mu W C G Un) (L : Logic W C Z Out Un I)
  (P : Att Mk W C Z) (S : SimAtt W C Z) (qH : ℕ)

/-- The state at hash query `n` of the data-level run (`G₂` for real data). -/
noncomputable def stD (H : Mu × W → C) (d : I → Dat W C Z) (n : ℕ) : Sp Mu W C G :=
  (dAlg F A (fun u _ => L.outD u d)).state (orc F H (L.entD d)) n

theorem stD_congr (H : Mu × W → C) (d d' : I → Dat W C Z) (he : L.entD d' = L.entD d)
    (ho : ∀ u, L.outD u d' = L.outD u d) (n : ℕ) :
    stD F A L H d' n = stD F A L H d n := by
  unfold stD
  have : (fun (u : Un) (_ : Mu) => L.outD u d') = fun u _ => L.outD u d :=
    funext fun u => funext fun _ => ho u
  rw [this, he]

theorem norm_stD (hinit : ‖A.init‖ = 1) (H : Mu × W → C) (d : I → Dat W C Z) (n : ℕ) :
    ‖stD F A L H d n‖ = 1 := by
  unfold stD; rw [QAlg.norm_state]; exact hinit

/-- The guessing event for attempt `a` at hash query `n` (in the `G₂` run with real samples `x`):
`a` is active, unprogrammed in `G₂`, and the query input is its point `(μ_a, wOf y_a)`. -/
def predA (x : I → Mk × C) (n : ℕ) (a : I) (m : Lbl Mu W C G) : Prop :=
  F.act a ≤ n ∧ L.entD (fun i => P.dat (x i)) a = none ∧ m.1 = (F.muOf a m.2.2, P.wOf (x a).1)

instance predA.dec (x : I → Mk × C) (n : ℕ) (a : I) : DecidablePred (predA F L P x n a) :=
  fun m => by unfold predA; infer_instance

/-- The set where `P₀` (`G₂`) and `P₁` (`G₁`) may differ at query `n`: some active attempt is
unprogrammed in `G₂` and the query input is its point. -/
def predAll (x : I → Mk × C) (n : ℕ) (m : Lbl Mu W C G) : Prop := ∃ a, predA F L P x n a m

instance predAll.dec (x : I → Mk × C) (n : ℕ) : DecidablePred (predAll F L P x n) :=
  fun m => by unfold predAll; infer_instance

theorem dR_nonneg (hdy : ∀ y, 0 ≤ P.dy y) (t : Mk × C) : 0 ≤ P.dR t :=
  mul_nonneg (hdy _) (by positivity)

theorem dR_sum (hdy1 : ∑ y, P.dy y = 1) : ∑ t, P.dR t = 1 := by
  have hC : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp only [Att.dR, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.sum_mul, hdy1, one_mul, mul_inv_cancel₀ hC]

theorem wR_nonneg (hdy : ∀ y, 0 ≤ P.dy y) (j : (Mu × W → C) × (I → Mk × C)) : 0 ≤ wR P j :=
  mul_nonneg (by unfold wH; positivity) (pw_nonneg _ (dR_nonneg P hdy) _)

theorem wR_sum (hdy1 : ∑ y, P.dy y = 1) : ∑ j : (Mu × W → C) × (I → Mk × C), wR P j = 1 := by
  have hC : (Fintype.card (Mu × W → C) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp only [wR, ← Finset.mul_sum, sum_pw P.dR (dR_sum P hdy1), mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, wH]
  exact mul_inv_cancel₀ hC

/-- Union bound for computational-basis measurements. -/
theorem basisProb_le_sum {M ι : Type*} [Fintype M] [DecidableEq M] [Fintype ι]
    (p : M → Prop) [DecidablePred p] (Q : ι → M → Prop) [∀ a, DecidablePred (Q a)]
    (hp : ∀ m, p m → ∃ a, Q a m) (v : EuclideanSpace ℂ M) :
    basisProb p v ≤ ∑ a, basisProb (Q a) v := by
  unfold basisProb
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs with h
  · obtain ⟨a, ha⟩ := hp m h
    calc ‖v m‖ ^ 2 = if Q a m then ‖v m‖ ^ 2 else 0 := by simp [ha]
      _ ≤ ∑ a, if Q a m then ‖v m‖ ^ 2 else 0 :=
          Finset.single_le_sum (f := fun a => if Q a m then ‖v m‖ ^ 2 else 0)
            (fun a _ => by split_ifs <;> positivity) (Finset.mem_univ a)
  · exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity

/-- **The conditioning step** (`thm:qrej`, `G₂`; Devevey et al. Lemmas 11–12). In the `P₀`
(`G₂`) world, for a fixed base oracle, query index `n` and attempt `a`, the probability that `a` is
unprogrammed and measuring the `n`-th query gives `a`'s point is at most `ε`. On that event the
state equals the `G₂` state with `a` forced to "rejected" (`hforce`), which does not depend on the
mask `y_a`; averaging over `y_a` first gives `Pr[wOf y_a = w] ≤ ε` for each basis label. -/
theorem guess_att_le (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hforce : ∀ (d : I → Dat W C Z) a, L.entD d a = none →
      L.entD (Function.update d a ((d a).1, none)) = L.entD d ∧
        ∀ u, L.outD u (Function.update d a ((d a).1, none)) = L.outD u d)
    (H : Mu × W → C) (n : ℕ) (a : I) :
    ∑ x : I → Mk × C, pw P.dR x *
      basisProb (predA F L P x n a) (stD F A L H (fun i => P.dat (x i)) n) ≤ ε := by
  set Φ : (I → Mk × C) → Sp Mu W C G := fun x =>
    stD F A L H (Function.update (fun i => P.dat (x i)) a ((x a).2, none)) n with hΦ
  set Gf : Lbl Mu W C G → Mk × C → ℝ := fun m t => if m.1.2 = P.wOf t.1 then 1 else 0 with hGf
  have hpt : ∀ x, basisProb (predA F L P x n a) (stD F A L H (fun i => P.dat (x i)) n) ≤
      ∑ m, Gf m (x a) * ‖Φ x m‖ ^ 2 := by
    intro x
    unfold basisProb
    refine Finset.sum_le_sum fun m _ => ?_
    split_ifs with hm
    · obtain ⟨_, hnone, hx⟩ := hm
      have hw : m.1.2 = P.wOf (x a).1 := by rw [hx]
      have hst := stD_congr F A L H _ _ (hforce _ a hnone).1 (hforce _ a hnone).2 n
      simp only [Gf, hw, ite_true, one_mul, Φ]
      exact le_of_eq (congrArg (fun v : Sp Mu W C G => ‖v m‖ ^ 2) hst.symm)
    · exact mul_nonneg (by simp only [Gf]; split_ifs <;> norm_num) (by positivity)
  have hF0 : ∀ m x, 0 ≤ ‖Φ x m‖ ^ 2 := fun _ _ => by positivity
  have hFi : ∀ m x y, ‖Φ (Function.update x a (y, (x a).2)) m‖ ^ 2 = ‖Φ x m‖ ^ 2 := by
    intro m x y
    have : Function.update (fun i => P.dat (Function.update x a (y, (x a).2) i)) a
        ((Function.update x a (y, (x a).2) a).2, none) =
        Function.update (fun i => P.dat (x i)) a ((x a).2, none) := by
      funext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    simp only [Φ, this]
  have hG : ∀ m c, ∑ y, P.dy y * Gf m (y, c) ≤ ε := by
    intro m c
    calc ∑ y, P.dy y * Gf m (y, c) = ∑ y with P.wOf y = m.1.2, P.dy y := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Gf]
          by_cases h : P.wOf y = m.1.2
          · simp [h]
          · simp [h, Ne.symm h]
      _ ≤ ε := hent _
  have hnorm : ∀ x, ‖Φ x‖ = 1 := fun x => norm_stD F A L hinit H _ n
  calc ∑ x : I → Mk × C, pw P.dR x *
        basisProb (predA F L P x n a) (stD F A L H (fun i => P.dat (x i)) n)
      ≤ ∑ x : I → Mk × C, pw P.dR x * ∑ m, Gf m (x a) * ‖Φ x m‖ ^ 2 :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hpt x) (pw_nonneg _ (dR_nonneg P hdy) x)
    _ = ∑ m, ∑ x : I → Mk × C, pw P.dR x * (Gf m (x a) * ‖Φ x m‖ ^ 2) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ m, ε * ∑ x : I → Mk × C, pw P.dR x * ‖Φ x m‖ ^ 2 :=
        Finset.sum_le_sum fun m _ =>
          sum_pw_indep P.dy (fun _ => (Fintype.card C : ℝ)⁻¹) hdy hdy1 (fun _ => by positivity)
            a (Gf m) ε (hG m) (fun x => ‖Φ x m‖ ^ 2) (hF0 m) (hFi m)
    _ = ε * ∑ x : I → Mk × C, pw P.dR x * ‖Φ x‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    _ = ε := by
        simp only [hnorm, one_pow, mul_one, sum_pw P.dR (dR_sum P hdy1)]

/-- `ε ≥ 0` follows from the min-entropy hypothesis. -/
theorem eps_nonneg (hdy1 : ∑ y, P.dy y = 1) {ε : ℝ}
    (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε) : 0 ≤ ε := by
  have h1 : (1 : ℝ) ≤ Fintype.card W * ε := by
    calc (1 : ℝ) = ∑ w, ∑ y with P.wOf y = w, P.dy y := by
          rw [Finset.sum_fiberwise]; exact hdy1.symm
      _ ≤ ∑ _w : W, ε := Finset.sum_le_sum fun w _ => hent w
      _ = Fintype.card W * ε := by simp
  by_contra h
  rw [not_le] at h
  have : (Fintype.card W : ℝ) * ε ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
  linarith

/-- **`ε_ow ≤ |I| ε`**: the guessing probability of the O2H step (uniform hash query, measured in
the `P₀ = G₂` world, averaged over the game randomness). -/
theorem guess_le (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hforce : ∀ (d : I → Dat W C Z) a, L.entD d a = none →
      L.entD (Function.update d a ((d a).1, none)) = L.entD d ∧
        ∀ u, L.outD u (Function.update d a ((d a).1, none)) = L.outD u d) :
    ∑ j : (Mu × W → C) × (I → Mk × C), wR P j *
      (dAlg F A (fo1 L P j.2)).guessProb (orc F j.1 (L.entD fun i => P.dat (j.2 i)))
        (fun n => mask (predAll F L P j.2 n)) qH ≤ Fintype.card I * ε := by
  have hε := eps_nonneg P hdy1 hent
  -- per query index
  have hn : ∀ n, ∑ j : (Mu × W → C) × (I → Mk × C), wR P j *
      basisProb (predAll F L P j.2 n) (stD F A L j.1 (fun i => P.dat (j.2 i)) n) ≤
        Fintype.card I * ε := by
    intro n
    calc ∑ j : (Mu × W → C) × (I → Mk × C), wR P j *
          basisProb (predAll F L P j.2 n) (stD F A L j.1 (fun i => P.dat (j.2 i)) n)
        ≤ ∑ j : (Mu × W → C) × (I → Mk × C), wR P j * ∑ a,
          basisProb (predA F L P j.2 n a) (stD F A L j.1 (fun i => P.dat (j.2 i)) n) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (basisProb_le_sum _ _ (fun m hm => hm) _) (wR_nonneg P hdy j)
      _ = ∑ a, ∑ H : Mu × W → C, wH (Mu := Mu) (W := W) (C := C) *
          ∑ x : I → Mk × C, pw P.dR x *
            basisProb (predA F L P x n a) (stD F A L H (fun i => P.dat (x i)) n) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun H _ => ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [wR]; ring
      _ ≤ ∑ _a : I, ∑ _H : Mu × W → C, wH (Mu := Mu) (W := W) (C := C) * ε :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun H _ =>
            mul_le_mul_of_nonneg_left
              (guess_att_le F A L P hinit hdy hdy1 hent hforce H n a) (by unfold wH; positivity)
      _ = Fintype.card I * ε := by
          have hC : (Fintype.card (Mu × W → C) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, wH]
          field_simp
  unfold QAlg.guessProb
  simp only [norm_mask_sq]
  calc ∑ j : (Mu × W → C) × (I → Mk × C), wR P j * ((1 / (qH : ℝ)) * ∑ i ∈ Finset.range qH,
        basisProb (predAll F L P j.2 i)
          ((dAlg F A (fo1 L P j.2)).state (orc F j.1 (L.entD fun i => P.dat (j.2 i))) i))
      = (1 / (qH : ℝ)) * ∑ i ∈ Finset.range qH, ∑ j : (Mu × W → C) × (I → Mk × C), wR P j *
          basisProb (predAll F L P j.2 i) (stD F A L j.1 (fun i => P.dat (j.2 i)) i) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold stD fo1; ring
    _ ≤ (1 / (qH : ℝ)) * ∑ _i ∈ Finset.range qH, (Fintype.card I * ε) := by
        gcongr with i
        exact hn i
    _ ≤ Fintype.card I * ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos qH with h0 | hpos
        · subst h0; simp; positivity
        · have : (0 : ℝ) < qH := by exact_mod_cast hpos
          rw [← mul_assoc, one_div, inv_mul_cancel₀ this.ne', one_mul]

/-- `ε_ow ≤ |I| ε / p₀`: the paper's form of the bound (`hp₀` enters only through `p₀ ≤ 1`). -/
theorem guess_le_p0 (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε p₀ : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ ∑ y with (P.respond y c).1 = false, P.dy y) (hp₀pos : 0 < p₀)
    (hforce : ∀ (d : I → Dat W C Z) a, L.entD d a = none →
      L.entD (Function.update d a ((d a).1, none)) = L.entD d ∧
        ∀ u, L.outD u (Function.update d a ((d a).1, none)) = L.outD u d) :
    ∑ j : (Mu × W → C) × (I → Mk × C), wR P j *
      (dAlg F A (fo1 L P j.2)).guessProb (orc F j.1 (L.entD fun i => P.dat (j.2 i)))
        (fun n => mask (predAll F L P j.2 n)) qH ≤ Fintype.card I * ε / p₀ := by
  refine (guess_le F A L P qH hinit hdy hdy1 hent hforce).trans ?_
  have hp1 : p₀ ≤ 1 := by
    refine (hp₀ 0).trans ?_
    rw [Finset.sum_filter, ← hdy1]
    exact Finset.sum_le_sum fun y _ => by split_ifs <;> simp [hdy y]
  exact le_div_self (mul_nonneg (Nat.cast_nonneg _) (eps_nonneg P hdy1 hent)) hp₀pos hp1

/-- `P₀` (`G₂`) and `P₁` (`G₁`) agree outside `predAll`. -/
theorem orc_agree
    (hsub : ∀ (x : I → Mk × C) a, L.entD (fun i => P.dat (x i)) a = none ∨
      L.entD (fun i => P.dat (x i)) a = ent1 P x a)
    (H : Mu × W → C) (x : I → Mk × C) (n : ℕ) (m : Lbl Mu W C G) (hm : ¬ predAll F L P x n m) :
    hashEquiv (progO F H (L.entD fun i => P.dat (x i)) n) m =
      hashEquiv (progO F H (ent1 P x) n) m := by
  have hO : progO F H (L.entD fun i => P.dat (x i)) n m.1 m.2.2 =
      progO F H (ent1 P x) n m.1 m.2.2 := by
    unfold progO entries
    congr 1
    refine (look_filterMap_congr _ _ _ _ fun i _ => ?_).symm
    by_cases hact : F.act i ≤ n
    · rcases hsub x i with h | h
      · right
        refine ⟨by simp [hact, h], fun e he => ?_⟩
        simp only [hact, ite_true, ent1, Option.map_some, Option.mem_def,
          Option.some.injEq] at he
        subst he
        intro heq
        exact hm ⟨i, hact, h, heq.symm⟩
      · left; simp [hact, h]
    · left; simp [hact]
  simp only [hashEquiv, Equiv.coe_fn_mk, hO]

/-- **`G₁ → G₂`** (fixed-permutation O2H, JST21 Thm. 1 via `o2h_avg`, guessing game in the `P₀`
world): `|G₁ - G₂| ≤ 2 q_H √(|I| ε)`. -/
theorem g1_g2_le (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hsub : ∀ (x : I → Mk × C) a, L.entD (fun i => P.dat (x i)) a = none ∨
      L.entD (fun i => P.dat (x i)) a = ent1 P x a)
    (hforce : ∀ (d : I → Dat W C Z) a, L.entD d a = none →
      L.entD (Function.update d a ((d a).1, none)) = L.entD d ∧
        ∀ u, L.outD u (Function.update d a ((d a).1, none)) = L.outD u d) :
    |accG1 F A L P qH - accG2 F A L P qH| ≤ 2 * qH * Real.sqrt (Fintype.card I * ε) := by
  have h := o2h_avg Finset.univ (wR P) (fun j _ => wR_nonneg P hdy j) (wR_sum P hdy1)
    (fun j => dAlg F A (fo1 L P j.2)) (fun _ => hinit)
    (fun j => orc F j.1 (L.entD fun i => P.dat (j.2 i))) (fun j => orc F j.1 (ent1 P j.2))
    (fun j n => mask (predAll F L P j.2 n))
    (fun j n v => permU_agree _ _ _ (fun m hm => orc_agree F L P hsub j.1 j.2 n m hm) v)
    (fun _ => A.K) qH
  have e : accG2 F A L P qH - accG1 F A L P qH = ∑ j ∈ Finset.univ, wR P j *
      (acceptProb A.K ((dAlg F A (fo1 L P j.2)).state
          (orc F j.1 (L.entD fun i => P.dat (j.2 i))) qH) -
        acceptProb A.K ((dAlg F A (fo1 L P j.2)).state (orc F j.1 (ent1 P j.2)) qH)) := by
    unfold accG1 accG2 accD accRun
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub]; rfl
  rw [abs_sub_comm, e]
  refine h.trans ?_
  gcongr
  exact guess_le F A L P qH hinit hdy hdy1 hent hforce

end Hops
/-! ## Assembly -/

section Main

variable {Mu W C G Z Mk Out Un I : Type*}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Fintype Mk] [Fintype Un] [DecidableEq Un]
  [Fintype I] [DecidableEq I]
variable (F : Iface Mu W C G Out Un I) (A : Adv Mu W C G Un) (L : Logic W C Z Out Un I)
  (P : Att Mk W C Z) (S : SimAtt W C Z) (qH : ℕ)

theorem p0_le_one (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1) {p₀ : ℝ}
    (hp₀ : ∀ c, p₀ ≤ ∑ y with (P.respond y c).1 = false, P.dy y) : p₀ ≤ 1 := by
  refine (hp₀ 0).trans ?_
  rw [Finset.sum_filter, ← hdy1]
  exact Finset.sum_le_sum fun y _ => by split_ifs <;> simp [hdy y]

/-- **Generic form of `thm:qrej`** (`A_all = |I|`), with the tighter O2H term
`2 q_H √(A_all ε)`. -/
theorem core_bound (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hsub : ∀ (x : I → Mk × C) a, L.entD (fun i => P.dat (x i)) a = none ∨
      L.entD (fun i => P.dat (x i)) a = ent1 P x a)
    (hforce : ∀ (d : I → Dat W C Z) a, L.entD d a = none →
      L.entD (Function.update d a ((d a).1, none)) = L.entD d ∧
        ∀ u, L.outD u (Function.update d a ((d a).1, none)) = L.outD u d)
    (hshift : ∀ c o, ∑ y with P.realOut y c = o, P.dy y =
      ∑ o' with o'.map (fun z => (z, S.simPoint z c)) = o, S.sa c o')
    (hrepro : |accG0 F A L P qH - accG1 F A L P qH| ≤
      (Fintype.card I : ℝ) * (Real.sqrt (((qH + Fintype.card I : ℕ) : ℝ) * ε) +
        ((qH + Fintype.card I : ℕ) : ℝ) * ε / 2)) :
    |accG0 F A L P qH - accG3 F A L S qH| ≤
      (Fintype.card I : ℝ) * (Real.sqrt (((qH + Fintype.card I : ℕ) : ℝ) * ε) +
        ((qH + Fintype.card I : ℕ) : ℝ) * ε / 2) +
      2 * qH * Real.sqrt (Fintype.card I * ε) := by
  rw [← g2_eq_g3 F A L P S qH hshift]
  calc |accG0 F A L P qH - accG2 F A L P qH|
      ≤ |accG0 F A L P qH - accG1 F A L P qH| + |accG1 F A L P qH - accG2 F A L P qH| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add hrepro (g1_g2_le F A L P qH hinit hdy hdy1 hent hsub hforce)

/-- **Generic form of `thm:qrej`**, the paper's bound
`A_all (√((q_H + A_all) ε) + ½ (q_H + A_all) ε) + 2 q_H √(A_all ε / p₀)`. -/
theorem core_bound_p0 (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y)
    (hdy1 : ∑ y, P.dy y = 1) {ε p₀ : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ ∑ y with (P.respond y c).1 = false, P.dy y) (hp₀pos : 0 < p₀)
    (hsub : ∀ (x : I → Mk × C) a, L.entD (fun i => P.dat (x i)) a = none ∨
      L.entD (fun i => P.dat (x i)) a = ent1 P x a)
    (hforce : ∀ (d : I → Dat W C Z) a, L.entD d a = none →
      L.entD (Function.update d a ((d a).1, none)) = L.entD d ∧
        ∀ u, L.outD u (Function.update d a ((d a).1, none)) = L.outD u d)
    (hshift : ∀ c o, ∑ y with P.realOut y c = o, P.dy y =
      ∑ o' with o'.map (fun z => (z, S.simPoint z c)) = o, S.sa c o')
    (hrepro : |accG0 F A L P qH - accG1 F A L P qH| ≤
      (Fintype.card I : ℝ) * (Real.sqrt (((qH + Fintype.card I : ℕ) : ℝ) * ε) +
        ((qH + Fintype.card I : ℕ) : ℝ) * ε / 2)) :
    |accG0 F A L P qH - accG3 F A L S qH| ≤
      (Fintype.card I : ℝ) * (Real.sqrt (((qH + Fintype.card I : ℕ) : ℝ) * ε) +
        ((qH + Fintype.card I : ℕ) : ℝ) * ε / 2) +
      2 * qH * Real.sqrt (Fintype.card I * ε / p₀) := by
  refine (core_bound F A L P S qH hinit hdy hdy1 hent hsub hforce hshift hrepro).trans ?_
  gcongr
  exact le_div_self (mul_nonneg (Nat.cast_nonneg _) (eps_nonneg P hdy1 hent)) hp₀pos
    (p0_le_one P hdy hdy1 hp₀)

end Main

/-! ## `thm:qrej`: one attempt per unit -/

section RejInst

variable {Mu W C G Z Mk : Type*}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Fintype Mk]

/-- Sequential signing: attempt `r` outputs `(c̃, z if accepted)` and programs `H(μ ‖ w) := c̃`
iff accepted. -/
def rejLogic (nA : ℕ) : Logic W C Z (C × Option Z) (Fin nA) (Fin nA) where
  outD r d := ((d r).1, (d r).2.map Prod.fst)
  entD d r := (d r).2.map fun zw => (zw.2, (d r).1)

/-- Sequential signing: attempt `r` runs before hash query `slot r`, attempts in index order. -/
def rejIface {nA : ℕ} (sgn : Fin nA → (Mu → C × Option Z) → Equiv.Perm (Lbl Mu W C G))
    (muOf : Fin nA → G → Mu) (slot : Fin nA → ℕ) :
    Iface Mu W C G (C × Option Z) (Fin nA) (Fin nA) :=
  ⟨sgn, muOf, slot, (List.finRange nA).reverse, slot, List.finRange nA⟩

theorem rej_hsub {nA : ℕ} (P : Att Mk W C Z) (x : Fin nA → Mk × C) (a : Fin nA) :
    (rejLogic nA).entD (fun i => P.dat (x i)) a = none ∨
      (rejLogic nA).entD (fun i => P.dat (x i)) a = ent1 P x a := by
  simp only [rejLogic, Att.dat, Att.realOut, ent1]
  split_ifs <;> simp

theorem rej_hforce {nA : ℕ} (d : Fin nA → Dat W C Z) (a : Fin nA)
    (h : (rejLogic nA).entD d a = none) :
    (rejLogic nA).entD (Function.update d a ((d a).1, none)) = (rejLogic nA).entD d ∧
      ∀ u, (rejLogic nA).outD u (Function.update d a ((d a).1, none)) =
        (rejLogic (Z := Z) nA).outD u d := by
  have hd : (d a).2 = none := by simpa [rejLogic] using h
  have : Function.update d a ((d a).1, none) = d := by
    rw [Function.update_eq_self_iff]; exact Prod.ext rfl hd.symm
  rw [this]; exact ⟨rfl, fun _ => rfl⟩

end RejInst

/-! ## `cor:qbatch`: batches of `S` attempts -/

section BatchInst

variable {Mu W C G Z Mk : Type*}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Fintype Mk]

/-- The first accepted attempt `i*` of batch `k`, in index order. -/
def firstAcc {N S : ℕ} (d : Fin N × Fin S → Dat W C Z) (k : Fin N) : Option (Fin S) :=
  (List.finRange S).find? fun s => (d (k, s)).2.isSome

/-- Batched signing: batch `k` outputs all its `c̃`'s and `(i*, z)` for its first accepted
attempt; only `i*` is programmed. -/
def batchLogic (N S : ℕ) :
    Logic W C Z ((Fin S → C) × Option (Fin S × Z)) (Fin N) (Fin N × Fin S) where
  outD k d := (fun s => (d (k, s)).1,
    (firstAcc d k).bind fun s => (d (k, s)).2.map fun zw => (s, zw.1))
  entD d i := if firstAcc d i.1 = some i.2 then (d i).2.map fun zw => (zw.2, (d i).1) else none

/-- Batched signing: batch `k` runs before hash query `slot k`; its attempts share the recorded
`μ`; lookups are most recent batch first, and within a batch highest index first. -/
def batchIface {N S : ℕ}
    (sgn : Fin N → (Mu → (Fin S → C) × Option (Fin S × Z)) → Equiv.Perm (Lbl Mu W C G))
    (muOf : Fin N → G → Mu) (slot : Fin N → ℕ) :
    Iface Mu W C G ((Fin S → C) × Option (Fin S × Z)) (Fin N) (Fin N × Fin S) :=
  ⟨sgn, fun i => muOf i.1, fun i => slot i.1,
    (List.finRange N).reverse.flatMap fun k => (List.finRange S).reverse.map fun s => (k, s),
    slot, List.finRange N⟩

theorem find?_eq_of_le {α : Type*} (l : List α) (p p' : α → Bool)
    (hle : ∀ x, p' x = true → p x = true) (hres : ∀ x, l.find? p = some x → p' x = true) :
    l.find? p' = l.find? p := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases hy : p y = true
    · have hy' : p' y = true := hres y (by simp [hy])
      simp [hy, hy']
    · have hyf : p y = false := by simpa using hy
      have hy' : p' y = false := by
        cases h : p' y
        · rfl
        · exact absurd (hle y h) hy
      simp only [List.find?_cons, hy', hyf]
      exact ih fun x hx => hres x (by simpa [List.find?_cons, hyf] using hx)

theorem batch_hsub {N S : ℕ} (P : Att Mk W C Z) (x : Fin N × Fin S → Mk × C)
    (a : Fin N × Fin S) :
    (batchLogic N S).entD (fun i => P.dat (x i)) a = none ∨
      (batchLogic N S).entD (fun i => P.dat (x i)) a = ent1 P x a := by
  simp only [batchLogic]
  split_ifs
  · simp only [Att.dat, Att.realOut, ent1]
    split_ifs <;> simp
  · left; rfl

theorem batch_hforce {N S : ℕ} (d : Fin N × Fin S → Dat W C Z) (a : Fin N × Fin S)
    (h : (batchLogic N S).entD d a = none) :
    (batchLogic N S).entD (Function.update d a ((d a).1, none)) = (batchLogic N S).entD d ∧
      ∀ u, (batchLogic N S).outD u (Function.update d a ((d a).1, none)) =
        (batchLogic (Z := Z) N S).outD u d := by
  by_cases hd : (d a).2 = none
  · have : Function.update d a ((d a).1, none) = d := by
      rw [Function.update_eq_self_iff]; exact Prod.ext rfl hd.symm
    rw [this]; exact ⟨rfl, fun _ => rfl⟩
  set d' := Function.update d a ((d a).1, none) with hd'
  have hne : firstAcc d a.1 ≠ some a.2 := by
    intro hf
    apply hd
    simpa [batchLogic, hf] using h
  have hd'ne : ∀ i, i ≠ a → d' i = d i := fun i hi => Function.update_of_ne hi _ _
  have hfa : ∀ k, firstAcc d' k = firstAcc d k := by
    intro k
    unfold firstAcc
    apply find?_eq_of_le
    · intro s hs
      by_cases hks : (k, s) = a
      · rw [hks] at hs; simp [d'] at hs
      · rwa [hd'ne _ hks] at hs
    · intro s hs
      have hks : (k, s) ≠ a := by
        rintro rfl; exact hne hs
      rw [hd'ne _ hks]
      have h2 := List.find?_some hs
      simpa using h2
  refine ⟨?_, fun k => ?_⟩
  · funext i
    simp only [batchLogic, hfa]
    split_ifs with hi
    · have : i ≠ a := by rintro rfl; exact hne hi
      rw [hd'ne _ this]
    · rfl
  · simp only [batchLogic, hfa]
    congr 1
    · funext s
      by_cases hks : (k, s) = a
      · rw [hks]; simp [d']
      · rw [hd'ne _ hks]
    · cases hf : firstAcc d k with
      | none => rfl
      | some s =>
        have hks : (k, s) ≠ a := by rintro rfl; exact hne hf
        simp [hd'ne _ hks]

end BatchInst

end QRej

open QRej

section Final

variable {Mu W C G Z Mk : Type*}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Fintype Mk]

/-- **`thm:qrej`** (sec-minent.tex), QROM, in the basis-permutation model of `QModel`. For
`A_all` sequential attempts and any adversary making `q_H` quantum hash queries:
`|G₀ - Sim| ≤ A_all (√((q_H + A_all) ε) + ½ (q_H + A_all) ε) + 2 q_H √(A_all ε / p₀)`
(`ε = 2^{-H∞}`), given `hrepro` (`G₀ → G₁`, GHHM21 Thm. 1). Hypotheses: unit initial state;
`dy` a probability distribution; `hent` (`lem:minent`); `hp₀`, `p₀ > 0` (only `p₀ ≤ 1` is used);
`hshift` (`lem:shift`). `G₁ → G₂` is proved by `o2h_avg` with the conditioning step
(`guess_att_le`), `G₂ = G₃` from `hshift`. -/
theorem qrej_bound {nA : ℕ} (sgn : Fin nA → (Mu → C × Option Z) → Equiv.Perm (Lbl Mu W C G))
    (muOf : Fin nA → G → Mu) (slot : Fin nA → ℕ) (A : Adv Mu W C G (Fin nA))
    (P : Att Mk W C Z) (S : SimAtt W C Z) (qH : ℕ)
    (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε p₀ : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ ∑ y with (P.respond y c).1 = false, P.dy y) (hp₀pos : 0 < p₀)
    (hshift : ∀ c o, ∑ y with P.realOut y c = o, P.dy y =
      ∑ o' with o'.map (fun z => (z, S.simPoint z c)) = o, S.sa c o')
    (hrepro : |accG0 (rejIface sgn muOf slot) A (rejLogic nA) P qH -
        accG1 (rejIface sgn muOf slot) A (rejLogic nA) P qH| ≤
      (nA : ℝ) * (Real.sqrt (((qH + nA : ℕ) : ℝ) * ε) + ((qH + nA : ℕ) : ℝ) * ε / 2)) :
    |accG0 (rejIface sgn muOf slot) A (rejLogic nA) P qH -
        accG3 (rejIface sgn muOf slot) A (rejLogic nA) S qH| ≤
      (nA : ℝ) * (Real.sqrt (((qH + nA : ℕ) : ℝ) * ε) + ((qH + nA : ℕ) : ℝ) * ε / 2) +
        2 * qH * Real.sqrt (nA * ε / p₀) := by
  have hc : Fintype.card (Fin nA) = nA := Fintype.card_fin nA
  have key := core_bound_p0 (rejIface sgn muOf slot) A (rejLogic nA) P S qH hinit hdy hdy1 hent
    hp₀ hp₀pos (rej_hsub P) rej_hforce hshift (by rw [hc]; exact hrepro)
  rw [hc] at key
  exact key

/-- **`cor:qbatch`**: `N` batches of `S` attempts (`A_all = N S`), batch `k` before hash query
`slot k`, only each batch's first accepted attempt `i*` programmed in `G₂`; the same bound. -/
theorem qbatch_bound {N S : ℕ}
    (sgn : Fin N → (Mu → (Fin S → C) × Option (Fin S × Z)) → Equiv.Perm (Lbl Mu W C G))
    (muOf : Fin N → G → Mu) (slot : Fin N → ℕ) (A : Adv Mu W C G (Fin N))
    (P : Att Mk W C Z) (Sm : SimAtt W C Z) (qH : ℕ)
    (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε p₀ : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ ∑ y with (P.respond y c).1 = false, P.dy y) (hp₀pos : 0 < p₀)
    (hshift : ∀ c o, ∑ y with P.realOut y c = o, P.dy y =
      ∑ o' with o'.map (fun z => (z, Sm.simPoint z c)) = o, Sm.sa c o')
    (hrepro : |accG0 (batchIface sgn muOf slot) A (batchLogic N S) P qH -
        accG1 (batchIface sgn muOf slot) A (batchLogic N S) P qH| ≤
      ((N * S : ℕ) : ℝ) * (Real.sqrt (((qH + N * S : ℕ) : ℝ) * ε) +
        ((qH + N * S : ℕ) : ℝ) * ε / 2)) :
    |accG0 (batchIface sgn muOf slot) A (batchLogic N S) P qH -
        accG3 (batchIface sgn muOf slot) A (batchLogic N S) Sm qH| ≤
      ((N * S : ℕ) : ℝ) * (Real.sqrt (((qH + N * S : ℕ) : ℝ) * ε) +
        ((qH + N * S : ℕ) : ℝ) * ε / 2) +
        2 * qH * Real.sqrt (((N * S : ℕ) : ℝ) * ε / p₀) := by
  have hc : Fintype.card (Fin N × Fin S) = N * S := by simp
  have key := core_bound_p0 (batchIface sgn muOf slot) A (batchLogic N S) P Sm qH hinit hdy hdy1
    hent hp₀ hp₀pos (batch_hsub P) batch_hforce hshift (by rw [hc]; exact hrepro)
  rw [hc] at key
  exact key

end Final

end QROM
