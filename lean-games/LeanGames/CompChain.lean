import LeanGames.CompModel

/-!
# `thm:comp`: the generic hybrid chain and plumbing

* `tv_chain`: `TV(G₀, Gₙ) ≤ Σ_{i<n} TV(Gᵢ, Gᵢ₊₁)`.
* `prEvent_chain`: `Pr_{G₀}[E] ≤ Pr_{Gₙ}[E] + Σ_{i<n} TV(Gᵢ, Gᵢ₊₁)`.
* `tv_bind_le_prEvent`: per-sample identical-until-bad bounds integrate over a common first draw.
* `sampleFun_plant`: replacing one of `n` independent samples by a fresh one changes nothing.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace LeanGames.Comp

variable {α β γ : Type}

/-- **The hybrid chain (`thm:comp`, "summing the differences").** For games `G 0, …, G n`,
`TV(G 0, G n) ≤ Σ_{i<n} TV(G i, G (i+1))`.

Differences from the paper: none; the paper sums the per-hop differences of the forgery
probability, which `prEvent_chain` gives from this. -/
theorem tv_chain [MeasurableSpace α] (G : ℕ → ProbComp α) (n : ℕ) :
    measureETVDist (G 0) (G n) ≤ ∑ i ∈ Finset.range n, measureETVDist (G i) (G (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (measureETVDist_triangle _ _ _).trans (add_le_add ih le_rfl)

/-- Total variation on the discrete structure. -/
noncomputable def tv (mx my : ProbComp α) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  measureETVDist mx my

/-- **The hybrid chain on an event (`thm:comp`).** `Pr_{G 0}[E] ≤ Pr_{G n}[E] + Σ_{i<n} TV(G i,
G (i+1))`, for any event on a discrete output.

Differences from the paper: none (the outputs carry the discrete measurable structure). -/
theorem prEvent_chain (G : ℕ → ProbComp α) (n : ℕ) (E : α → Prop) :
    Pr{let z ← G 0}[E z] ≤ Pr{let z ← G n}[E z] + ∑ i ∈ Finset.range n, tv (G i) (G (i + 1)) := by
  let _ : MeasurableSpace α := ⊤
  exact (prEvent_le_prEvent_add_measureETVDist _ _ E measurable_from_top).trans
    (add_le_add le_rfl (tv_chain G n))

/-- Equal games are at `tv` zero. -/
theorem tv_eq_zero_of_evalDistEq {mx my : ProbComp α} (h : mx =ᵈ my) : tv mx my = 0 := by
  let _ : MeasurableSpace α := ⊤
  exact (measureETVDist_eq_zero_iff mx my).2 h.evalDist_eq

/-- Per-sample bounds integrate: if for every first draw `x` the two continuations are within
`Pr_{F x}[bad]`, the bound holds for the whole games with `F` run after the same draw. -/
theorem tv_bind_le_prEvent [MeasurableSpace γ] (mx : ProbComp β) (f g : β → ProbComp γ)
    (F : β → ProbComp α) (bad : α → Prop)
    (h : ∀ x ∈ support mx, measureETVDist (f x) (g x) ≤ Pr{let z ← F x}[bad z]) :
    measureETVDist (mx >>= f) (mx >>= g) ≤ Pr{let z ← mx >>= F}[bad z] := by
  refine (measureETVDist_bind_left_le_tsum mx f g).trans ?_
  rw [prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · exact mul_le_mul' le_rfl (h x hx)
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz (e : z = x) => hx (e ▸ hz),
      zero_mul, zero_mul]

/-- **Planting a sample (`prop:keybias`-style planting, at time 0).** Replacing the `j`-th of `n`
independent samples by a fresh sample leaves the vector's distribution unchanged.

Differences from the paper: none (this is the eager form of `plant_core`: the keys of the model
are drawn at time 0). -/
theorem sampleFun_plant (g : ProbComp α) :
    ∀ (n : ℕ) (j : Fin n),
      (do let x ← g; let f ← sampleFun g n; pure (Function.update f j x)) =ᵈ sampleFun g n
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · have : ∀ x y (f : Fin n → α), Function.update (Fin.cons y f : Fin (n + 1) → α) 0 x =
          Fin.cons x f := fun x y f => by
        ext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp
      simp only [sampleFun, bind_assoc, pure_bind, this]
      exact EvalDistEq.bind_right _ fun x => EvalDistEq.bind_const _ _
    · simp only [sampleFun, bind_assoc, pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.bind_right _ fun y => ?_
      have : ∀ x (f : Fin n → α), Function.update (Fin.cons y f : Fin (n + 1) → α) i.succ x =
          Fin.cons y (Function.update f i x) := fun x f => by
        ext k; refine Fin.cases ?_ (fun k => ?_) k
        · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, Function.update_of_ne (Fin.succ_injective _ |>.ne hk)]
      simp only [this]
      have h := sampleFun_plant g n i
      have h2 := EvalDistEq.bind_left h fun f => (pure (Fin.cons y f) : ProbComp (Fin (n + 1) → α))
      simpa only [bind_assoc, pure_bind] using h2

end LeanGames.Comp
