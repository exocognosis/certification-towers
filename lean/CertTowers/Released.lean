import CertTowers.Certificate
import CertTowers.LightClient

/-!
# Released checkpoints: C4 with both conjuncts, C5 under release, `thm:hidden`(a) from verification

New compositions of existing results; no existing statement changes.

* `released_accountable_safety_full` (C4): two released conflicting checkpoints give quorums `A`, `B`
  such that every validator in `A ∩ B` is corrupt and has a valid vote on both, and the corrupt
  power exceeds a third (both conjuncts of `accountable_safety`).
* `released_deaggregation` (C5): `certificate_deaggregation` for a released checkpoint, through C3
  (`certified_implies_checked`).
* `verified_quorum` (`thm:hidden`(a)): a checkpoint that verifies under the key of a light client
  tracking the honest keys (H-epoch: every epoch's committee has an honest member that checks)
  carries a distinct quorum of more than `2W/3`; `verified_quorum_unit` for unit weights.
-/

namespace CertTowers

open Finset

variable {V H R β : Type*} [DecidableEq V]

/-- **C4, both conjuncts.** Two released checkpoints at the same height for different blocks,
each from a committee with an honest member, yield quorums `A` and `B` of the two checkpoints such
that every validator in `A ∩ B` is in `C` and has a valid vote on both, and
`wt U < 3 · wt (C ∩ U)`. -/
theorem released_accountable_safety_full {Mem : Type*} (w : V → ℕ) (U C : Finset V)
    (valid signed : V → ℕ × H → Prop)
    (hunf : ∀ v, v ∉ C → ∀ m, valid v m → signed v m)
    (hhon : ∀ v, v ∉ C → ∀ m m', m.1 = m'.1 → signed v m → signed v m' → m = m')
    (leaf : β → R) (content : Checkpoint H R → V → β) (shapeN : V → List (List R → R))
    (shapeP : V → List ℕ)
    (members members' : Finset Mem) (honest : Mem → Prop)
    (input input' : Mem → Checkpoint H R) (released released' : Checkpoint H R → Prop)
    (hag : AgreementSound members input released)
    (hag' : AgreementSound members' input' released')
    (hck : ∀ j ∈ members, honest j → HonestCheck w U valid leaf content shapeN shapeP (input j))
    (hck' : ∀ j ∈ members', honest j → HonestCheck w U valid leaf content shapeN shapeP (input' j))
    (hone : ∃ j ∈ members, honest j) (hone' : ∃ j ∈ members', honest j)
    {cp cp' : Checkpoint H R} (hr : released cp) (hr' : released' cp')
    (hheight : cp.height = cp'.height) (hblock : cp.block ≠ cp'.block) :
    ∃ A B : Finset V, Certifies w U valid A (cp.height, cp.block) ∧
      Certifies w U valid B (cp'.height, cp'.block) ∧
      (∀ v ∈ A ∩ B, v ∈ C ∧ valid v (cp.height, cp.block) ∧ valid v (cp'.height, cp'.block)) ∧
      wt w U < 3 * wt w (C ∩ U) := by
  obtain ⟨⟨A, hA⟩, -⟩ := certified_implies_checked members honest input released _ hag hck hone hr
  obtain ⟨⟨B, hB⟩, -⟩ :=
    certified_implies_checked members' honest input' released' _ hag' hck' hone' hr'
  have hne : (cp.height, cp.block) ≠ (cp'.height, cp'.block) := by
    intro he; exact hblock (Prod.mk.inj he).2
  obtain ⟨h1, h2⟩ := accountable_safety w U C valid signed hunf Prod.fst hhon hheight hne hA hB
  exact ⟨A, B, hA, hB, h1, h2⟩

omit [DecidableEq V] in
/-- **C5 under release.** If a committee with an honest member releases a checkpoint, any opening
of a position `v ∈ U` under its root (same shape) returns the content that member checked for `v`,
or exhibits a collision of the leaf hash or of a node function. -/
theorem released_deaggregation {Mem : Type*} (w : V → ℕ) (U : Finset V)
    (valid : V → ℕ × H → Prop) (leaf : β → R) (content : Checkpoint H R → V → β)
    (shapeN : V → List (List R → R)) (shapeP : V → List ℕ)
    (members : Finset Mem) (honest : Mem → Prop)
    (input : Mem → Checkpoint H R) (released : Checkpoint H R → Prop)
    (hag : AgreementSound members input released)
    (hck : ∀ j ∈ members, honest j → HonestCheck w U valid leaf content shapeN shapeP (input j))
    (hone : ∃ j ∈ members, honest j) {cp : Checkpoint H R} (hr : released cp)
    {v : V} (hv : v ∈ U) {x : β} {ss' : List (Step R)}
    (hopen : Opens leaf cp.root x ss') (hn : shapeNodes ss' = shapeN v)
    (hp : shapePos ss' = shapeP v) :
    x = content cp v ∨ (∃ u u' : β, u ≠ u' ∧ leaf u = leaf u') ∨ Collides (shapeN v) :=
  certificate_deaggregation w U valid leaf content shapeN shapeP
    (certified_implies_checked members honest input released _ hag hck hone hr) hv hopen hn hp

omit [DecidableEq V] in
/-- **`thm:hidden`(a) from verification.** Let a light client track the honest epoch keys
(`s.key = keys s.epoch`, e.g. by `genesis_tracks`), let a signature under an honest epoch key
verify only on messages released by that epoch's committee (`hunf`), and let every epoch `e`'s
committee have an honest member that checks what it enters against epoch `e`'s validator set
`U e`, weights `w e`, vote validity `valid e` and tree shape (H-epoch). If `(cp, σ)` verifies under
the client's key, there is a set `A ⊆ U e` (`e = s.epoch`) of distinct validators with
`wt A > 2 wt(U e)/3`, each with a valid vote on `(height, block)`, and `|A| · w_max > 2 wt(U e)/3`. -/
theorem verified_quorum {Mem K Sig : Type*} (w : ℕ → V → ℕ) (U : ℕ → Finset V) (wmax : ℕ → ℕ)
    (valid : ℕ → V → ℕ × H → Prop) (leaf : β → R) (content : ℕ → Checkpoint H R → V → β)
    (shapeN : ℕ → V → List (List R → R)) (shapeP : ℕ → V → List ℕ)
    (verify : K → Checkpoint H R → Sig → Bool) (keys : ℕ → K)
    (released : ℕ → Checkpoint H R → Prop)
    (hunf : ∀ e m σ, verify (keys e) m σ = true → released e m)
    (members : ℕ → Finset Mem) (honest : Mem → Prop) (input : ℕ → Mem → Checkpoint H R)
    (hag : ∀ e, AgreementSound (members e) (input e) (released e))
    (hck : ∀ e, ∀ j ∈ members e, honest j →
      HonestCheck (w e) (U e) (valid e) leaf (content e) (shapeN e) (shapeP e) (input e j))
    (hone : ∀ e, ∃ j ∈ members e, honest j)
    (s : LC K) (hs : s.key = keys s.epoch) (hw : ∀ v ∈ U s.epoch, w s.epoch v ≤ wmax s.epoch)
    {cp : Checkpoint H R} {σ : Sig} (hacc : verify s.key cp σ = true) :
    ∃ A : Finset V, A ⊆ U s.epoch ∧ 2 * wt (w s.epoch) (U s.epoch) < 3 * wt (w s.epoch) A ∧
      (∀ v ∈ A, valid s.epoch v (cp.height, cp.block)) ∧
      2 * wt (w s.epoch) (U s.epoch) < 3 * (A.card * wmax s.epoch) :=
  released_quorum (w s.epoch) (U s.epoch) (wmax s.epoch) hw (valid s.epoch) leaf
    (content s.epoch) (shapeN s.epoch) (shapeP s.epoch) (members s.epoch) honest
    (input s.epoch) (released s.epoch) (hag s.epoch) (hck s.epoch) (hone s.epoch)
    (accepted_checkpoint_released verify keys released hunf s hs hacc)

omit [DecidableEq V] in
/-- **`thm:hidden`(a), unit weights: `|A| > 2N/3`** with `N = |U e|`, `e` the client's epoch. -/
theorem verified_quorum_unit {Mem K Sig : Type*} (U : ℕ → Finset V)
    (valid : ℕ → V → ℕ × H → Prop) (leaf : β → R) (content : ℕ → Checkpoint H R → V → β)
    (shapeN : ℕ → V → List (List R → R)) (shapeP : ℕ → V → List ℕ)
    (verify : K → Checkpoint H R → Sig → Bool) (keys : ℕ → K)
    (released : ℕ → Checkpoint H R → Prop)
    (hunf : ∀ e m σ, verify (keys e) m σ = true → released e m)
    (members : ℕ → Finset Mem) (honest : Mem → Prop) (input : ℕ → Mem → Checkpoint H R)
    (hag : ∀ e, AgreementSound (members e) (input e) (released e))
    (hck : ∀ e, ∀ j ∈ members e, honest j →
      HonestCheck (fun _ => 1) (U e) (valid e) leaf (content e) (shapeN e) (shapeP e) (input e j))
    (hone : ∀ e, ∃ j ∈ members e, honest j)
    (s : LC K) (hs : s.key = keys s.epoch) {cp : Checkpoint H R} {σ : Sig}
    (hacc : verify s.key cp σ = true) :
    ∃ A : Finset V, A ⊆ U s.epoch ∧ 2 * (U s.epoch).card < 3 * A.card ∧
      ∀ v ∈ A, valid s.epoch v (cp.height, cp.block) := by
  obtain ⟨A, hAU, hA3, hAv, -⟩ := verified_quorum (fun _ _ => 1) U (fun _ => 1) valid leaf
    content shapeN shapeP verify keys released hunf members honest input hag hck hone s hs
    (fun _ _ => le_rfl) hacc
  refine ⟨A, hAU, ?_, hAv⟩
  simpa [wt] using hA3

end CertTowers
