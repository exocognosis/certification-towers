import CertTowers.Tower
import CertTowers.Quorum

/-!
# Checkpoint certificates: agreement, finality, accountability, deaggregation

The committee MPC is not modelled. Its relevant guarantee enters as one explicit
hypothesis, `AgreementSound`: the MPC releases a signature on `μ` only if every
member entered `μ` (the in-MPC exact comparison of Sec. committee),
which holds modulo the security of the MPC. Everything else is proved.

* `certified_implies_checked`: one honest member suffices for the certified
  message to satisfy that member's check, whatever the other members do.
* `certificate_accountable_safety`: two certificates at one height for different
  block hashes identify more than a third of the voting power as equivocators.
* `certificate_deaggregation`: any opening of validator position `i` under the
  certified vote root equals the vote the honest member checked, or exhibits a
  hash collision.
-/

namespace CertTowers

open Finset

variable {Mem M : Type*}

/-- The ideal agreement check, modulo MPC security. -/
def AgreementSound (members : Finset Mem) (input : Mem → M) (released : M → Prop) : Prop :=
  ∀ μ, released μ → ∀ j ∈ members, input j = μ

theorem certified_implies_checked (members : Finset Mem) (honest : Mem → Prop)
    (input : Mem → M) (released checked : M → Prop)
    (hagree : AgreementSound members input released)
    (hcheck : ∀ j ∈ members, honest j → checked (input j))
    (hone : ∃ j ∈ members, honest j) {μ : M} (hμ : released μ) : checked μ := by
  obtain ⟨j, hj, hh⟩ := hone
  have := hcheck j hj hh
  rwa [hagree μ hμ j hj] at this

/-- A checkpoint message: height, block hash and vote root (other fields of the
certificate message are fixed per chain and epoch and omitted). -/
structure Checkpoint (H R : Type*) where
  height : ℕ
  block : H
  root : R

variable {V H R β : Type*} [DecidableEq V]

/-- What an honest member checks before entering a checkpoint: a vote set inside
the epoch's validator set `U`, holding more than two thirds of the power, all of
whose votes are valid for `(height, block)`; and the checkpoint's root is the
canonical Merkle root over *every* position of `U`, position `v` holding
`content cp v` (that validator's vote, or the absent marker), at the shape
`shapeN v`, `shapeP v` fixed by `v` and `|U|`. -/
def HonestCheck (w : V → ℕ) (U : Finset V) (valid : V → ℕ × H → Prop)
    (leaf : β → R) (content : Checkpoint H R → V → β)
    (shapeN : V → List (List R → R)) (shapeP : V → List ℕ)
    (cp : Checkpoint H R) : Prop :=
  (∃ A : Finset V, Certifies w U valid A (cp.height, cp.block)) ∧
    ∀ v ∈ U, ∃ ss : List (Step R), Opens leaf cp.root (content cp v) ss ∧
      shapeNodes ss = shapeN v ∧ shapePos ss = shapeP v

theorem certificate_accountable_safety (w : V → ℕ) (U C : Finset V)
    (valid signed : V → ℕ × H → Prop)
    (hunf : ∀ v, v ∉ C → ∀ m, valid v m → signed v m)
    (hhon : ∀ v, v ∉ C → ∀ m m', m.1 = m'.1 → signed v m → signed v m' → m = m')
    (leaf : β → R) (content : Checkpoint H R → V → β) (shapeN : V → List (List R → R)) (shapeP : V → List ℕ)
    {cp cp' : Checkpoint H R}
    (h : HonestCheck w U valid leaf content shapeN shapeP cp)
    (h' : HonestCheck w U valid leaf content shapeN shapeP cp')
    (hheight : cp.height = cp'.height) (hblock : cp.block ≠ cp'.block) :
    wt w U < 3 * wt w (C ∩ U) := by
  obtain ⟨⟨A, hA⟩, -⟩ := h
  obtain ⟨⟨B, hB⟩, -⟩ := h'
  have hne : (cp.height, cp.block) ≠ (cp'.height, cp'.block) := by
    intro he; exact hblock (Prod.mk.inj he).2
  exact (accountable_safety w U C valid signed hunf Prod.fst hhon hheight hne hA hB).2

/-- Two released checkpoints, each from a committee with an honest member, at the
same height and for different blocks, identify more than a third of the power. -/
theorem released_accountable_safety {Mem : Type*} (w : V → ℕ) (U C : Finset V)
    (valid signed : V → ℕ × H → Prop)
    (hunf : ∀ v, v ∉ C → ∀ m, valid v m → signed v m)
    (hhon : ∀ v, v ∉ C → ∀ m m', m.1 = m'.1 → signed v m → signed v m' → m = m')
    (leaf : β → R) (content : Checkpoint H R → V → β) (shapeN : V → List (List R → R)) (shapeP : V → List ℕ)
    (members members' : Finset Mem) (honest : Mem → Prop)
    (input input' : Mem → Checkpoint H R) (released released' : Checkpoint H R → Prop)
    (hag : AgreementSound members input released)
    (hag' : AgreementSound members' input' released')
    (hck : ∀ j ∈ members, honest j → HonestCheck w U valid leaf content shapeN shapeP (input j))
    (hck' : ∀ j ∈ members', honest j → HonestCheck w U valid leaf content shapeN shapeP (input' j))
    (hone : ∃ j ∈ members, honest j) (hone' : ∃ j ∈ members', honest j)
    {cp cp' : Checkpoint H R} (hr : released cp) (hr' : released' cp')
    (hheight : cp.height = cp'.height) (hblock : cp.block ≠ cp'.block) :
    wt w U < 3 * wt w (C ∩ U) :=
  certificate_accountable_safety w U C valid signed hunf hhon leaf content shapeN shapeP
    (certified_implies_checked members honest input released _ hag hck hone hr)
    (certified_implies_checked members' honest input' released' _ hag' hck' hone' hr')
    hheight hblock

omit [DecidableEq V] in
/-- **The certified quorum.** If a committee with an honest member releases a
checkpoint, there is a set of *distinct* validators inside `U`, holding more than two
thirds of its power and each with a valid vote on the checkpoint's height and block; with
weights at most `wmax` it has more than `2 wt(U) / (3 wmax)` members. The statement names
no member of the set: the verifier learns that it exists, not who is in it. -/
theorem released_quorum {Mem : Type*} (w : V → ℕ) (U : Finset V) (wmax : ℕ)
    (hw : ∀ v ∈ U, w v ≤ wmax) (valid : V → ℕ × H → Prop)
    (leaf : β → R) (content : Checkpoint H R → V → β) (shapeN : V → List (List R → R))
    (shapeP : V → List ℕ) (members : Finset Mem) (honest : Mem → Prop)
    (input : Mem → Checkpoint H R) (released : Checkpoint H R → Prop)
    (hag : AgreementSound members input released)
    (hck : ∀ j ∈ members, honest j → HonestCheck w U valid leaf content shapeN shapeP (input j))
    (hone : ∃ j ∈ members, honest j) {cp : Checkpoint H R} (hr : released cp) :
    ∃ A : Finset V, A ⊆ U ∧ 2 * wt w U < 3 * wt w A ∧
      (∀ v ∈ A, valid v (cp.height, cp.block)) ∧ 2 * wt w U < 3 * (A.card * wmax) := by
  obtain ⟨⟨A, hAU, hA3, hAv⟩, -⟩ :=
    certified_implies_checked members honest input released _ hag hck hone hr
  exact ⟨A, hAU, hA3, hAv, quorum_card w wmax hAU hw hA3⟩

omit [DecidableEq V] in
/-- **Deaggregation.** Under a checked checkpoint, any opening of any position `v`
of the validator set (same shape) to a value `x` either returns the content the
honest member committed for `v` (its vote, or the absent marker) or exhibits a
collision of the leaf hash or of a node function. -/
theorem certificate_deaggregation (w : V → ℕ) (U : Finset V) (valid : V → ℕ × H → Prop)
    (leaf : β → R) (content : Checkpoint H R → V → β)
    (shapeN : V → List (List R → R)) (shapeP : V → List ℕ)
    {cp : Checkpoint H R} (hck : HonestCheck w U valid leaf content shapeN shapeP cp)
    {v : V} (hv : v ∈ U) {x : β} {ss' : List (Step R)}
    (hopen : Opens leaf cp.root x ss') (hn : shapeNodes ss' = shapeN v)
    (hp : shapePos ss' = shapeP v) :
    x = content cp v ∨ (∃ u u' : β, u ≠ u' ∧ leaf u = leaf u') ∨ Collides (shapeN v) := by
  obtain ⟨ss, hss, hsn, hsp⟩ := hck.2 v hv
  by_cases hx : x = content cp v
  · exact Or.inl hx
  · right
    have := open_binding leaf (hn.trans hsn.symm) (hp.trans hsp.symm) hopen hss hx
    rwa [hn] at this

end CertTowers
