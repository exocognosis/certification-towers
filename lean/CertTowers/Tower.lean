import Mathlib

/-!
# Certification towers: position binding with collision extraction

A *tower* is any structure in which a digest is lifted, level by level, by a
node function applied to the digest together with its siblings. Merkle trees of
any (mixed) arity, hash chains of block headers, and the level structure
block → checkpoint → epoch are all towers; only the node functions and the
sibling counts differ from level to level. This is the "self-similar" interface
of the paper: one lemma covers every level and every instance.

`climb_binding` is the deaggregation guarantee. Two openings that follow the same
shape (same node function and same number of left siblings at every level) and
reach the same top digest from different bottom digests yield, constructively, a
collision of one of the node functions. `open_binding` adds the leaf hash.

Everything here is deterministic: no probability, no hash model. A collision is
an explicit pair `u ≠ v` with `f u = f v`.
-/

namespace CertTowers

variable {α β : Type*}

/-- One level of an opening: the node function of that level and the siblings to
the left and to the right of the running digest. -/
structure Step (α : Type*) where
  node : List α → α
  left : List α
  right : List α

/-- The children list at this level, with the running digest in its slot. -/
def Step.children (s : Step α) (x : α) : List α := s.left ++ x :: s.right

/-- Lift a digest through one level. -/
def Step.apply (s : Step α) (x : α) : α := s.node (s.children x)

/-- Lift a digest through all levels, bottom first. -/
def climb : α → List (Step α) → α
  | x, [] => x
  | x, s :: ss => climb (s.apply x) ss

/-- The verifier-fixed shape of an opening: node functions and positions. -/
def shapeNodes (ss : List (Step α)) : List (List α → α) := ss.map Step.node

def shapePos (ss : List (Step α)) : List ℕ := ss.map (fun s => s.left.length)

/-- A collision of one of the given node functions. -/
def Collides (fs : List (List α → α)) : Prop :=
  ∃ f ∈ fs, ∃ u v : List α, u ≠ v ∧ f u = f v

lemma children_ne {s s' : Step α} {x x' : α}
    (hlen : s.left.length = s'.left.length) (hx : x ≠ x') :
    s.children x ≠ s'.children x' := by
  intro h
  unfold Step.children at h
  have := List.append_inj h hlen
  exact hx (List.cons.inj this.2).1

/-- **Position binding.** Two openings with the same shape that climb different
bottom digests to the same top digest exhibit a collision of a node function
used by the shape. -/
theorem climb_binding :
    ∀ (ss ss' : List (Step α)) (x x' : α),
      shapeNodes ss = shapeNodes ss' → shapePos ss = shapePos ss' →
      x ≠ x' → climb x ss = climb x' ss' → Collides (shapeNodes ss)
  | [], [], x, x', _, _, hx, h => absurd h hx
  | [], _ :: _, _, _, hn, _, _, _ => by simp [shapeNodes] at hn
  | _ :: _, [], _, _, hn, _, _, _ => by simp [shapeNodes] at hn
  | s :: ss, s' :: ss', x, x', hn, hp, hx, h => by
    simp only [shapeNodes, shapePos, List.map_cons, List.cons.injEq] at hn hp
    obtain ⟨hnode, hn⟩ := hn
    obtain ⟨hpos, hp⟩ := hp
    by_cases hy : s.apply x = s'.apply x'
    · -- the collision happens at this level
      refine ⟨s.node, by simp [shapeNodes], s.children x, s'.children x',
        children_ne hpos hx, ?_⟩
      simpa [Step.apply, hnode] using hy
    · -- the digests still differ one level up: recurse
      have := climb_binding ss ss' (s.apply x) (s'.apply x') hn hp hy h
      obtain ⟨f, hf, u, v, huv, hfuv⟩ := this
      exact ⟨f, by simp [shapeNodes] at hf ⊢; exact Or.inr hf, u, v, huv, hfuv⟩

/-- An opening of a value `b` under top digest `r`: the leaf hash of `b`, lifted. -/
def Opens (leaf : β → α) (r : α) (b : β) (ss : List (Step α)) : Prop :=
  climb (leaf b) ss = r

/-- **Deaggregation soundness.** Two openings of different values at the same
position of the same shape under the same top digest give a collision of the leaf
hash or of a node function. -/
theorem open_binding (leaf : β → α) {r : α} {b b' : β} {ss ss' : List (Step α)}
    (hn : shapeNodes ss = shapeNodes ss') (hp : shapePos ss = shapePos ss')
    (h : Opens leaf r b ss) (h' : Opens leaf r b' ss') (hb : b ≠ b') :
    (∃ u v : β, u ≠ v ∧ leaf u = leaf v) ∨ Collides (shapeNodes ss) := by
  by_cases hl : leaf b = leaf b'
  · exact Or.inl ⟨b, b', hb, hl⟩
  · exact Or.inr (climb_binding ss ss' _ _ hn hp hl (h.trans h'.symm))

/-- Contrapositive form used by the main theorem: if the leaf hash and every node
function of the shape are injective (no collision is known), an opening at a
fixed position determines the value. -/
theorem open_unique (leaf : β → α) {r : α} {b b' : β} {ss ss' : List (Step α)}
    (hleaf : Function.Injective leaf)
    (hnodes : ∀ f ∈ shapeNodes ss, Function.Injective f)
    (hn : shapeNodes ss = shapeNodes ss') (hp : shapePos ss = shapePos ss')
    (h : Opens leaf r b ss) (h' : Opens leaf r b' ss') : b = b' := by
  by_contra hb
  rcases open_binding leaf hn hp h h' hb with ⟨u, v, huv, he⟩ | ⟨f, hf, u, v, huv, he⟩
  · exact huv (hleaf he)
  · exact huv (hnodes f hf he)

/-! ## Why the shape must be fixed

Without a fixed shape, an internal node can be presented as a leaf. Here the leaf
hash equals the node function (no domain separation) and the two openings have
different depths: they reach the same top digest from different "values"
although no function involved has a collision of the kind `climb_binding`
extracts. Fixing the shape (depth and positions from the index and from a
committed `N`) and separating the leaf domain removes this. -/

example : ∃ (ss ss' : List (Step ℕ)) (x x' : ℕ),
    x ≠ x' ∧ climb x ss = climb x' ss' ∧ shapeNodes ss ≠ shapeNodes ss' := by
  refine ⟨[⟨List.sum, [], [1]⟩], [], 2, 3, by decide, ?_, ?_⟩
  · simp [climb, Step.apply, Step.children]
  · simp [shapeNodes]

end CertTowers
