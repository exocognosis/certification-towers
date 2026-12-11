/-
Lemma `lem:injective` (transcript-encoding injectivity), LNCS preprint `paper.tex`, eq. `eq:transcript`.

The model follows the code, not the prose: `src/transcript.rs::derive_challenge` absorbs, in order,

  label ‖ be16(1) ‖ sid[32] ‖ be16(t) ‖ be16(|V|) ‖ be16(V₁) … be16(V_|V|) ‖ pk[1952]
        ‖ be64(|m|) ‖ m ‖ be16(|Com|) ‖ (be16(id) ‖ com[32]) for each (id, com) in canonical order.

Absorbing a sequence of `update` calls into SHAKE256 equals absorbing their concatenation, so the
octet string is `encode`. Rust's `(x as u16).to_be_bytes()` is `be 2 x`: `be w x` keeps only
`x mod 256^w`, so the model includes the truncating casts.

* `be_length`, `be_inj`: fixed-width big-endian encoding has length `w` and is injective below
  `256^w`.
* `encode_injective`: **Lemma `lem:injective`.** For any fixed label, two well-typed inputs with
  the same encoding are equal. "Well-typed" makes explicit what the paper leaves implicit:
  `t, |V|, |Com|` and every validator id `< 2^16`, `|m| < 2^64`, and the fixed widths.
* `be16_wrap`: the bound `|V| < 2^16` is needed by the proof: the encoder writes `|V| = 2^16`
  and `|V| = 0` identically.
-/
import Mathlib

namespace LatticeAggregator.Transcript

/-- An octet. -/
abbrev Byte := Fin 256

/-- Big-endian encoding of `x mod 256^w` in exactly `w` bytes (most significant byte first),
i.e. Rust's `(x as uN).to_be_bytes()` for `w = N/8`. -/
def be : ℕ → ℕ → List Byte
  | 0, _ => []
  | w + 1, x => be w (x / 256) ++ [⟨x % 256, Nat.mod_lt _ (by norm_num)⟩]

@[simp] theorem be_length (w x : ℕ) : (be w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [be, ih]

/-- Fixed-width big-endian encoding is injective below `256^w`. -/
theorem be_inj {w x y : ℕ} (hx : x < 256 ^ w) (hy : y < 256 ^ w) (h : be w x = be w y) :
    x = y := by
  induction w generalizing x y with
  | zero => simp at hx hy; omega
  | succ w ih =>
    simp only [be] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have hlo : x % 256 = y % 256 := by
      simp only [List.cons.injEq, Fin.mk.injEq, and_true] at h2; exact h2
    have hhi : x / 256 = y / 256 := by
      apply ih _ _ h1
      · rw [pow_succ] at hx; omega
      · rw [pow_succ] at hy; omega
    omega

/-- `as u16` wraps: a count of `2^16` encodes exactly like a count of `0`. -/
theorem be16_wrap : be 2 (2 ^ 16) = be 2 0 := by decide

/-! ### Concatenations of fixed-width chunks -/

/-- If every chunk has length `k`, the flattened list has length `k · |l|`. -/
theorem flatMap_length_const {α : Type*} (f : α → List Byte) (k : ℕ) (l : List α)
    (hk : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hk a (by simp), ih (fun b hb => hk b (by simp [hb]))]; ring

/-- Fixed-width chunks that are injective on a set `P` can be read back: equal-length lists in
`P` with equal flattenings are equal. -/
theorem flatMap_inj {α : Type*} (f : α → List Byte) (k : ℕ) (P : α → Prop)
    (hk : ∀ a, P a → (f a).length = k) (hf : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ (l₁ l₂ : List α), (∀ a ∈ l₁, P a) → (∀ a ∈ l₂, P a) → l₁.length = l₂.length →
      l₁.flatMap f = l₂.flatMap f → l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, hl, h => by
    simp only [List.flatMap_cons] at h
    have hab := List.append_inj h (by rw [hk a (h₁ a (by simp)), hk b (h₂ b (by simp))])
    rw [hf a b (h₁ a (by simp)) (h₂ b (by simp)) hab.1,
      flatMap_inj f k P hk hf l₁ l₂ (fun x hx => h₁ x (by simp [hx]))
        (fun x hx => h₂ x (by simp [hx])) (by simpa using hl) hab.2]

/-! ### The transcript -/

/-- The typed fields bound into the challenge (`sid, t, V, pk, m, Com`). `V` is the canonical
(sorted, duplicate-free) validator list and `com` the commitment map in canonical order. -/
structure Input where
  sid : List Byte
  t : ℕ
  V : List ℕ
  pk : List Byte
  m : List Byte
  com : List (ℕ × List Byte)

/-- One commitment-map entry: `be16(id) ‖ com`. -/
def comChunk (p : ℕ × List Byte) : List Byte := be 2 p.1 ++ p.2

/-- The absorbed octet string, field by field as in `derive_challenge` (version `1`). -/
def encode (label : List Byte) (a : Input) : List Byte :=
  label ++ (be 2 1 ++ (a.sid ++ (be 2 a.t ++ (be 2 a.V.length ++ (a.V.flatMap (be 2) ++
    (a.pk ++ (be 8 a.m.length ++ (a.m ++ (be 2 a.com.length ++ a.com.flatMap comChunk)))))))))

/-- Well-typed inputs: the field widths of `src/types.rs` (`SESSION_ID_BYTES = 32`,
`MLDSA65_PUBLICKEY_BYTES = 1952`, `COMMITMENT_BYTES = 32`, `ValidatorId(u16)`, `threshold: u16`)
and the ranges in which the length casts do not truncate. -/
structure WellTyped (a : Input) : Prop where
  sid_len : a.sid.length = 32
  t_lt : a.t < 2 ^ 16
  V_len : a.V.length < 2 ^ 16
  V_lt : ∀ i ∈ a.V, i < 2 ^ 16
  pk_len : a.pk.length = 1952
  m_len : a.m.length < 2 ^ 64
  com_len : a.com.length < 2 ^ 16
  com_wt : ∀ p ∈ a.com, p.1 < 2 ^ 16 ∧ p.2.length = 32

theorem comChunk_length {p : ℕ × List Byte} (hp : p.1 < 2 ^ 16 ∧ p.2.length = 32) :
    (comChunk p).length = 34 := by
  simp [comChunk, hp.2]

theorem comChunk_inj (p q : ℕ × List Byte) (hp : p.1 < 2 ^ 16 ∧ p.2.length = 32)
    (hq : q.1 < 2 ^ 16 ∧ q.2.length = 32) (h : comChunk p = comChunk q) : p = q := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  have : p.1 = q.1 := be_inj (by norm_num; exact hp.1) (by norm_num; exact hq.1) h1
  exact Prod.ext this h2

/-- **Lemma `lem:injective`.** For any fixed protocol label, the transcript encoding is injective
on well-typed inputs. -/
theorem encode_injective (label : List Byte) {a b : Input} (ha : WellTyped a) (hb : WellTyped b)
    (h : encode label a = encode label b) : a = b := by
  simp only [encode] at h
  have h := List.append_cancel_left h
  have h := List.append_cancel_left h
  obtain ⟨hsid, h⟩ := List.append_inj h (by rw [ha.sid_len, hb.sid_len])
  obtain ⟨ht, h⟩ := List.append_inj h (by simp)
  have ht := be_inj (by norm_num; exact ha.t_lt) (by norm_num; exact hb.t_lt) ht
  obtain ⟨hVl, h⟩ := List.append_inj h (by simp)
  have hVl := be_inj (by norm_num; exact ha.V_len) (by norm_num; exact hb.V_len) hVl
  have hk : ∀ i : ℕ, i < 2 ^ 16 → (be 2 i).length = 2 := fun i _ => be_length 2 i
  obtain ⟨hV, h⟩ := List.append_inj h (by
    rw [flatMap_length_const (be 2) 2 a.V (fun i _ => be_length 2 i),
      flatMap_length_const (be 2) 2 b.V (fun i _ => be_length 2 i), hVl])
  have hV := flatMap_inj (be 2) 2 (· < 2 ^ 16) hk
    (fun x y hx hy hxy => be_inj (by norm_num; exact hx) (by norm_num; exact hy) hxy)
    a.V b.V ha.V_lt hb.V_lt hVl hV
  obtain ⟨hpk, h⟩ := List.append_inj h (by rw [ha.pk_len, hb.pk_len])
  obtain ⟨hml, h⟩ := List.append_inj h (by simp)
  have hml := be_inj (by norm_num; exact ha.m_len) (by norm_num; exact hb.m_len) hml
  obtain ⟨hm, h⟩ := List.append_inj h hml
  obtain ⟨hcl, h⟩ := List.append_inj h (by simp)
  have hcl := be_inj (by norm_num; exact ha.com_len) (by norm_num; exact hb.com_len) hcl
  have hc := flatMap_inj comChunk 34 (fun p => p.1 < 2 ^ 16 ∧ p.2.length = 32)
    (fun p hp => comChunk_length hp) comChunk_inj a.com b.com ha.com_wt hb.com_wt hcl h
  cases a; cases b
  simp_all

end LatticeAggregator.Transcript
