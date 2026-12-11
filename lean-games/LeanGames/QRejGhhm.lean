import LeanGames.QRejLay

/-!
# `G₀ → G₁` of `thm:qrej` / `cor:qbatch` from GHHM21 Theorem 1

# `G₀ → G₁` of `thm:qrej` / `cor:qbatch` from GHHM21 Theorem 1

This file discharges the hypothesis `hrepro` of `QROM.qrej_bound` / `QROM.qbatch_bound`
(`LeanGames.QRejGame`) with `ReproAlg.ghhm_uniform_dist` (`LeanGames.QPurify`), giving
`QROM.qrej_G01`, `QROM.qbatch_G01`, `QROM.qrej_bound_full`, `QROM.qbatch_bound_full`.

## The correspondence

**The reprogramming distinguisher** `QRejG.Dg` (a `ReproAlg`) encodes both games:

* **Registers.** GHHM's `X × Y × Z` is `(Mu × W) × C × (G × Gb)`: the hash query input/output
  `(x, y)` and the rest `G` of `QRejGame`'s register `Lbl = (Mu × W) × C × G`, plus extra
  registers `Gb = ((Mu × W) × C) × (I → C)`: a save slot for the adversary's query registers and
  one register `cᵢ` per attempt for the hash value of its point. GHHM's sample register type is
  `S = Mk × Mu` (mask `y`, message `μ`), the oracle `O : Mu × W → C`, the fresh values `Y = C`.
* **Schedule** (`QRejLay`, `Sched.lay`): for each hash query index `n = 0 … q_H`, for each unit
  `u` (in `uord` order) with `slot u = n`: `V u` (adversary unitary, lifted, `liftL`); for each
  attempt `i` of `u`, four steps: **sample** (`repro`, sampler `pS`: `y ~ dy` and `μ` copied from
  the game register by `μIn u`; the point is `ptG (y, μ) = (μ, wOf y)`), **prepare** (swap the
  adversary's query registers into the save slot, put the point in the input register),
  **query** (one oracle query), **finish** (add the answer into `cᵢ`, restore); then the
  functionality's step `sgn u` with its output computed from `(yᵢ, cᵢ)` (`sgnE`); then `U n`
  (lifted); then hash query `n` (if `n < q_H`). Finally a unitary `Rr` rotating the
  measurement `K` to a basis measurement (`exists_rot`), and `acc` = "game register in `Bs`".
  So there are `|I|` reprogramming instructions, each preceded by at most `q_H + |I|` queries.
* **`G₀ = acc₀`** (no reprogramming): the queries see `O`, the attempt queries return
  `O(μ, wOf yᵢ)`, so the unit outputs are `fo0`; nothing is programmed.
  **`G₁ = acc₁`** (reprogramming): instruction `i` sets `O(μ, wOf yᵢ) := fᵢ` (fresh value of its
  step) before the attempt's own query, so the unit output uses `c̃ᵢ = fᵢ` (`fo1`) and later
  queries see the most recently programmed entry: `ent1` with `prio` most recent first.
* **Why the acceptance probabilities agree** (`QRejG.hop_G01`): `accProb_purify` writes
  `accᵦ` as the average over full tables `G = (O, f)`; on each table the run is a sum over the
  sample registers of classical branches (`QBranch.brv`). The invariant `QRejG.Φ` / `inv_main`
  says that the branch amplitude at every schedule step is `∏ √dy(yᵢ)` times the game's own
  state (`qv`, the flat form of `dAlg.state`, `qv_Tl`) with randomness `xᵢ = (yᵢ, fᵢ)`,
  restricted to the sector where the recorded messages equal the sampled `μᵢ` and the extra
  registers hold their canonical values. Summing the squared amplitudes over the sectors gives
  back the game's acceptance (`mask_part`, using that `K` commutes with the records), and the
  average over `(O, f, y)` is `wR` (`acc_avg`, `accG_eq`).

## Structural hypotheses (beyond `QRejGame`'s)

`hslot` (every unit runs during the game, `slot ≤ q_H`), `hmono` (units in index order, so
`prio` is most-recent-first in time), `hread` (the functionality's step depends on its output
function only through `μIn u` of the game register), `hrec` (it records that `μ` for its
attempts, read by `muOf`), `hkeep` (it does not change other units' records), `hU`, `hV`, `hK`
(the adversary's unitaries and final measurement commute with measuring the records).
`hrec` and `hkeep` hold on every basis label, so `sgn` must *move* (swap) `μ` into the record
register; an XOR copy into a record satisfies `hrec` only from a zero record. The move model is
without loss of generality: `V u` can copy `μ` first, so handing the register to the oracle loses
nothing. The types
are in `Type` (the GHHM development is stated in `Type`). The `QRejGame` theorems are unchanged.
-/

set_option linter.unusedSectionVars false

namespace QROM

namespace QRejG

open QRej
open scoped InnerProductSpace

section Model

variable {Mu W C G Zs Mk Out Un I : Type}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Zs] [DecidableEq Zs] [Fintype Mk] [DecidableEq Mk] [Fintype Un] [DecidableEq Un]
  [Fintype I] [DecidableEq I] [Inhabited Mu] [Inhabited W] [Inhabited Mk]

/-- The distinguisher's extra registers: a save slot for the adversary's query registers and one
register per attempt for the hash value of the attempt's point. -/
abbrev Gb (Mu W C I : Type) := ((Mu × W) × C) × (I → C)
/-- The distinguisher's work register `Z` of the GHHM model: the game's `G` and `Gb`. -/
abbrev ZG (Mu W C G I : Type) := G × Gb Mu W C I
/-- The distinguisher's register `X × Y × Z`. -/
abbrev WG (Mu W C G I : Type) := (Mu × W) × C × ZG Mu W C G I

/-- Splitting off the extra registers. -/
def eL : WG Mu W C G I ≃ Lbl Mu W C G × Gb Mu W C I where
  toFun w := ((w.1, w.2.1, w.2.2.1), w.2.2.2)
  invFun p := (p.1.1, p.1.2.1, (p.1.2.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A unitary of the game's register, acting trivially on the extra registers. -/
noncomputable def liftL (U : Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G) :
    EuclideanSpace ℂ (WG Mu W C G I) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WG Mu W C G I) :=
  (relabel eL).trans ((ctrlU (fun _ : Gb Mu W C I => U)).trans (relabel eL).symm)

theorem liftL_apply (U : Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G)
    (v : EuclideanSpace ℂ (WG Mu W C G I)) (w : WG Mu W C G I) :
    liftL U v w = U (WithLp.toLp 2 (fun ℓ : Lbl Mu W C G => v (ℓ.1, ℓ.2.1, (ℓ.2.2, w.2.2.2))))
      (w.1, w.2.1, w.2.2.1) := by
  simp only [liftL, LinearIsometryEquiv.trans_apply]
  rw [relabel_symm_apply, ctrlU_apply]
  rfl

/-- Prepare the query of attempt point `p`: save the adversary's query registers and put `p`
in the input register. -/
def prpE (p : Mu × W) : WG Mu W C G I ≃ WG Mu W C G I where
  toFun w := (Equiv.swap default p w.2.2.2.1.1, w.2.2.2.1.2, (w.2.2.1, ((w.1, w.2.1), w.2.2.2.2)))
  invFun w := (w.2.2.2.1.1, w.2.2.2.1.2, (w.2.2.1, ((Equiv.swap default p w.1, w.2.1), w.2.2.2.2)))
  left_inv w := by simp
  right_inv w := by simp

/-- Finish the query of attempt `i` at point `p`: add the answer into register `i`, clear the
output register, restore the adversary's query registers. -/
def finE (p : Mu × W) (i : I) : WG Mu W C G I ≃ WG Mu W C G I where
  toFun w := (w.2.2.2.1.1, w.2.2.2.1.2, (w.2.2.1, ((Equiv.swap default p w.1, -(w.2.2.2.2 i)),
    Function.update w.2.2.2.2 i (w.2.2.2.2 i + w.2.1))))
  invFun w := (Equiv.swap default p w.2.2.2.1.1, w.2.2.2.2 i + w.2.2.2.1.2,
    (w.2.2.1, ((w.1, w.2.1), Function.update w.2.2.2.2 i (-(w.2.2.2.1.2)))))
  left_inv w := by
    obtain ⟨x, c, g, ⟨a, d⟩, cv⟩ := w
    simp only [Equiv.swap_apply_self, Function.update_self, Function.update_idem, neg_neg,
      Function.update_eq_self, Prod.mk.injEq, true_and, and_true]
    abel
  right_inv w := by
    obtain ⟨x, c, g, ⟨a, d⟩, cv⟩ := w
    dsimp only
    rw [Equiv.swap_apply_self, Function.update_self, Function.update_idem, neg_neg,
      show -d + (cv i + d) = cv i by abel, Function.update_eq_self]

variable (F : Iface Mu W C G Out Un I) (A : Adv Mu W C G Un) (L : Logic W C Zs Out Un I)
  (P : Att Mk W C Zs) (σ : Sched Un I) (μIn : Un → G → Mu)

/-- The unit's output computed from the sampled masks `ys` and the hash registers. -/
def sgnPhi (u : Un) (ys : I → Mk) (gb : Gb Mu W C I) : Mu → Out :=
  fun _ => L.outD u (fun j => P.dat (ys j, gb.2 j))

/-- The functionality's step of unit `u`, with its output read from the extra registers. -/
def sgnE (u : Un) (ys : I → Mk) : WG Mu W C G I ≃ WG Mu W C G I where
  toFun w := ((F.sgn u (sgnPhi L P u ys w.2.2.2) (w.1, w.2.1, w.2.2.1)).1,
    (F.sgn u (sgnPhi L P u ys w.2.2.2) (w.1, w.2.1, w.2.2.1)).2.1,
    ((F.sgn u (sgnPhi L P u ys w.2.2.2) (w.1, w.2.1, w.2.2.1)).2.2, w.2.2.2))
  invFun w := (((F.sgn u (sgnPhi L P u ys w.2.2.2)).symm (w.1, w.2.1, w.2.2.1)).1,
    ((F.sgn u (sgnPhi L P u ys w.2.2.2)).symm (w.1, w.2.1, w.2.2.1)).2.1,
    (((F.sgn u (sgnPhi L P u ys w.2.2.2)).symm (w.1, w.2.1, w.2.2.1)).2.2, w.2.2.2))
  left_inv w := by simp
  right_inv w := by simp

/-- The sampling distribution of an attempt of unit `u`: a fresh mask `y ~ dy` and the
message `μ` read from the game register (copied in the computational basis). -/
noncomputable def pS (u : Un) (w : WG Mu W C G I) (t : Mk × Mu) : ℝ :=
  P.dy t.1 * if t.2 = μIn u w.2.2.1 then 1 else 0

/-- Sample register `k` (default beyond the schedule). -/
def sIdx (s : Fin (σ.Tl + 1) → Mk × Mu) (k : ℕ) : Mk × Mu :=
  if h : k < σ.Tl + 1 then s ⟨k, h⟩ else default

/-- The reprogrammed point of a sample `(y, μ)`: `(μ, wOf y)`. -/
def ptG (t : Mk × Mu) : Mu × W := (t.2, P.wOf t.1)

variable (Rr : Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G)

/-- The GHHM step of each event. -/
noncomputable def stepOf : Ev Un I → Step (Mu × W) C (ZG Mu W C G I) (Mk × Mu) (σ.Tl + 1)
  | .idle => .unitary fun _ => LinearIsometryEquiv.refl ℂ _
  | .vU u => .unitary fun _ => liftL (A.V u)
  | .rep i => .repro (sampler (pS P μIn (σ.uOf i)))
  | .prp i => .unitary fun s => permU (prpE (ptG P (sIdx σ s (σ.kI i))))
  | .sq _ => .query
  | .fin i => .unitary fun s => permU (finE (ptG P (sIdx σ s (σ.kI i))) i)
  | .sgn u => .unitary fun s => permU (sgnE F L P u (fun j => (sIdx σ s (σ.kI j)).1))
  | .uA n => .unitary fun _ => liftL (A.U n)
  | .aq _ => .query
  | .rot => .unitary fun _ => liftL Rr

/-- The adversary's initial state with the extra registers cleared. -/
noncomputable def ψ0 : EuclideanSpace ℂ (WG Mu W C G I) :=
  WithLp.toLp 2 (fun w => if w.2.2.2 = ((default, 0), 0) then A.init (w.1, w.2.1, w.2.2.1) else 0)

/-- **The reprogramming distinguisher** encoding `G₀` (no reprogramming) and `G₁`
(reprogramming). -/
noncomputable def Dg : ReproAlg (Mu × W) C (ZG Mu W C G I) (Mk × Mu) (σ.Tl + 1) :=
  ⟨initState _ _ _ _ _ (ψ0 A), fun k => stepOf F A L P σ μIn Rr (σ.lay k)⟩

/-! ### The game run as a flat sequence of events -/

/-- Unit outputs of `G₀` (`b = false`) and `G₁` (`b = true`). -/
def foB (b : Bool) (H : Mu × W → C) (x : I → Mk × C) : Un → Mu → Out :=
  if b then fo1 L P x else fo0 L P H x

/-- Entries of `G₀` (none) and `G₁` (every attempt). -/
def entB (b : Bool) (x : I → Mk × C) : I → Option (W × C) :=
  if b then ent1 P x else fun _ => none

/-- The game's unitary for each event. -/
noncomputable def qopE (b : Bool) (H : Mu × W → C) (x : I → Mk × C) :
    Ev Un I → (Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G)
  | .vU u => A.V u
  | .sgn u => permU (F.sgn u (foB L P b H x u))
  | .uA n => A.U n
  | .aq n => orc F H (entB P b x) n
  | _ => LinearIsometryEquiv.refl ℂ _

/-- The game's state after the first `k` events. -/
noncomputable def qv (b : Bool) (H : Mu × W → C) (x : I → Mk × C) : ℕ → Sp Mu W C G
  | 0 => A.init
  | k + 1 => qopE F A L P b H x (σ.lay k) (qv b H x k)

theorem qv_succ (b : Bool) (H : Mu × W → C) (x : I → Mk × C) (k : ℕ) :
    qv F A L P σ b H x (k + 1) = qopE F A L P b H x (σ.lay k) (qv F A L P σ b H x k) := rfl

theorem qopE_att (b : Bool) (H : Mu × W → C) (x : I → Mk × C) (i : I) (d : ℕ) :
    qopE F A L P b H x (Sched.attEv i d) = LinearIsometryEquiv.refl ℂ _ := by
  unfold Sched.attEv; split_ifs <;> rfl

variable (hu : σ.uord = F.uord) (hsl : σ.slot = F.slot)
include hu hsl

theorem qv_inner (b : Bool) (H : Mu × W → C) (x : I → Mk × C) {n j : ℕ} (hn : n ≤ σ.qH)
    (hj : j < σ.nU) : ∀ m, m ≤ 4 * σ.nI →
      qv F A L P σ b H x (σ.pos n j 1 + m) = qv F A L P σ b H x (σ.pos n j 1) := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, qv_succ, ih (by omega)]
    have hr : 1 + m < σ.B1 := by rw [σ.hB1]; omega
    have e1 : σ.pos n j 1 + m = σ.pos n j (1 + m) := by unfold Sched.pos; omega
    rw [e1, σ.lay_pos hn hj hr]
    split_ifs
    · rcases σ.unitEv_cases (σ.uord[j]'hj) (1 + m) with ⟨h0, _⟩ | ⟨h4, _⟩ | h2 | ⟨i, d, _, _, _, h2⟩
      · omega
      · omega
      · rw [h2]; rfl
      · rw [h2, qopE_att]; rfl
    · rfl

theorem qv_unit (b : Bool) (H : Mu × W → C) (x : I → Mk × C) {n j : ℕ} (hn : n ≤ σ.qH)
    (hj : j < σ.nU) :
    qv F A L P σ b H x (σ.pos n (j + 1) 0) =
      if F.slot (σ.uord[j]'hj) = n then
        permU (F.sgn (σ.uord[j]'hj) (foB L P b H x (σ.uord[j]'hj)))
          (A.V (σ.uord[j]'hj) (qv F A L P σ b H x (σ.pos n j 0)))
      else qv F A L P σ b H x (σ.pos n j 0) := by
  have e1 : σ.pos n (j + 1) 0 = σ.pos n j 1 + 4 * σ.nI + 1 := by
    unfold Sched.pos; rw [σ.hB1]; ring
  have e2 : σ.pos n j 1 = σ.pos n j 0 + 1 := rfl
  have e3 : σ.pos n j 1 + 4 * σ.nI = σ.pos n j (4 * σ.nI + 1) := by unfold Sched.pos; omega
  rw [e1, qv_succ, qv_inner F A L P σ hu hsl b H x hn hj _ le_rfl, e3,
    σ.lay_pos hn hj σ.r_sI, e2, qv_succ, σ.lay_pos hn hj σ.r_uS, ← hsl]
  by_cases hs : σ.slot (σ.uord[j]'hj) = n
  · simp only [if_pos hs]
    unfold Sched.unitEv
    simp
    rfl
  · simp only [if_neg hs]; rfl

/-- The prefix of `blk` over the first `j` units. -/
noncomputable def blkL (fo : Un → Mu → Out) (n : ℕ) (l : List Un) :
    Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G :=
  l.foldl (fun acc u => if F.slot u = n then acc.trans ((A.V u).trans (permU (F.sgn u (fo u))))
    else acc) (LinearIsometryEquiv.refl ℂ _)

theorem qv_blk (b : Bool) (H : Mu × W → C) (x : I → Mk × C) {n : ℕ} (hn : n ≤ σ.qH) :
    ∀ j, j ≤ σ.nU → qv F A L P σ b H x (σ.pos n j 0) =
      blkL F A (foB L P b H x) n (σ.uord.take j) (qv F A L P σ b H x (σ.pos n 0 0)) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < σ.nU := by omega
    rw [qv_unit F A L P σ hu hsl b H x hn hj', ih (by omega),
      List.take_succ_eq_append_getElem hj']
    simp only [blkL, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs <;> rfl

theorem qv_state (b : Bool) (H : Mu × W → C) (x : I → Mk × C) :
    ∀ n, n ≤ σ.qH → qv F A L P σ b H x (σ.aI n + 1) =
      (dAlg F A (foB L P b H x)).state (orc F H (entB P b x)) n := by
  have hblk : ∀ n, n ≤ σ.qH → qv F A L P σ b H x (σ.aI n + 1) =
      (dAlg F A (foB L P b H x)).U n (qv F A L P σ b H x (n * σ.Bk)) := by
    intro n hn
    have h1 := qv_blk F A L P σ hu hsl b H x hn σ.nU le_rfl
    rw [show σ.uord.take σ.nU = F.uord by
      rw [show σ.nU = σ.uord.length from rfl, List.take_length, hu]] at h1
    rw [qv_succ, σ.lay_aI hn]
    show A.U n (qv F A L P σ b H x (σ.pos n σ.nU 0)) = _
    rw [h1, show σ.pos n 0 0 = n * σ.Bk by unfold Sched.pos; simp]
    rfl
  intro n hn
  induction n with
  | zero => rw [hblk 0 hn, Nat.zero_mul]; rfl
  | succ n ih =>
    rw [hblk (n + 1) hn, QAlg.state_succ, ← ih (by omega)]
    congr 1
    have e1 : (n + 1) * σ.Bk = σ.aI n + 1 + 1 := by
      unfold Sched.aI Sched.pos Sched.Bk; ring
    rw [e1, qv_succ, σ.lay_aI1 (by omega), if_pos (by omega)]
    rfl

/-- **The flat run is the game's run.** -/
theorem qv_Tl (b : Bool) (H : Mu × W → C) (x : I → Mk × C) :
    qv F A L P σ b H x σ.Tl =
      (dAlg F A (foB L P b H x)).state (orc F H (entB P b x)) σ.qH := by
  have e1 : σ.Tl = σ.aI σ.qH + 1 + 1 := by unfold Sched.Tl Sched.aI Sched.pos Sched.Bk; ring
  rw [e1, qv_succ, σ.lay_aI1 le_rfl, if_neg (lt_irrefl _)]
  exact qv_state F A L P σ hu hsl b H x σ.qH le_rfl

end Model


section Inv

variable {Mu W C G Zs Mk Out Un I : Type}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Zs] [DecidableEq Zs] [Fintype Mk] [DecidableEq Mk] [Fintype Un] [DecidableEq Un]
  [Fintype I] [DecidableEq I] [Inhabited Mu] [Inhabited W] [Inhabited Mk]

variable (F : Iface Mu W C G Out Un I) (A : Adv Mu W C G Un) (L : Logic W C Zs Out Un I)
  (P : Att Mk W C Zs) (σ : Sched Un I) (μIn : Un → G → Mu)
  (Rr : Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G)

/-- The oracle part `O = G ∘ inl` of a table. -/
def Hof (Gt : Orc (Mu × W) C (σ.Tl + 1)) : Mu × W → C := fun x => Gt (Sum.inl x)

/-- The fresh value of step `k`. -/
def fIdx (Gt : Orc (Mu × W) C (σ.Tl + 1)) (k : ℕ) : C :=
  if h : k < σ.Tl + 1 then Gt (Sum.inr ⟨k, h⟩) else 0

/-- Attempt `i`'s sampled mask and message. -/
def yS (s : Fin (σ.Tl + 1) → Mk × Mu) (i : I) : Mk := (sIdx σ s (σ.kI i)).1
def mS (s : Fin (σ.Tl + 1) → Mk × Mu) (i : I) : Mu := (sIdx σ s (σ.kI i)).2

/-- The game's per-attempt randomness on the branch `(Gt, s)`: the sampled mask and the fresh
value of the attempt's sampling step. -/
def xS (Gt : Orc (Mu × W) C (σ.Tl + 1)) (s : Fin (σ.Tl + 1) → Mk × Mu) : I → Mk × C :=
  fun i => (yS σ s i, fIdx σ Gt (σ.kI i))

/-- The hash value of attempt `i`'s point: `O(μ, w)` in `G₀`, the fresh value in `G₁`. -/
def cval (b : Bool) (Gt : Orc (Mu × W) C (σ.Tl + 1)) (s : Fin (σ.Tl + 1) → Mk × Mu) (i : I) : C :=
  if b then fIdx σ Gt (σ.kI i) else Gt (Sum.inl (mS σ s i, P.wOf (yS σ s i)))

/-- The point of attempt `i`. -/
def pntS (s : Fin (σ.Tl + 1) → Mk × Mu) (i : I) : Mu × W := ptG P (sIdx σ s (σ.kI i))

def CndS (k : ℕ) (s : Fin (σ.Tl + 1) → Mk × Mu) : Prop :=
  ∀ k' : Fin (σ.Tl + 1), (∀ i, σ.kI i < k → k'.val ≠ σ.kI i) → s k' = default

def CndB (b : Bool) (Gt : Orc (Mu × W) C (σ.Tl + 1)) (k : ℕ) (gb : Gb Mu W C I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) : Prop :=
  gb.1 = (default, 0) ∧ ∀ i, gb.2 i = if σ.kI i < k then cval P σ b Gt s i else 0

def CndR (k : ℕ) (g : G) (s : Fin (σ.Tl + 1) → Mk × Mu) : Prop :=
  (∀ i, σ.sI (σ.uOf i) < k → F.muOf i g = mS σ s i) ∧
  (∀ i, σ.kI i < k → k ≤ σ.sI (σ.uOf i) → μIn (σ.uOf i) g = mS σ s i)

/-- The support condition of the invariant at step `k`. -/
def Cnd (b : Bool) (Gt : Orc (Mu × W) C (σ.Tl + 1)) (k : ℕ) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) : Prop :=
  CndS σ k s ∧ CndB P σ b Gt k w.2.2.2 s ∧ CndR F σ μIn k w.2.2.1 s

/-- The sampling amplitude `∏ √(dy yᵢ)` over the attempts sampled before step `k`. -/
noncomputable def amp (k : ℕ) (s : Fin (σ.Tl + 1) → Mk × Mu) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i => σ.kI i < k), (((Real.sqrt (P.dy (yS σ s i))) : ℝ) : ℂ)

open Classical in
/-- **The invariant**: the branch amplitude of the GHHM run at step `k`, in terms of the game's
flat run with randomness `(O, xS)`. -/
noncomputable def Φ (b : Bool) (Gt : Orc (Mu × W) C (σ.Tl + 1)) (k : ℕ) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) : ℂ :=
  if Cnd F P σ μIn b Gt k w s then
    amp P σ k s * qv F A L P σ b (Hof σ Gt) (xS σ Gt s) k (w.1, w.2.1, w.2.2.1) else 0

/-- The branch amplitude of `Dg`. -/
noncomputable def bv (bb : Bool) (Gt : Orc (Mu × W) C (σ.Tl + 1)) (k : ℕ) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) : ℂ :=
  (Dg F A L P σ μIn Rr).brv (ptG P) (fun _ => bb) (ψ0 A) Gt k (w, s)

theorem step_eq (k : ℕ) : (Dg F A L P σ μIn Rr).step k = stepOf F A L P σ μIn Rr (σ.lay k) := rfl

theorem sIdx_kI (s : Fin (σ.Tl + 1) → Mk × Mu) (i : I) :
    sIdx σ s (σ.kI i) = s ⟨σ.kI i, by have := σ.kI_lt_Tl i; omega⟩ := by
  unfold sIdx; rw [dif_pos]

theorem lay_rep (i : I) : σ.lay (σ.kI i) = .rep i := by
  have := σ.lay_kI i 0 (by omega); simpa [Sched.attEv] using this

/-! ### One step of `Dg` on the branch amplitude -/

section Steps

variable (bb : Bool) (Gt : Orc (Mu × W) C (σ.Tl + 1))

theorem bv_unit {k : ℕ} (hk : k < σ.Tl + 1)
    (U : (Fin (σ.Tl + 1) → Mk × Mu) → EuclideanSpace ℂ (WG Mu W C G I) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (WG Mu W C G I))
    (h : (Dg F A L P σ μIn Rr).step k = .unitary U) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s =
      U s (WithLp.toLp 2 (fun w' => bv F A L P σ μIn Rr bb Gt k w' s)) w :=
  ReproAlg.brv_unitary _ _ _ _ _ _ hk U h w s

theorem bv_lift {k : ℕ} (hk : k < σ.Tl + 1) (U : Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G)
    (h : (Dg F A L P σ μIn Rr).step k = .unitary (fun _ => liftL U)) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s =
      U (WithLp.toLp 2 (fun ℓ : Lbl Mu W C G =>
        bv F A L P σ μIn Rr bb Gt k (ℓ.1, ℓ.2.1, (ℓ.2.2, w.2.2.2)) s)) (w.1, w.2.1, w.2.2.1) := by
  rw [bv_unit F A L P σ μIn Rr bb Gt hk _ h, liftL_apply]

theorem bv_perm {k : ℕ} (hk : k < σ.Tl + 1)
    (τ : (Fin (σ.Tl + 1) → Mk × Mu) → (WG Mu W C G I ≃ WG Mu W C G I))
    (h : (Dg F A L P σ μIn Rr).step k = .unitary (fun s => permU (τ s))) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s = bv F A L P σ μIn Rr bb Gt k ((τ s).symm w) s := by
  rw [bv_unit F A L P σ μIn Rr bb Gt hk _ h]
  rfl

theorem bv_query {k : ℕ} (hk : k < σ.Tl + 1) (h : (Dg F A L P σ μIn Rr).step k = .query)
    (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s =
      bv F A L P σ μIn Rr bb Gt k
        (w.1, w.2.1 - (Dg F A L P σ μIn Rr).tau (ptG P) (fun _ => bb) k s Gt (Sum.inl w.1),
          w.2.2) s :=
  ReproAlg.brv_query _ _ _ _ _ _ hk h w s

variable (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
include hdy hdy1

theorem pS_nonneg (u : Un) (w : WG Mu W C G I) (t : Mk × Mu) : 0 ≤ pS P μIn u w t :=
  mul_nonneg (hdy _) (by split_ifs <;> norm_num)

theorem pS_sum (u : Un) (w : WG Mu W C G I) : ∑ t, pS P μIn u w t = 1 := by
  unfold pS
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
  exact hdy1

theorem bv_rep {k : ℕ} {i : I} (hk : k < σ.Tl + 1) (h : σ.lay k = .rep i) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s =
      (((Real.sqrt (pS P μIn (σ.uOf i) w (s ⟨k, hk⟩))) : ℝ) : ℂ) *
        bv F A L P σ μIn Rr bb Gt k w (Function.update s ⟨k, hk⟩ default) := by
  unfold bv
  rw [ReproAlg.brv_repro _ _ _ _ _ _ hk (sampler (pS P μIn (σ.uOf i)))
    (by rw [step_eq, h]; rfl) w s,
    sampler_single _ _ (pS_nonneg P μIn hdy hdy1 _ w) (pS_sum P μIn hdy hdy1 _ w)]
  rfl

end Steps

/-! ### The table on a branch -/

section Tau

theorem isRepro_iff (k : ℕ) :
    ((Dg F A L P σ μIn Rr).step k).isRepro = true ↔ ∃ i, σ.lay k = .rep i := by
  rw [step_eq]
  cases h : σ.lay k <;> simp [stepOf, Step.isRepro]

theorem tau_false (k : ℕ) (s : Fin (σ.Tl + 1) → Mk × Mu) (Gt : Orc (Mu × W) C (σ.Tl + 1)) :
    (Dg F A L P σ μIn Rr).tau (ptG P) (fun _ => false) k s Gt = Gt := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ReproAlg.tau_succ, ih]; unfold ReproAlg.tstep; simp

theorem tau_inr (bb : Bool) (k : ℕ) (s : Fin (σ.Tl + 1) → Mk × Mu)
    (Gt : Orc (Mu × W) C (σ.Tl + 1)) (m : Fin (σ.Tl + 1)) (hm : k ≤ m.val) :
    (Dg F A L P σ μIn Rr).tau (ptG P) (fun _ => bb) k s Gt (Sum.inr m) = Gt (Sum.inr m) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [ReproAlg.tau_succ]
    unfold ReproAlg.tstep
    split_ifs with h1 h2
    · simp only [Function.comp]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by
        intro he; simp only [Sum.inr.injEq] at he; rw [he] at hm; simp at hm), ih (by omega)]
    · exact ih (by omega)
    · exact ih (by omega)

theorem pntS_eq (s : Fin (σ.Tl + 1) → Mk × Mu) (i : I) {n : ℕ} (hn : n < σ.Tl + 1)
    (he : n = σ.kI i) : ptG P (s ⟨n, hn⟩) = pntS P σ s i := by
  subst he; unfold pntS; rw [sIdx_kI]

theorem tau_inl_none (k : ℕ) (s : Fin (σ.Tl + 1) → Mk × Mu) (Gt : Orc (Mu × W) C (σ.Tl + 1))
    (p : Mu × W) (h : ∀ i, σ.kI i < k → pntS P σ s i ≠ p) :
    (Dg F A L P σ μIn Rr).tau (ptG P) (fun _ => true) k s Gt (Sum.inl p) = Gt (Sum.inl p) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have ih' := ih fun i hi => h i (by omega)
    rw [ReproAlg.tau_succ]
    unfold ReproAlg.tstep
    split_ifs with h1 h2
    · obtain ⟨i0, hi0⟩ := (isRepro_iff F A L P σ μIn Rr n).1 (by simpa using h2)
      have hn := σ.lay_eq_rep hi0
      simp only [Function.comp]
      rw [pntS_eq P σ s i0 h1 hn, Equiv.swap_apply_of_ne_of_ne (by
        intro he; simp only [Sum.inl.injEq] at he; exact h i0 (by omega) he.symm) (by simp), ih']
    · exact ih'
    · exact ih'

theorem tau_inl_some (k : ℕ) (s : Fin (σ.Tl + 1) → Mk × Mu) (Gt : Orc (Mu × W) C (σ.Tl + 1))
    (i : I) (hi : σ.kI i < k)
    (hmax : ∀ j, σ.kI j < k → pntS P σ s j = pntS P σ s i → σ.kI j ≤ σ.kI i) :
    (Dg F A L P σ μIn Rr).tau (ptG P) (fun _ => true) k s Gt (Sum.inl (pntS P σ s i)) =
      fIdx σ Gt (σ.kI i) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [ReproAlg.tau_succ]
    unfold ReproAlg.tstep
    split_ifs with h1 h2
    · obtain ⟨i0, hi0⟩ := (isRepro_iff F A L P σ μIn Rr n).1 (by simpa using h2)
      have hn := σ.lay_eq_rep hi0
      simp only [Function.comp]
      rw [pntS_eq P σ s i0 h1 hn]
      by_cases hii : i0 = i
      · subst hii
        rw [Equiv.swap_apply_left, tau_inr F A L P σ μIn Rr true n s Gt ⟨n, h1⟩ le_rfl, fIdx,
          dif_pos (by rw [← hn]; exact h1)]
        congr 2
        exact Fin.ext hn
      · have hlt : σ.kI i < n := by
          have : σ.kI i ≠ n := fun he => hii (σ.kI_injective (hn.symm.trans he.symm))
          omega
        have hne : pntS P σ s i0 ≠ pntS P σ s i := by
          intro he; have := hmax i0 (by omega) he; omega
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hne.symm) (by simp)]
        exact ih hlt fun j hj hp => hmax j (by omega) hp
    · have hne : σ.kI i ≠ n := by
        intro he
        apply h2
        simp only [Bool.and_true]
        exact (isRepro_iff F A L P σ μIn Rr n).2 ⟨i, by rw [← he, lay_rep]⟩
      exact ih (by omega) fun j hj hp => hmax j (by omega) hp
    · exact ih (by have := σ.kI_lt_Tl i; omega) fun j hj hp => hmax j (by omega) hp

theorem tau_quad (bb : Bool) (s : Fin (σ.Tl + 1) → Mk × Mu) (Gt : Orc (Mu × W) C (σ.Tl + 1))
    (i : I) :
    (Dg F A L P σ μIn Rr).tau (ptG P) (fun _ => bb) (σ.kI i + 2) s Gt
      (Sum.inl (pntS P σ s i)) = cval P σ bb Gt s i := by
  cases bb
  · rw [tau_false]; rfl
  · have h1 : σ.kI i + 1 < σ.Tl + 1 := by have := σ.kI_lt_Tl i; omega
    rw [ReproAlg.tau_unchanged _ _ _ _ h1 (by
      rw [step_eq, show σ.kI i + 1 = σ.kI i + 1 from rfl, σ.lay_kI i 1 (by omega)]; rfl)]
    rw [tau_inl_some F A L P σ μIn Rr _ s Gt i (by omega) fun j hj _ => by omega]
    rfl

variable (hact : ∀ i, F.act i = F.slot (σ.uOf i))
  (hprio : F.prio.Pairwise (fun i j => σ.kI j < σ.kI i)) (hprio_mem : ∀ i, i ∈ F.prio)
  (hsl : σ.slot = F.slot)

include hact hsl in
theorem act_iff (i : I) (n : ℕ) : F.act i ≤ n ↔ σ.kI i < σ.aI n + 1 := by
  have hne : σ.kI i ≠ σ.aI n := by
    intro he
    have h1 := lay_rep σ i
    by_cases hn : n ≤ σ.qH
    · rw [he, σ.lay_aI hn] at h1; simp at h1
    · have := σ.kI_lt_Tl i
      have : σ.Tl ≤ σ.aI n := by
        unfold Sched.aI Sched.pos Sched.Tl
        have : (σ.qH + 1) * σ.Bk ≤ n * σ.Bk := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
  rw [hact, ← hsl, ← σ.kI_lt_aI_iff]
  omega

include hact hprio hprio_mem hsl in
theorem progO_eq {n : ℕ} (s : Fin (σ.Tl + 1) → Mk × Mu) (Gt : Orc (Mu × W) C (σ.Tl + 1))
    (g : G) (hrec : ∀ i, σ.sI (σ.uOf i) < σ.aI n + 1 → F.muOf i g = mS σ s i) (x : Mu × W) :
    progO F (Hof σ Gt) (ent1 P (xS σ Gt s)) n x g =
      (Dg F A L P σ μIn Rr).tau (ptG P) (fun _ => true) (σ.aI n + 1) s Gt (Sum.inl x) := by
  have hent : entries F (ent1 P (xS σ Gt s)) n g = F.prio.filterMap (fun i =>
      if σ.kI i < σ.aI n + 1 then some (pntS P σ s i, fIdx σ Gt (σ.kI i)) else none) := by
    unfold entries
    refine List.filterMap_congr fun i _ => ?_
    by_cases h : σ.kI i < σ.aI n + 1
    · have h' := (act_iff F σ hact hsl i n).2 h
      have hr : F.muOf i g = mS σ s i := by
        refine hrec i ?_
        have : σ.kI i < σ.aI n := by
          have hne : σ.kI i ≠ σ.aI n := by
            intro he; have h1 := lay_rep σ i
            have hn : n ≤ σ.qH := by
              by_contra hn
              have := σ.kI_lt_Tl i
              have : σ.Tl ≤ σ.aI n := by
                unfold Sched.aI Sched.pos Sched.Tl
                have : (σ.qH + 1) * σ.Bk ≤ n * σ.Bk := Nat.mul_le_mul_right _ (by omega)
                omega
              omega
            rw [he, σ.lay_aI hn] at h1; simp at h1
          omega
        have := σ.sI_lt_of_kI_lt_aI this
        omega
      simp only [if_pos h', if_pos h, ent1, Option.map_some, xS, pntS, ptG, hr, mS, yS]
    · have h' : ¬ F.act i ≤ n := fun h2 => h ((act_iff F σ hact hsl i n).1 h2)
      simp only [if_neg h', if_neg h]
  unfold progO
  rw [hent]
  by_cases hex : ∃ i, σ.kI i < σ.aI n + 1 ∧ pntS P σ s i = x
  · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun i => σ.kI i < σ.aI n + 1 ∧ pntS P σ s i = x) σ.kI
      (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simpa using hi⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hmax
    rw [look_sorted F.prio σ.kI hprio _ _ _ x i0 (hprio_mem i0) hi0.1 hi0.2
      fun j _ hj hp => hmax j ⟨hj, hp⟩, Option.getD_some, ← hi0.2,
      tau_inl_some F A L P σ μIn Rr _ s Gt i0 hi0.1 fun j hj hp => hmax j ⟨hj, hp.trans hi0.2⟩]
  · push_neg at hex
    rw [look_none _ _ _ _ x fun j _ hj => hex j hj, Option.getD_none,
      tau_inl_none F A L P σ μIn Rr _ s Gt x fun i hi => hex i hi]
    rfl

end Tau


/-! ### The invariant, step by step -/

section Main

open Classical

variable (bb : Bool) (Gt : Orc (Mu × W) C (σ.Tl + 1))

theorem kI_ne {k : ℕ} (h : ∀ i, σ.lay k ≠ .rep i) (i : I) : σ.kI i ≠ k :=
  fun he => h i (by rw [← he, lay_rep])

theorem sI_ne {k : ℕ} (h : ∀ u, σ.lay k ≠ .sgn u) (u : Un) : σ.sI u ≠ k :=
  fun he => h u (by rw [← he, σ.lay_sI])

theorem cnd_congr {k : ℕ} (hk : ∀ i, σ.kI i ≠ k) (hs : ∀ u, σ.sI u ≠ k) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) :
    Cnd F P σ μIn bb Gt (k + 1) w s ↔ Cnd F P σ μIn bb Gt k w s := by
  have h1 : ∀ i, (σ.kI i < k + 1) = (σ.kI i < k) := fun i => propext (by have := hk i; omega)
  have h2 : ∀ i, (σ.sI (σ.uOf i) < k + 1) = (σ.sI (σ.uOf i) < k) :=
    fun i => propext (by have := hs (σ.uOf i); omega)
  have h3 : ∀ i, (k + 1 ≤ σ.sI (σ.uOf i)) = (k ≤ σ.sI (σ.uOf i)) :=
    fun i => propext (by have := hs (σ.uOf i); omega)
  unfold Cnd CndS CndB CndR
  simp only [h1, h2, h3]

theorem amp_congr {k : ℕ} (hk : ∀ i, σ.kI i ≠ k) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    amp P σ (k + 1) s = amp P σ k s := by
  unfold amp
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := hk i; omega

theorem Φ_succ {k : ℕ} (hk : ∀ i, σ.kI i ≠ k) (hs : ∀ u, σ.sI u ≠ k) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) :
    Φ F A L P σ μIn bb Gt (k + 1) w s =
      if Cnd F P σ μIn bb Gt k w s then amp P σ k s *
        qopE F A L P bb (Hof σ Gt) (xS σ Gt s) (σ.lay k)
          (qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) k) (w.1, w.2.1, w.2.2.1) else 0 := by
  unfold Φ
  by_cases hC : Cnd F P σ μIn bb Gt k w s
  · rw [if_pos ((cnd_congr F P σ μIn bb Gt hk hs w s).2 hC), if_pos hC, amp_congr P σ hk, qv_succ]
  · rw [if_neg (fun h => hC ((cnd_congr F P σ μIn bb Gt hk hs w s).1 h)), if_neg hC]

/-- The record predicate of the invariant. -/
def Rk (k : ℕ) (s : Fin (σ.Tl + 1) → Mk × Mu) (r : I → Mu) : Bool :=
  decide (∀ i, σ.sI (σ.uOf i) < k → r i = mS σ s i)

theorem cndR_iff {k : ℕ} (hnp : ∀ i, σ.kI i < k → σ.sI (σ.uOf i) < k) (g : G)
    (s : Fin (σ.Tl + 1) → Mk × Mu) :
    CndR F σ μIn k g s ↔ Rk σ k s (fun j => F.muOf j g) = true := by
  unfold CndR Rk
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i hi hk => absurd (hnp i hi) (by omega)⟩⟩

theorem slice_eq {k : ℕ} (hnp : ∀ i, σ.kI i < k → σ.sI (σ.uOf i) < k) (gb : Gb Mu W C I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) :
    (WithLp.toLp 2 (fun ℓ : Lbl Mu W C G =>
      Φ F A L P σ μIn bb Gt k (ℓ.1, ℓ.2.1, (ℓ.2.2, gb)) s) : Sp Mu W C G) =
    (if CndS σ k s ∧ CndB P σ bb Gt k gb s then amp P σ k s else 0) •
      mask (fun ℓ : Lbl Mu W C G => Rk σ k s (fun j => F.muOf j ℓ.2.2) = true)
        (qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) k) := by
  refine PiLp.ext fun ℓ => ?_
  rw [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, mask_apply]
  unfold Φ
  have hR := cndR_iff F σ μIn hnp ℓ.2.2 s
  by_cases hA : CndS σ k s ∧ CndB P σ bb Gt k gb s
  · by_cases hB : Rk σ k s (fun j => F.muOf j ℓ.2.2) = true
    · have hC : Cnd F P σ μIn bb Gt k (ℓ.1, ℓ.2.1, (ℓ.2.2, gb)) s := ⟨hA.1, hA.2, hR.2 hB⟩
      rw [if_pos hC, if_pos hA, if_pos hB]
    · have hC : ¬ Cnd F P σ μIn bb Gt k (ℓ.1, ℓ.2.1, (ℓ.2.2, gb)) s := fun h => hB (hR.1 h.2.2)
      rw [if_neg hC, if_pos hA, if_neg hB, mul_zero]
  · have hC : ¬ Cnd F P σ μIn bb Gt k (ℓ.1, ℓ.2.1, (ℓ.2.2, gb)) s := fun h => hA ⟨h.1, h.2.1⟩
    rw [if_neg hC, if_neg hA, zero_mul]

theorem lift_step (Vm : Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G)
    (hVm : ∀ (R : (I → Mu) → Bool) (v : Sp Mu W C G),
      Vm (mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) (Vm v))
    {k : ℕ} (hnp : ∀ i, σ.kI i < k → σ.sI (σ.uOf i) < k) (w : WG Mu W C G I)
    (s : Fin (σ.Tl + 1) → Mk × Mu) :
    Vm (WithLp.toLp 2 (fun ℓ : Lbl Mu W C G =>
      Φ F A L P σ μIn bb Gt k (ℓ.1, ℓ.2.1, (ℓ.2.2, w.2.2.2)) s)) (w.1, w.2.1, w.2.2.1) =
    if Cnd F P σ μIn bb Gt k w s then
      amp P σ k s * Vm (qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) k) (w.1, w.2.1, w.2.2.1)
    else 0 := by
  rw [slice_eq F A L P σ μIn bb Gt hnp, LinearIsometryEquiv.map_smul, hVm, PiLp.smul_apply,
    mask_apply, smul_eq_mul]
  have hR := cndR_iff F σ μIn hnp w.2.2.1 s
  by_cases hA : CndS σ k s ∧ CndB P σ bb Gt k w.2.2.2 s
  · by_cases hB : Rk σ k s (fun j => F.muOf j w.2.2.1) = true
    · have hC : Cnd F P σ μIn bb Gt k w s := ⟨hA.1, hA.2, hR.2 hB⟩
      rw [if_pos hC, if_pos hA, if_pos hB]
    · have hC : ¬ Cnd F P σ μIn bb Gt k w s := fun h => hB (hR.1 h.2.2)
      rw [if_neg hC, if_pos hA, if_neg hB, mul_zero]
  · have hC : ¬ Cnd F P σ μIn bb Gt k w s := fun h => hA ⟨h.1, h.2.1⟩
    rw [if_neg hC, if_neg hA, zero_mul]

variable (hu : σ.uord = F.uord) (hsl : σ.slot = F.slot)
  (hact : ∀ i, F.act i = F.slot (σ.uOf i))
  (hprio : F.prio.Pairwise (fun i j => σ.kI j < σ.kI i)) (hprio_mem : ∀ i, i ∈ F.prio)
  (hloc : ∀ u (d d' : I → Dat W C Zs), (∀ j, σ.uOf j = u → d j = d' j) →
    L.outD u d = L.outD u d')
  (hread : ∀ u (φ : Mu → Out) (m : Lbl Mu W C G),
    F.sgn u φ m = F.sgn u (fun _ => φ (μIn u m.2.2)) m)
  (hrec : ∀ u (φ : Mu → Out) (m : Lbl Mu W C G) j, σ.uOf j = u →
    F.muOf j (F.sgn u φ m).2.2 = μIn u m.2.2)
  (hkeep : ∀ u (φ : Mu → Out) (m : Lbl Mu W C G) j, σ.uOf j ≠ u →
    F.muOf j (F.sgn u φ m).2.2 = F.muOf j m.2.2)
  (hU : ∀ n (R : (I → Mu) → Bool) (v : Sp Mu W C G),
    A.U n (mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) v) =
      mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) (A.U n v))
  (hV : ∀ u (R : (I → Mu) → Bool) (v : Sp Mu W C G),
    A.V u (mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) v) =
      mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) (A.V u v))
  (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)

include hact hsl hloc in
theorem qv_indep (b : Bool) (H : Mu × W → C) :
    ∀ k (x x' : I → Mk × C), (∀ j, σ.kI j < k → x j = x' j) →
      qv F A L P σ b H x k = qv F A L P σ b H x' k := by
  intro k
  induction k with
  | zero => intro x x' _; rfl
  | succ k ih =>
    intro x x' hx
    rw [qv_succ, qv_succ, ih x x' fun j hj => hx j (by omega)]
    congr 1
    rcases σ.lay_inv k with ⟨h1, _⟩ | h1 | ⟨u, h1, _⟩ | ⟨u, h1, hk⟩ | ⟨i, d, hd, h1, _⟩ |
        ⟨n, _, h1, _⟩ | ⟨n, hn, h1, hk⟩ <;> rw [h1]
    · rfl
    · rfl
    · rfl
    · show permU _ = permU _
      congr 2
      unfold foB
      have hj : ∀ j, σ.uOf j = u → x j = x' j := fun j hj =>
        hx j (by have := σ.kI_add_le_sI j; rw [hj] at this; omega)
      split_ifs
      · funext μ; exact hloc u _ _ fun j h => by rw [hj j h]
      · funext μ; exact hloc u _ _ fun j h => by rw [hj j h]
    · rw [qopE_att, qopE_att]
    · rfl
    · show orc _ _ _ _ = orc _ _ _ _
      unfold orc entB
      congr 2
      funext y g
      unfold progO entries
      split_ifs
      · congr 2
        refine List.filterMap_congr fun i _ => ?_
        by_cases ha : F.act i ≤ n
        · rw [if_pos ha, if_pos ha, ent1, ent1,
            hx i (by have := (act_iff F σ hact hsl i n).1 ha; omega)]
        · rw [if_neg ha, if_neg ha]
      · rfl

theorem sIdx_upd (s : Fin (σ.Tl + 1) → Mk × Mu) {k : ℕ} (hk : k < σ.Tl + 1) (t : Mk × Mu)
    (m : ℕ) : sIdx σ (Function.update s ⟨k, hk⟩ t) m = if m = k then t else sIdx σ s m := by
  unfold sIdx
  by_cases hm : m = k
  · subst hm; simp [hk]
  · rw [if_neg hm]
    split_ifs with h
    · rw [Function.update_of_ne]; intro he; exact hm (congrArg Fin.val he)
    · rfl

theorem Φ_c (k : ℕ) (w : WG Mu W C G I) (c' : C) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    Φ F A L P σ μIn bb Gt k (w.1, c', w.2.2) s =
      if Cnd F P σ μIn bb Gt k w s then
        amp P σ k s * qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) k (w.1, c', w.2.2.1) else 0 := rfl

theorem step_base (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt 0 w s = Φ F A L P σ μIn bb Gt 0 w s := by
  unfold bv
  rw [ReproAlg.brv_zero]
  unfold Φ
  have hamp : amp P σ 0 s = 1 := by unfold amp; simp
  have hC : Cnd F P σ μIn bb Gt 0 w s ↔
      (s = fun _ => default) ∧ w.2.2.2 = ((default, 0), 0) := by
    unfold Cnd CndS CndB CndR
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, -⟩
      refine ⟨funext fun k' => h1 k' (fun i hi => absurd hi (Nat.not_lt_zero _)),
        Prod.ext h2 (funext fun i => by rw [h3 i, if_neg (Nat.not_lt_zero _)]; rfl)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun k' _ => by rw [h1], ⟨by rw [h2], fun i => by
        rw [h2, if_neg (Nat.not_lt_zero _)]; rfl⟩,
        fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  by_cases h1 : s = fun _ => default
  · by_cases h2 : w.2.2.2 = ((default, 0), 0)
    · rw [if_pos h1, if_pos (hC.2 ⟨h1, h2⟩), hamp, one_mul]
      unfold ψ0; rw [PiLp.toLp_apply, if_pos h2]; rfl
    · rw [if_pos h1, if_neg (fun h => h2 (hC.1 h).2)]
      unfold ψ0; rw [PiLp.toLp_apply, if_neg h2]
  · rw [if_neg h1, if_neg (fun h => h1 (hC.1 h).1)]


theorem sI_inj {u u' : Un} (h : σ.sI u' = σ.sI u) : u' = u := by
  have := σ.lay_sI u'
  rw [h, σ.lay_sI u] at this
  cases this; rfl

theorem step_idle {k : ℕ} (hk : k < σ.Tl) (h : σ.lay k = .idle)
    (IH : ∀ w s, bv F A L P σ μIn Rr bb Gt k w s = Φ F A L P σ μIn bb Gt k w s)
    (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s = Φ F A L P σ μIn bb Gt (k + 1) w s := by
  have hnr : ∀ i, σ.lay k ≠ .rep i := fun i h' => by rw [h] at h'; cases h'
  have hns : ∀ u, σ.lay k ≠ .sgn u := fun u h' => by rw [h] at h'; cases h'
  rw [bv_unit F A L P σ μIn Rr bb Gt (by omega) _ (by rw [step_eq, h]; rfl),
    Φ_succ F A L P σ μIn bb Gt (kI_ne σ hnr) (sI_ne σ hns), h]
  change bv F A L P σ μIn Rr bb Gt k w s = _
  rw [IH]
  rfl

include hV in
theorem step_vU {k : ℕ} {u : Un} (hk : k < σ.Tl) (h : σ.lay k = .vU u)
    (IH : ∀ w s, bv F A L P σ μIn Rr bb Gt k w s = Φ F A L P σ μIn bb Gt k w s)
    (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s = Φ F A L P σ μIn bb Gt (k + 1) w s := by
  have hk' := σ.lay_eq_vU h
  have hnr : ∀ i, σ.lay k ≠ .rep i := fun i h' => by rw [h] at h'; cases h'
  have hns : ∀ u', σ.lay k ≠ .sgn u' := fun u' h' => by rw [h] at h'; cases h'
  have hnp : ∀ i, σ.kI i < k → σ.sI (σ.uOf i) < k := fun i hi => by
    rw [hk'] at hi ⊢; exact σ.sI_lt_of_kI_lt_uS hi
  rw [bv_lift F A L P σ μIn Rr bb Gt (by omega) (A.V u) (by rw [step_eq, h]; rfl)]
  simp_rw [IH]
  rw [lift_step F A L P σ μIn bb Gt (A.V u) (hV u) hnp w s,
    Φ_succ F A L P σ μIn bb Gt (kI_ne σ hnr) (sI_ne σ hns), h]
  rfl

include hU in
theorem step_uA {k n : ℕ} (hk : k < σ.Tl) (h : σ.lay k = .uA n)
    (IH : ∀ w s, bv F A L P σ μIn Rr bb Gt k w s = Φ F A L P σ μIn bb Gt k w s)
    (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s = Φ F A L P σ μIn bb Gt (k + 1) w s := by
  have hk' := (σ.lay_eq_uA h).1
  have hnr : ∀ i, σ.lay k ≠ .rep i := fun i h' => by rw [h] at h'; cases h'
  have hns : ∀ u', σ.lay k ≠ .sgn u' := fun u' h' => by rw [h] at h'; cases h'
  have hnp : ∀ i, σ.kI i < k → σ.sI (σ.uOf i) < k := fun i hi => by
    rw [hk'] at hi ⊢; exact σ.sI_lt_of_kI_lt_aI hi
  rw [bv_lift F A L P σ μIn Rr bb Gt (by omega) (A.U n) (by rw [step_eq, h]; rfl)]
  simp_rw [IH]
  rw [lift_step F A L P σ μIn bb Gt (A.U n) (hU n) hnp w s,
    Φ_succ F A L P σ μIn bb Gt (kI_ne σ hnr) (sI_ne σ hns), h]
  rfl

include hact hprio hprio_mem hsl in
theorem step_aq {k n : ℕ} (hk : k < σ.Tl) (h : σ.lay k = .aq n)
    (IH : ∀ w s, bv F A L P σ μIn Rr bb Gt k w s = Φ F A L P σ μIn bb Gt k w s)
    (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s = Φ F A L P σ μIn bb Gt (k + 1) w s := by
  obtain ⟨hk', hn⟩ := σ.lay_eq_aq h
  have hnr : ∀ i, σ.lay k ≠ .rep i := fun i h' => by rw [h] at h'; cases h'
  have hns : ∀ u', σ.lay k ≠ .sgn u' := fun u' h' => by rw [h] at h'; cases h'
  rw [bv_query F A L P σ μIn Rr bb Gt (by omega) (by rw [step_eq, h]; rfl), IH, Φ_c,
    Φ_succ F A L P σ μIn bb Gt (kI_ne σ hnr) (sI_ne σ hns), h]
  by_cases hC : Cnd F P σ μIn bb Gt k w s
  · rw [if_pos hC, if_pos hC]
    congr 1
    have hO : progO F (Hof σ Gt) (entB P bb (xS σ Gt s)) n w.1 w.2.2.1 =
        (Dg F A L P σ μIn Rr).tau (ptG P) (fun _ => bb) k s Gt (Sum.inl w.1) := by
      cases bb
      · rw [tau_false]
        unfold progO entries entB
        simp [QRej.look, Hof]
      · rw [hk']
        exact progO_eq F A L P σ μIn Rr hact hprio hprio_mem hsl s Gt w.2.2.1
          (fun i hi => hC.2.2.1 i (hk' ▸ hi)) w.1
    show _ = qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) k
      ((hashEquiv (progO F (Hof σ Gt) (entB P bb (xS σ Gt s)) n)).symm (w.1, w.2.1, w.2.2.1))
    rw [show (hashEquiv (progO F (Hof σ Gt) (entB P bb (xS σ Gt s)) n)).symm
        (w.1, w.2.1, w.2.2.1) =
      (w.1, w.2.1 - progO F (Hof σ Gt) (entB P bb (xS σ Gt s)) n w.1 w.2.2.1, w.2.2.1) from rfl,
      hO]
  · rw [if_neg hC, if_neg hC]

include hloc hread hrec hkeep in
theorem step_sgn {k : ℕ} {u : Un} (hk : k < σ.Tl) (h : σ.lay k = .sgn u)
    (IH : ∀ w s, bv F A L P σ μIn Rr bb Gt k w s = Φ F A L P σ μIn bb Gt k w s)
    (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s = Φ F A L P σ μIn bb Gt (k + 1) w s := by
  obtain ⟨x, c, g, gb⟩ := w
  have hks := σ.lay_eq_sgn h
  have hnr : ∀ i, σ.lay k ≠ .rep i := fun i h' => by rw [h] at h'; cases h'
  have hkI := kI_ne σ hnr
  rw [bv_perm F A L P σ μIn Rr bb Gt (by omega)
    (fun s => sgnE F L P u (fun j => (sIdx σ s (σ.kI j)).1)) (by rw [step_eq, h]; rfl), IH]
  set ys : I → Mk := fun j => (sIdx σ s (σ.kI j)).1 with hys
  set φ := sgnPhi L P u ys gb with hφ
  set m := (F.sgn u φ).symm (x, c, g) with hm
  have hsym : (sgnE F L P u ys).symm (x, c, (g, gb)) = (m.1, m.2.1, (m.2.2, gb)) := rfl
  rw [hsym]
  have hg : F.sgn u φ m = (x, c, g) := Equiv.apply_symm_apply _ _
  have hgj : ∀ j, F.muOf j g = if σ.uOf j = u then μIn u m.2.2 else F.muOf j m.2.2 := by
    intro j
    have e := congrArg (fun t : Lbl Mu W C G => F.muOf j t.2.2) hg
    simp only at e
    rw [← e]
    split_ifs with hj
    · exact hrec u φ m j hj
    · exact hkeep u φ m j hj
  have e1 : ∀ i, (σ.kI i < k + 1) = (σ.kI i < k) := fun i => propext (by have := hkI i; omega)
  have hCiff : Cnd F P σ μIn bb Gt (k + 1) (x, c, (g, gb)) s ↔
      Cnd F P σ μIn bb Gt k (m.1, m.2.1, (m.2.2, gb)) s := by
    unfold Cnd
    refine and_congr ?_ (and_congr ?_ ?_)
    · unfold CndS; simp only [e1]
    · unfold CndB; simp only [e1]
    · unfold CndR
      constructor
      · rintro ⟨h1, -⟩
        refine ⟨fun j hj => ?_, fun j hj hk2 => ?_⟩
        · have hju : σ.uOf j ≠ u := fun he => by rw [he, ← hks] at hj; omega
          have := h1 j (by omega)
          rwa [hgj, if_neg hju] at this
        · have hju := σ.uOf_eq_of_pending (hks ▸ hj) (hks ▸ hk2)
          have := h1 j (by rw [hju, ← hks]; omega)
          rw [hgj, if_pos hju] at this
          rw [hju]; exact this
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj => ?_, fun j hj hk2 => ?_⟩
        · rw [hgj]
          split_ifs with hju
          · have := σ.kI_add_le_sI j
            rw [hju] at this
            have h3 := h2 j (by rw [hks]; omega) (by rw [hju, hks])
            rw [hju] at h3; exact h3
          · have hne : σ.sI (σ.uOf j) ≠ k := fun he => hju (sI_inj σ (he.trans hks))
            exact h1 j (by omega)
        · exfalso
          have hju := σ.uOf_eq_of_pending (i := j) (u := u) (by have := hkI j; rw [← hks]; omega)
            (by rw [← hks]; omega)
          rw [hju, ← hks] at hk2; omega
  have hD : Cnd F P σ μIn bb Gt k (m.1, m.2.1, (m.2.2, gb)) s →
      (F.sgn u (foB L P bb (Hof σ Gt) (xS σ Gt s) u)).symm (x, c, g) = m := by
    intro hC
    have hfo : (fun _ : Mu => foB L P bb (Hof σ Gt) (xS σ Gt s) u (μIn u m.2.2)) = φ := by
      funext _
      show _ = L.outD u (fun j => P.dat (ys j, gb.2 j))
      have hcv : ∀ j, σ.uOf j = u → gb.2 j = cval P σ bb Gt s j := by
        intro j hj
        have := σ.kI_add_le_sI j
        rw [hC.2.1.2 j, if_pos (by rw [hj] at this; omega)]
      have hmu : ∀ j, σ.uOf j = u → μIn u m.2.2 = mS σ s j := by
        intro j hj
        have := σ.kI_add_le_sI j
        have h3 := hC.2.2.2 j (by rw [hj] at this; omega) (by rw [hj, hks])
        rw [hj] at h3; exact h3
      unfold foB
      cases bb
      · simp only [Bool.false_eq_true, if_false]
        unfold fo0
        refine hloc u _ _ fun j hj => ?_
        rw [hcv j hj, hmu j hj]
        rfl
      · simp only [if_true]
        unfold fo1
        refine hloc u _ _ fun j hj => ?_
        rw [hcv j hj]
        rfl
    rw [Equiv.symm_apply_eq, hread, hfo, hg]
  unfold Φ
  rw [amp_congr P σ hkI s]
  by_cases hC : Cnd F P σ μIn bb Gt k (m.1, m.2.1, (m.2.2, gb)) s
  · rw [if_pos hC, if_pos (hCiff.2 hC), qv_succ, h]
    show _ = _ * qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) k
      ((F.sgn u (foB L P bb (Hof σ Gt) (xS σ Gt s) u)).symm (x, c, g))
    rw [hD hC]
  · rw [if_neg hC, if_neg (fun h' => hC (hCiff.1 h'))]


theorem quad_P1 (i j : I) : σ.kI j < σ.kI i + 4 ↔ σ.kI j < σ.kI i ∨ j = i := by
  constructor
  · intro hj
    by_contra hc
    push_neg at hc
    obtain ⟨d', hd', he⟩ : ∃ d', d' < 4 ∧ σ.kI j = σ.kI i + d' :=
      ⟨σ.kI j - σ.kI i, by omega, by omega⟩
    have h1 := σ.lay_kI i d' hd'
    rw [← he, lay_rep] at h1
    have h2 : (Sched.attEv j 0 : Ev Un I) = Sched.attEv i d' := h1
    exact hc.2 (Sched.attEv_inj (by omega) hd' h2).1
  · rintro (h | rfl) <;> omega

theorem quad_P2 (i : I) (u : Un) : ¬ (σ.kI i ≤ σ.sI u ∧ σ.sI u < σ.kI i + 4) := by
  rintro ⟨h1, h2⟩
  obtain ⟨d', hd', he⟩ : ∃ d', d' < 4 ∧ σ.sI u = σ.kI i + d' :=
    ⟨σ.sI u - σ.kI i, by omega, by omega⟩
  have h3 := σ.lay_kI i d' hd'
  rw [← he, σ.lay_sI] at h3
  unfold Sched.attEv at h3
  split_ifs at h3 <;> simp at h3

include hact hsl hloc hdy hdy1 in
theorem quad_core (i : I) (x : Mu × W) (c : C) (g : G) (a : Mu × W) (d : C) (cv : I → C)
    (s : Fin (σ.Tl + 1) → Mk × Mu) (O : C) (hO : a = default → O = cval P σ bb Gt s i)
    (hk0 : σ.kI i < σ.Tl + 1) :
    (((Real.sqrt (pS P μIn (σ.uOf i) (x, c, g, (a, cv i + d - O), Function.update cv i (-d))
        (s ⟨σ.kI i, hk0⟩))) : ℝ) : ℂ) *
      Φ F A L P σ μIn bb Gt (σ.kI i) (x, c, g, (a, cv i + d - O), Function.update cv i (-d))
        (Function.update s ⟨σ.kI i, hk0⟩ default) =
    Φ F A L P σ μIn bb Gt (σ.kI i + 4) (x, c, g, (a, d), cv) s := by
  set k := σ.kI i with hkdef
  set s' := Function.update s ⟨k, hk0⟩ default with hs'
  have hsk : sIdx σ s k = s ⟨k, hk0⟩ := sIdx_kI σ s i
  have hsj : ∀ j, j ≠ i → sIdx σ s' (σ.kI j) = sIdx σ s (σ.kI j) := by
    intro j hj
    rw [hs', sIdx_upd, if_neg (fun he => hj (σ.kI_injective he))]
  have hyj : ∀ j, j ≠ i → yS σ s' j = yS σ s j := fun j hj => by unfold yS; rw [hsj j hj]
  have hmj : ∀ j, j ≠ i → mS σ s' j = mS σ s j := fun j hj => by unfold mS; rw [hsj j hj]
  have hcj : ∀ j, j ≠ i → cval P σ bb Gt s' j = cval P σ bb Gt s j := fun j hj => by
    unfold cval; rw [hyj j hj, hmj j hj]
  have P3 := σ.kI_add_le_sI i
  have key : (Cnd F P σ μIn bb Gt k (x, c, g, (a, cv i + d - O), Function.update cv i (-d)) s' ∧
      mS σ s i = μIn (σ.uOf i) g) ↔ Cnd F P σ μIn bb Gt (k + 4) (x, c, g, (a, d), cv) s := by
    constructor
    · rintro ⟨⟨hS, ⟨hsv, hcv⟩, hR1, hR2⟩, hμ⟩
      have ha : a = default := congrArg Prod.fst hsv
      have hd : d = 0 := by
        have := hcv i
        dsimp only at this
        rw [Function.update_self, if_neg (by omega)] at this
        exact neg_eq_zero.1 this
      have hcvi : cv i = cval P σ bb Gt s i := by
        have := congrArg Prod.snd hsv
        simp only at this
        rw [hO ha, hd, add_zero, sub_eq_zero] at this
        exact this
      refine ⟨fun k' hk' => ?_, ⟨?_, fun j => ?_⟩, fun j hj => ?_, fun j hj hk2 => ?_⟩
      · by_cases hkk : k' = ⟨k, hk0⟩
        · exact absurd (by rw [hkk]) (hk' i (by omega))
        · have := hS k' (fun j hj => hk' j (by omega))
          rwa [hs', Function.update_of_ne hkk] at this
      · show (a, d) = (default, 0); rw [ha, hd]
      · dsimp only
        by_cases hji : j = i
        · subst hji; rw [if_pos (by omega)]; exact hcvi
        · have := hcv j
          dsimp only at this
          rw [Function.update_of_ne hji] at this
          rw [this, hcj j hji]
          have := (quad_P1 σ i j).not
          by_cases hjk : σ.kI j < k
          · rw [if_pos hjk, if_pos (by omega)]
          · rw [if_neg hjk, if_neg (fun h => by
              rcases (quad_P1 σ i j).1 h with h' | h'
              · exact hjk h'
              · exact hji h')]
      · have hji : j ≠ i := fun he => by rw [he] at hj; omega
        have h2 : σ.sI (σ.uOf j) < k := by
          have := quad_P2 σ i (σ.uOf j); omega
        rw [← hmj j hji]; exact hR1 j h2
      · by_cases hji : j = i
        · subst hji; exact hμ.symm
        · have h1 : σ.kI j < k := by
            rcases (quad_P1 σ i j).1 hj with h' | h'
            · exact h'
            · exact absurd h' hji
          rw [← hmj j hji]; exact hR2 j h1 (by omega)
    · rintro ⟨hS, ⟨hsv, hcv⟩, hR1, hR2⟩
      have ha : a = default := congrArg Prod.fst hsv
      have hd : d = 0 := congrArg Prod.snd hsv
      have hcvi : cv i = cval P σ bb Gt s i := by
        have := hcv i; dsimp only at this; rw [this, if_pos (by omega)]
      refine ⟨⟨fun k' hk' => ?_, ⟨?_, fun j => ?_⟩, fun j hj => ?_, fun j hj hk2 => ?_⟩, ?_⟩
      · by_cases hkk : k' = ⟨k, hk0⟩
        · rw [hkk, hs', Function.update_self]
        · rw [hs', Function.update_of_ne hkk]
          refine hS k' fun j hj => ?_
          by_cases hji : j = i
          · subst hji; intro he; exact hkk (Fin.ext he)
          · exact hk' j (by rcases (quad_P1 σ i j).1 hj with h' | h'
                            · exact h'
                            · exact absurd h' hji)
      · show (a, cv i + d - O) = (default, 0)
        rw [ha, hd, hO ha, hcvi, add_zero, sub_self]
      · dsimp only
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, if_neg (by omega), hd, neg_zero]
        · have := hcv j
          dsimp only at this
          rw [Function.update_of_ne hji, this, hcj j hji]
          by_cases hjk : σ.kI j < k
          · rw [if_pos hjk, if_pos (by omega)]
          · rw [if_neg hjk, if_neg (fun h => by
              rcases (quad_P1 σ i j).1 h with h' | h'
              · exact hjk h'
              · exact hji h')]
      · have hji : j ≠ i := fun he => by rw [he] at hj; omega
        rw [hmj j hji]; exact hR1 j (by omega)
      · have hji : j ≠ i := fun he => by rw [he] at hj; omega
        have h4 : k + 4 ≤ σ.sI (σ.uOf j) := by
          have := quad_P2 σ i (σ.uOf j); omega
        rw [hmj j hji]; exact hR2 j (by omega) h4
      · exact (hR2 i (by omega) P3).symm
  have hamp : amp P σ (k + 4) s = (((Real.sqrt (P.dy (yS σ s i))) : ℝ) : ℂ) * amp P σ k s' := by
    unfold amp
    have hf : Finset.univ.filter (fun j => σ.kI j < k + 4) =
        insert i (Finset.univ.filter (fun j => σ.kI j < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [quad_P1 σ i j]; tauto
    rw [hf, Finset.prod_insert (by simp; omega)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun he => by
      rw [he] at hj; simp at hj; omega
    rw [hyj j hji]
  have hqv : qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) (k + 4) =
      qv F A L P σ bb (Hof σ Gt) (xS σ Gt s') k := by
    have l0 := lay_rep σ i
    have l1 : σ.lay (k + 1) = .prp i := by simpa [Sched.attEv] using σ.lay_kI i 1 (by omega)
    have l2 : σ.lay (k + 2) = .sq i := by simpa [Sched.attEv] using σ.lay_kI i 2 (by omega)
    have l3 : σ.lay (k + 3) = .fin i := by simpa [Sched.attEv] using σ.lay_kI i 3 (by omega)
    show qopE F A L P bb _ _ (σ.lay (k + 3)) (qopE F A L P bb _ _ (σ.lay (k + 2))
      (qopE F A L P bb _ _ (σ.lay (k + 1)) (qopE F A L P bb _ _ (σ.lay k) _))) = _
    rw [l0, l1, l2, l3]
    exact qv_indep F A L P σ hsl hact hloc bb _ k _ _ fun j hj => by
      have hji : j ≠ i := fun he => by rw [he] at hj; omega
      unfold xS; rw [hyj j hji]
  have hpS : pS P μIn (σ.uOf i) (x, c, g, (a, cv i + d - O), Function.update cv i (-d))
      (s ⟨k, hk0⟩) = P.dy (yS σ s i) * if mS σ s i = μIn (σ.uOf i) g then 1 else 0 := by
    unfold pS yS mS; rw [hsk]
  unfold Φ
  rw [hpS]
  by_cases hC : Cnd F P σ μIn bb Gt (k + 4) (x, c, g, (a, d), cv) s
  · obtain ⟨hC3, hμ⟩ := key.2 hC
    rw [if_pos hC3, if_pos hC, if_pos hμ, mul_one, hamp, hqv]
    ring
  · rw [if_neg hC]
    by_cases hμ : mS σ s i = μIn (σ.uOf i) g
    · rw [if_neg (fun h => hC (key.1 ⟨h, hμ⟩)), mul_zero]
    · rw [if_neg hμ, mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

include hact hsl hloc hdy hdy1 in
theorem step_quad (i : I)
    (IH : ∀ w s, bv F A L P σ μIn Rr bb Gt (σ.kI i) w s = Φ F A L P σ μIn bb Gt (σ.kI i) w s)
    (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (σ.kI i + 4) w s = Φ F A L P σ μIn bb Gt (σ.kI i + 4) w s := by
  obtain ⟨x, c, g, ⟨a, d⟩, cv⟩ := w
  have hT := σ.kI_lt_Tl i
  have hk0 : σ.kI i < σ.Tl + 1 := by omega
  have l0 := lay_rep σ i
  have l1 : σ.lay (σ.kI i + 1) = .prp i := by simpa [Sched.attEv] using σ.lay_kI i 1 (by omega)
  have l2 : σ.lay (σ.kI i + 2) = .sq i := by simpa [Sched.attEv] using σ.lay_kI i 2 (by omega)
  have l3 : σ.lay (σ.kI i + 3) = .fin i := by simpa [Sched.attEv] using σ.lay_kI i 3 (by omega)
  have e3 := bv_perm F A L P σ μIn Rr bb Gt (k := σ.kI i + 3) (by omega)
    (fun s => finE (ptG P (sIdx σ s (σ.kI i))) i) (by rw [step_eq, l3]; rfl) (x, c, g, (a, d), cv) s
  have e2 := fun w' => bv_query F A L P σ μIn Rr bb Gt (k := σ.kI i + 2) (by omega)
    (by rw [step_eq, l2]; rfl) w' s
  have e1 := fun w' => bv_perm F A L P σ μIn Rr bb Gt (k := σ.kI i + 1) (by omega)
    (fun s => prpE (ptG P (sIdx σ s (σ.kI i)))) (by rw [step_eq, l1]; rfl) w' s
  have e0 := fun w' => bv_rep F A L P σ μIn Rr bb Gt hdy hdy1 hk0 l0 w' s
  refine ((e3.trans (e2 _)).trans ((e1 _).trans (e0 _))).trans ?_
  rw [IH]
  have hp : ptG P (sIdx σ s (σ.kI i)) = pntS P σ s i := rfl
  simp only [finE, prpE, Equiv.coe_fn_symm_mk, Equiv.swap_apply_self, hp]
  refine quad_core F A L P σ μIn bb Gt hsl hact hloc hdy hdy1 i x c g a d cv s _ (fun ha => ?_) hk0
  rw [ha, Equiv.swap_apply_left]
  exact tau_quad F A L P σ μIn Rr bb s Gt i


/-- Positions not strictly inside an attempt's four steps. -/
def Good (k : ℕ) : Prop := ∀ i d, 0 < d → d < 4 → k ≠ σ.kI i + d

include hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV in
theorem step_one {k : ℕ} (hk : k < σ.Tl) (hg : Good σ k) (hnr : ∀ i, σ.lay k ≠ .rep i)
    (IH : ∀ w s, bv F A L P σ μIn Rr bb Gt k w s = Φ F A L P σ μIn bb Gt k w s)
    (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (k + 1) w s = Φ F A L P σ μIn bb Gt (k + 1) w s := by
  rcases σ.lay_inv k with ⟨h, h0⟩ | h | ⟨u, h, -⟩ | ⟨u, h, -⟩ | ⟨i, d, hd, h, hk'⟩ |
      ⟨n, -, h, -⟩ | ⟨n, -, h, -⟩
  · omega
  · exact step_idle F A L P σ μIn Rr bb Gt hk h IH w s
  · exact step_vU F A L P σ μIn Rr bb Gt hV hk h IH w s
  · exact step_sgn F A L P σ μIn Rr bb Gt hloc hread hrec hkeep hk h IH w s
  · exfalso
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · exact hnr i (by rw [h]; rfl)
    · exact hg i d hdpos hd hk'
  · exact step_uA F A L P σ μIn Rr bb Gt hU hk h IH w s
  · exact step_aq F A L P σ μIn Rr bb Gt hsl hact hprio hprio_mem hk h IH w s

include hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV hdy hdy1 in
/-- **The invariant holds along the whole schedule.** -/
theorem inv_main : ∀ k, k ≤ σ.Tl → Good σ k → ∀ w s,
    bv F A L P σ μIn Rr bb Gt k w s = Φ F A L P σ μIn bb Gt k w s := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkT hg w s
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact step_base F A L P σ μIn Rr bb Gt w s
    · by_cases hq : ∃ i, k = σ.kI i + 4
      · obtain ⟨i, rfl⟩ := hq
        refine step_quad F A L P σ μIn Rr bb Gt hsl hact hloc hdy hdy1 i
          (fun w s => ih (σ.kI i) (by omega) (by omega) ?_ w s) w s
        intro j d hd0 hd4 he
        have h1 := σ.lay_kI j d hd4
        rw [← he, lay_rep] at h1
        have h2 : (Sched.attEv i 0 : Ev Un I) = Sched.attEv j d := h1
        have := (Sched.attEv_inj (by omega) hd4 h2).2
        omega
      · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
        have hg0 : Good σ k0 := by
          intro i d hd0 hd4 he
          by_cases hd3 : d + 1 < 4
          · exact hg i (d + 1) (by omega) hd3 (by omega)
          · exact hq ⟨i, by omega⟩
        have hnr : ∀ i, σ.lay k0 ≠ .rep i := fun i h =>
          hg i 1 (by omega) (by omega) (by rw [σ.lay_eq_rep h])
        exact step_one F A L P σ μIn Rr bb Gt hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV
          (by omega) hg0 hnr (fun w s => ih k0 (by omega) (by omega) hg0 w s) w s

include hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV hdy hdy1 in
theorem bv_final (w : WG Mu W C G I) (s : Fin (σ.Tl + 1) → Mk × Mu) :
    bv F A L P σ μIn Rr bb Gt (σ.Tl + 1) w s =
      (if CndS σ σ.Tl s ∧ CndB P σ bb Gt σ.Tl w.2.2.2 s then amp P σ σ.Tl s else 0) *
        Rr (mask (fun ℓ : Lbl Mu W C G => Rk σ σ.Tl s (fun j => F.muOf j ℓ.2.2) = true)
          (qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) σ.Tl)) (w.1, w.2.1, w.2.2.1) := by
  have hnp : ∀ i, σ.kI i < σ.Tl → σ.sI (σ.uOf i) < σ.Tl := fun i _ => σ.sI_lt_Tl _
  have hg : Good σ σ.Tl := fun i d _ hd he => by have := σ.kI_lt_Tl i; omega
  rw [bv_lift F A L P σ μIn Rr bb Gt (by omega) Rr (by rw [step_eq, σ.lay_Tl]; rfl)]
  simp_rw [inv_main F A L P σ μIn Rr bb Gt hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV
    hdy hdy1 σ.Tl le_rfl hg]
  rw [slice_eq F A L P σ μIn bb Gt hnp, LinearIsometryEquiv.map_smul, PiLp.smul_apply,
    smul_eq_mul]


/-! ### The final measurement and the average over the purified randomness -/

/-- The final measurement of `Dg`: accept iff the game's register (after the rotation `Rr`) is
in `Bs`. -/
def accFun (Bs : Finset (Lbl Mu W C G)) :
    Cl (Mu × W) C (ZG Mu W C G I) (Mk × Mu) (σ.Tl + 1) → (Mu × W → C) → Bool :=
  fun c _ => decide ((c.1.1, c.1.2.1, c.1.2.2.1) ∈ Bs)

variable (Bs : Finset (Lbl Mu W C G))
  (hrot : ∀ v, ‖A.K.starProjection v‖ ^ 2 = ∑ m ∈ Bs, ‖Rr v m‖ ^ 2)
  (hK : ∀ (R : (I → Mu) → Bool) (v : Sp Mu W C G),
    A.K.starProjection (mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) v) =
      mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) (A.K.starProjection v))

include hdy in
theorem gb_sum (s : Fin (σ.Tl + 1) → Mk × Mu) :
    ∑ gb : Gb Mu W C I,
      ‖(if CndS σ σ.Tl s ∧ CndB P σ bb Gt σ.Tl gb s then amp P σ σ.Tl s else 0)‖ ^ 2 =
    if CndS σ σ.Tl s then ∏ j, P.dy (yS σ s j) else 0 := by
  have hlt : ∀ j, σ.kI j < σ.Tl := fun j => by have := σ.kI_lt_Tl j; omega
  have hB : ∀ gb, CndB P σ bb Gt σ.Tl gb s ↔
      gb = ((default, 0), fun j => cval P σ bb Gt s j) := by
    intro gb
    unfold CndB
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1 (funext fun j => by rw [h2 j, if_pos (hlt j)])
    · rintro rfl
      exact ⟨rfl, fun j => by rw [if_pos (hlt j)]⟩
  have hamp : ‖amp P σ σ.Tl s‖ ^ 2 = ∏ j, P.dy (yS σ s j) := by
    unfold amp
    rw [Finset.filter_true_of_mem (fun j _ => hlt j), norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hdy _)]
  by_cases hS : CndS σ σ.Tl s
  · rw [if_pos hS, Finset.sum_eq_single ((default, 0), fun j => cval P σ bb Gt s j)]
    · rw [if_pos ⟨hS, (hB _).2 rfl⟩, hamp]
    · intro gb _ hgb
      rw [if_neg (fun h => hgb ((hB gb).1 h.2)), norm_zero]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hS]
    refine Finset.sum_eq_zero fun gb _ => ?_
    rw [if_neg (fun h => hS h.1), norm_zero]
    ring

include hrot in
theorem w_sum (κ : Gb Mu W C I → ℂ) (v : Sp Mu W C G) :
    ∑ w : WG Mu W C G I, (if decide ((w.1, w.2.1, w.2.2.1) ∈ Bs) = true then
      ‖κ w.2.2.2 * Rr v (w.1, w.2.1, w.2.2.1)‖ ^ 2 else 0) =
    (∑ gb, ‖κ gb‖ ^ 2) * ‖A.K.starProjection v‖ ^ 2 := by
  rw [hrot, ← (eL (Mu := Mu) (W := W) (C := C) (G := G) (I := I)).symm.sum_comp,
    Fintype.sum_prod_type_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun gb _ => ?_
  have h1 : ∀ ℓ : Lbl Mu W C G, (eL (I := I)).symm (ℓ, gb) = (ℓ.1, ℓ.2.1, (ℓ.2.2, gb)) :=
    fun _ => rfl
  simp only [h1, decide_eq_true_eq, Prod.mk.eta]
  rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [norm_mul, mul_pow]

include hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV hdy hdy1 hrot hK in
theorem basisProb_branch :
    basisProb (fun m : Lab (Mu × W) C (ZG Mu W C G I) (Mk × Mu) (σ.Tl + 1) =>
        accFun σ Bs m.1 (fun x => m.2 (Sum.inl x)) = true)
      ((Dg F A L P σ μIn Rr).evolve (ptG P) (fun _ => bb) 0 (σ.Tl + 1)
        (initG _ _ _ _ _ (ψ0 A) Gt)) =
    ∑ y : I → Mk, (∏ j, P.dy (y j)) * ‖A.K.starProjection
      (qv F A L P σ bb (Hof σ Gt) (fun j => (y j, fIdx σ Gt (σ.kI j))) σ.Tl)‖ ^ 2 := by
  rw [ReproAlg.basisProb_evolve_initG, Fintype.sum_prod_type_right]
  have hstep : ∀ s : Fin (σ.Tl + 1) → Mk × Mu,
      (∑ w : WG Mu W C G I, if decide ((w.1, w.2.1, w.2.2.1) ∈ Bs) = true then
        ‖bv F A L P σ μIn Rr bb Gt (σ.Tl + 1) w s‖ ^ 2 else 0) =
      (if CndS σ σ.Tl s then ∏ j, P.dy (yS σ s j) else 0) *
        ‖mask (fun ℓ : Lbl Mu W C G => Rk σ σ.Tl s (fun j => F.muOf j ℓ.2.2) = true)
          (A.K.starProjection (qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) σ.Tl))‖ ^ 2 := by
    intro s
    simp_rw [bv_final F A L P σ μIn Rr bb Gt hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV
      hdy hdy1 _ s]
    rw [w_sum A Rr Bs hrot (fun gb => if CndS σ σ.Tl s ∧ CndB P σ bb Gt σ.Tl gb s then
      amp P σ σ.Tl s else 0), gb_sum P σ bb Gt hdy s, hK]
  refine (Finset.sum_congr rfl fun s _ => hstep s).trans ?_
  have hkk : ∀ j, σ.kI j < σ.Tl + 1 := fun j => by have := σ.kI_lt_Tl j; omega
  let kk : I → Fin (σ.Tl + 1) := fun j => ⟨σ.kI j, hkk j⟩
  have hkkI : Function.Injective kk := fun a b h => σ.kI_injective (congrArg Fin.val h)
  let Fn : (I → Mk × Mu) → ℝ := fun t => (∏ j, P.dy (t j).1) *
    ‖mask (fun ℓ : Lbl Mu W C G => (fun j => F.muOf j ℓ.2.2) = (fun j => (t j).2))
      (A.K.starProjection
        (qv F A L P σ bb (Hof σ Gt) (fun j => ((t j).1, fIdx σ Gt (σ.kI j))) σ.Tl))‖ ^ 2
  have hcong : ∀ s : Fin (σ.Tl + 1) → Mk × Mu,
      (if CndS σ σ.Tl s then ∏ j, P.dy (yS σ s j) else 0) *
        ‖mask (fun ℓ : Lbl Mu W C G => Rk σ σ.Tl s (fun j => F.muOf j ℓ.2.2) = true)
          (A.K.starProjection (qv F A L P σ bb (Hof σ Gt) (xS σ Gt s) σ.Tl))‖ ^ 2 =
      if ∀ j', (∀ i, j' ≠ kk i) → s j' = default then Fn (s ∘ kk) else 0 := by
    intro s
    have hS : CndS σ σ.Tl s ↔ ∀ j', (∀ i, j' ≠ kk i) → s j' = default := by
      unfold CndS
      constructor
      · intro h j' hj'
        exact h j' fun i _ he => hj' i (Fin.ext he)
      · intro h j' hj'
        exact h j' fun i he => hj' i (σ.kI_lt_Tl i |> fun _ => by omega) (congrArg Fin.val he)
    have hy : ∀ j, sIdx σ s (σ.kI j) = s (kk j) := fun j => sIdx_kI σ s j
    by_cases h : CndS σ σ.Tl s
    · rw [if_pos h, if_pos (hS.1 h)]
      simp only [Fn, Function.comp]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        unfold yS; rw [hy]
      · have hx : xS σ Gt s = fun j => ((s (kk j)).1, fIdx σ Gt (σ.kI j)) := by
          funext j; unfold xS yS; rw [hy]
        rw [hx, mask_congr _ (fun ℓ : Lbl Mu W C G => (fun j => F.muOf j ℓ.2.2) =
            (fun j => (s (kk j)).2))]
        intro ℓ
        unfold Rk
        rw [decide_eq_true_eq]
        constructor
        · intro h1; funext j
          have := h1 j (σ.sI_lt_Tl _)
          simp only at this ⊢
          rw [this]; unfold mS; rw [hy]
        · intro h1 j _
          have := congrFun h1 j
          simp only at this ⊢
          rw [this]; unfold mS; rw [hy]
    · rw [if_neg h, if_neg (fun h' => h (hS.2 h')), zero_mul]
  rw [Finset.sum_congr rfl fun s _ => hcong s]
  have hsum : (∑ s : Fin (σ.Tl + 1) → Mk × Mu,
      if ∀ j', (∀ i, j' ≠ kk i) → s j' = default then Fn (s ∘ kk) else 0) = ∑ t, Fn t := by
    convert sum_ext_inj kk hkkI Fn
  rw [hsum, ← (Equiv.arrowProdEquivProdArrow I (fun _ => Mk) (fun _ => Mu)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsy : ∀ (μ : I → Mu) j,
      (Equiv.arrowProdEquivProdArrow I (fun _ => Mk) (fun _ => Mu)).symm (y, μ) j = (y j, μ j) :=
    fun _ _ => rfl
  simp only [Fn, hsy]
  rw [← Finset.mul_sum]
  congr 1
  exact mask_part (fun ℓ : Lbl Mu W C G => fun j => F.muOf j ℓ.2.2) _


include hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV hdy hdy1 hrot hK in
theorem acc_avg :
    (Dg F A L P σ μIn Rr).accProb (ptG P) (accFun σ Bs) (fun _ => bb) =
      (Fintype.card (Orc (Mu × W) C (σ.Tl + 1)) : ℝ)⁻¹ * ∑ T' : Orc (Mu × W) C (σ.Tl + 1),
        ∑ y : I → Mk, (∏ j, P.dy (y j)) * ‖A.K.starProjection
          (qv F A L P σ bb (Hof σ T') (fun j => (y j, fIdx σ T' (σ.kI j))) σ.Tl)‖ ^ 2 := by
  rw [ReproAlg.accProb_purify _ _ (ψ0 A) rfl]
  congr 1
  exact Finset.sum_congr rfl fun T' _ => basisProb_branch F A L P σ μIn Rr bb T' hsl hact hprio
    hprio_mem hloc hread hrec hkeep hU hV hdy hdy1 Bs hrot hK

include hu hsl in
theorem accG_eq :
    ∑ j : (Mu × W → C) × (I → Mk × C),
      wR P j * accRun F A σ.qH j.1 (foB L P bb j.1 j.2) (entB P bb j.2) =
    (Fintype.card (Orc (Mu × W) C (σ.Tl + 1)) : ℝ)⁻¹ * ∑ T' : Orc (Mu × W) C (σ.Tl + 1),
      ∑ y : I → Mk, (∏ j, P.dy (y j)) * ‖A.K.starProjection
        (qv F A L P σ bb (Hof σ T') (fun j => (y j, fIdx σ T' (σ.kI j))) σ.Tl)‖ ^ 2 := by
  have hacc : ∀ H x, accRun F A σ.qH H (foB L P bb H x) (entB P bb x) =
      ‖A.K.starProjection (qv F A L P σ bb H x σ.Tl)‖ ^ 2 := by
    intro H x; unfold accRun acceptProb; rw [qv_Tl F A L P σ hu hsl]
  simp_rw [hacc]
  set Ψ : (Mu × W → C) → (I → C) → ℝ := fun H c => ∑ y : I → Mk, (∏ j, P.dy (y j)) *
    ‖A.K.starProjection (qv F A L P σ bb H (fun j => (y j, c j)) σ.Tl)‖ ^ 2 with hΨ
  have hkk : ∀ j, σ.kI j < σ.Tl + 1 := fun j => by have := σ.kI_lt_Tl j; omega
  let kk : I → Fin (σ.Tl + 1) := fun j => ⟨σ.kI j, hkk j⟩
  have hkkI : Function.Injective kk := fun a b h => σ.kI_injective (congrArg Fin.val h)
  have hcI : (Fintype.card (I → C) : ℝ)⁻¹ = ∏ _j : I, (Fintype.card C : ℝ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun]; push_cast; rw [inv_pow]
  -- the right side
  have he := Equiv.sumArrowEquivProdArrow (Mu × W) (Fin (σ.Tl + 1)) C
  have hR : (Fintype.card (Orc (Mu × W) C (σ.Tl + 1)) : ℝ)⁻¹ * ∑ T' : Orc (Mu × W) C (σ.Tl + 1),
      ∑ y : I → Mk, (∏ j, P.dy (y j)) * ‖A.K.starProjection
        (qv F A L P σ bb (Hof σ T') (fun j => (y j, fIdx σ T' (σ.kI j))) σ.Tl)‖ ^ 2 =
      ∑ H, (Fintype.card (Mu × W → C) : ℝ)⁻¹ *
        ((Fintype.card (I → C) : ℝ)⁻¹ * ∑ c, Ψ H c) := by
    rw [← (Equiv.sumArrowEquivProdArrow (Mu × W) (Fin (σ.Tl + 1)) C).symm.sum_comp,
      Fintype.sum_prod_type, Fintype.card_congr (Equiv.sumArrowEquivProdArrow _ _ _),
      Fintype.card_prod, Nat.cast_mul, mul_inv, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    refine congrArg (HMul.hMul _) ?_
    rw [← avg_comp_inj kk hkkI (Ψ H)]
    refine congrArg (HMul.hMul _) ?_
    refine Finset.sum_congr rfl fun fr _ => ?_
    have hf : ∀ j, fIdx σ ((Equiv.sumArrowEquivProdArrow (Mu × W) (Fin (σ.Tl + 1)) C).symm
        (H, fr)) (σ.kI j) = fr (kk j) := fun j => by unfold fIdx; rw [dif_pos (hkk j)]; rfl
    have hH : Hof σ ((Equiv.sumArrowEquivProdArrow (Mu × W) (Fin (σ.Tl + 1)) C).symm (H, fr)) =
        H := rfl
    simp only [hΨ, hf, hH]
    rfl
  rw [hR, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← (Equiv.arrowProdEquivProdArrow I (fun _ => Mk) (fun _ => C)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  simp only [hΨ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
  have hsy : (Equiv.arrowProdEquivProdArrow I (fun _ => Mk) (fun _ => C)).symm (y, c) =
      fun j => (y j, c j) := rfl
  simp only [wR, wH, pw, Att.dR, hsy]
  rw [Finset.prod_mul_distrib, ← hcI]
  ring

end Main

end Inv


section Hop

variable {Mu W C G Zs Mk Out Un I : Type}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Zs] [DecidableEq Zs] [Fintype Mk] [DecidableEq Mk] [Fintype Un] [DecidableEq Un]
  [Fintype I] [DecidableEq I] [Inhabited Mu] [Inhabited W] [Inhabited Mk]

theorem norm_ψ0 (A : Adv Mu W C G Un) (hinit : ‖A.init‖ = 1) : ‖(ψ0 (I := I) A)‖ = 1 := by
  have h2 : ‖(ψ0 (I := I) A)‖ ^ 2 = ‖A.init‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← (eL (Mu := Mu) (W := W) (C := C) (G := G) (I := I)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_eq_single ((default, 0), 0)]
    · show ‖(if ((default, 0), (0 : I → C)) = ((default, 0), 0) then A.init (ℓ.1, ℓ.2.1, ℓ.2.2)
        else 0)‖ ^ 2 = _
      simp
    · intro gb _ hgb
      show ‖(if gb = ((default, 0), 0) then A.init (ℓ.1, ℓ.2.1, ℓ.2.2) else 0)‖ ^ 2 = 0
      rw [if_neg hgb, norm_zero]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinit, one_pow] at h2
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (h2.trans (one_pow 2).symm)

variable (F : Iface Mu W C G Out Un I) (A : Adv Mu W C G Un) (L : Logic W C Zs Out Un I)
  (P : Att Mk W C Zs) (σ : Sched Un I) (μIn : Un → G → Mu)
  (Rr : Sp Mu W C G ≃ₗᵢ[ℂ] Sp Mu W C G)

theorem qhat_le (k : ℕ) : (Dg F A L P σ μIn Rr).qhat k ≤ σ.qH + Fintype.card I := by
  unfold ReproAlg.qhat
  rw [← Finset.card_filter]
  have hsub : (Finset.range k).filter (fun i => ((Dg F A L P σ μIn Rr).step i).isQuery = true) ⊆
      Finset.univ.image (fun i : I => σ.kI i + 2) ∪
        (Finset.range σ.qH).image (fun n => σ.aI n + 1) := by
    intro m hm
    have hq := (Finset.mem_filter.1 hm).2
    rw [step_eq] at hq
    cases hl : σ.lay m with
    | sq i =>
      have := σ.lay_eq_att (d := 2) (by omega) (show σ.lay m = Sched.attEv i 2 by rw [hl]; rfl)
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, this.symm⟩)
    | aq n =>
      obtain ⟨h1, h2⟩ := σ.lay_eq_aq hl
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 h2, h1.symm⟩)
    | _ => rw [hl] at hq; simp [stepOf, Step.isQuery] at hq
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ Fintype.card I + σ.qH := add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))
    _ = _ := Nat.add_comm _ _

theorem nRepro_le : (Dg F A L P σ μIn Rr).nRepro ≤ Fintype.card I := by
  unfold ReproAlg.nRepro
  rw [← Finset.card_filter]
  have hsub : (Finset.range (σ.Tl + 1)).filter
      (fun i => ((Dg F A L P σ μIn Rr).step i).isRepro = true) ⊆ Finset.univ.image σ.kI := by
    intro m hm
    have hq := (Finset.mem_filter.1 hm).2
    rw [step_eq] at hq
    cases hl : σ.lay m with
    | rep i => exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (σ.lay_eq_rep hl).symm⟩
    | _ => rw [hl] at hq; simp [stepOf, Step.isRepro] at hq
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- **`G₀ → G₁` from GHHM21 Thm. 1** (generic form): under the structural hypotheses, the
paper's bound `A_all (√((q_H + A_all) ε) + ½ (q_H + A_all) ε)` with `A_all = |I|`. -/
theorem hop_G01 (hu : σ.uord = F.uord) (hsl : σ.slot = F.slot)
    (hact : ∀ i, F.act i = F.slot (σ.uOf i))
    (hprio : F.prio.Pairwise (fun i j => σ.kI j < σ.kI i)) (hprio_mem : ∀ i, i ∈ F.prio)
    (hloc : ∀ u (d d' : I → Dat W C Zs), (∀ j, σ.uOf j = u → d j = d' j) →
      L.outD u d = L.outD u d')
    (hread : ∀ u (φ : Mu → Out) (m : Lbl Mu W C G),
      F.sgn u φ m = F.sgn u (fun _ => φ (μIn u m.2.2)) m)
    (hrec : ∀ u (φ : Mu → Out) (m : Lbl Mu W C G) j, σ.uOf j = u →
      F.muOf j (F.sgn u φ m).2.2 = μIn u m.2.2)
    (hkeep : ∀ u (φ : Mu → Out) (m : Lbl Mu W C G) j, σ.uOf j ≠ u →
      F.muOf j (F.sgn u φ m).2.2 = F.muOf j m.2.2)
    (hU : ∀ n (R : (I → Mu) → Bool) (v : Sp Mu W C G),
      A.U n (mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) (A.U n v))
    (hV : ∀ u (R : (I → Mu) → Bool) (v : Sp Mu W C G),
      A.V u (mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) (A.V u v))
    (hK : ∀ (R : (I → Mu) → Bool) (v : Sp Mu W C G),
      A.K.starProjection (mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => F.muOf j ℓ.2.2) = true) (A.K.starProjection v))
    (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1) {ε : ℝ}
    (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε) :
    |accG0 F A L P σ.qH - accG1 F A L P σ.qH| ≤
      (Fintype.card I : ℝ) * (Real.sqrt (((σ.qH + Fintype.card I : ℕ) : ℝ) * ε) +
        ((σ.qH + Fintype.card I : ℕ) : ℝ) * ε / 2) := by
  obtain ⟨Rr, Bs, hrot⟩ := exists_rot A.K
  have h0 : accG0 F A L P σ.qH =
      (Dg F A L P σ μIn Rr).accProb (ptG P) (accFun σ Bs) (fun _ => false) := by
    rw [acc_avg F A L P σ μIn Rr false hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV hdy
      hdy1 Bs hrot hK, ← accG_eq F A L P σ false hu hsl]
    rfl
  have h1 : accG1 F A L P σ.qH =
      (Dg F A L P σ μIn Rr).accProb (ptG P) (accFun σ Bs) (fun _ => true) := by
    rw [acc_avg F A L P σ μIn Rr true hsl hact hprio hprio_mem hloc hread hrec hkeep hU hV hdy
      hdy1 Bs hrot hK, ← accG_eq F A L P σ true hu hsl]
    rfl
  rw [h0, h1]
  have hε : 0 ≤ ε := eps_nonneg P hdy1 hent
  refine (Dg F A L P σ μIn Rr).ghhm_uniform_dist (ptG P) (accFun σ Bs) (ψ0 A) (norm_ψ0 A hinit)
    rfl ε _ (Fintype.card I) hε (Nat.cast_nonneg _) ?_ ?_ ?_
  · intro k V _ hV
    rw [step_eq] at hV
    cases hl : σ.lay k with
    | rep i =>
      rw [hl] at hV
      refine ⟨pS P μIn (σ.uOf i), (Step.repro.inj hV).symm,
        fun w t => pS_nonneg P μIn hdy hdy1 _ w t, fun w => pS_sum P μIn hdy hdy1 _ w,
        fun w x => ?_⟩
      calc ∑ t ∈ Finset.univ.filter (fun t => ptG P t = x), pS P μIn (σ.uOf i) w t
          ≤ ∑ t ∈ Finset.univ.filter (fun t => ptG P t = x), P.dy t.1 :=
            Finset.sum_le_sum fun t _ => by
              unfold pS; split_ifs
              · rw [mul_one]
              · rw [mul_zero]; exact hdy _
        _ = ∑ y ∈ Finset.univ.filter (fun y => P.wOf y = x.2), P.dy y := by
            refine Finset.sum_nbij' (fun t => t.1) (fun y => (y, x.1)) ?_ ?_ ?_ ?_ ?_
            · intro t ht
              have ht' := (Finset.mem_filter.1 ht).2
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← ht']; rfl⟩
            · intro y hy
              have hy' := (Finset.mem_filter.1 hy).2
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                show (x.1, P.wOf y) = x; rw [hy']⟩
            · intro t ht
              have ht' := (Finset.mem_filter.1 ht).2
              exact Prod.ext rfl (by rw [← ht']; rfl)
            · intro y _; rfl
            · intro t _; rfl
        _ ≤ ε := hent x.2
    | _ => rw [hl] at hV; cases hV
  · intro k _ _
    exact_mod_cast qhat_le F A L P σ μIn Rr k
  · exact nRepro_le F A L P σ μIn Rr

end Hop

end QRejG

namespace QRejG

theorem idxOf_finRange (n : ℕ) (a : Fin n) : (List.finRange n).idxOf a = a := by
  have h := (List.nodup_finRange n).idxOf_getElem a (by simp)
  simpa using h

/-- The schedule of `thm:qrej`: attempt `r` is unit `r`, units in index order. -/
def schedRej (nA qH : ℕ) (slot : Fin nA → ℕ) (hslot : ∀ r, slot r ≤ qH) :
    Sched (Fin nA) (Fin nA) :=
  ⟨List.finRange nA, slot, qH, nA, Equiv.refl _, id, List.nodup_finRange nA,
    List.mem_finRange, hslot⟩

/-- The schedule of `cor:qbatch`: attempt `(k, s)` belongs to batch `k`. -/
def schedBatch (N S qH : ℕ) (slot : Fin N → ℕ) (hslot : ∀ k, slot k ≤ qH) :
    Sched (Fin N) (Fin N × Fin S) :=
  ⟨List.finRange N, slot, qH, N * S, finProdFinEquiv, Prod.fst, List.nodup_finRange N,
    List.mem_finRange, hslot⟩

theorem schedRej_kI_lt {nA qH : ℕ} {slot : Fin nA → ℕ} (hslot : ∀ r, slot r ≤ qH)
    (hmono : Monotone slot) {a b : Fin nA} (hab : a < b) :
    (schedRej nA qH slot hslot).kI a < (schedRej nA qH slot hslot).kI b := by
  set σ := schedRej nA qH slot hslot
  unfold Sched.kI
  rw [σ.pos_lt_iff (σ.valid_u _ (σ.r_kI a)) (σ.valid_u _ (σ.r_kI b))]
  have h1 : σ.idx (σ.uOf a) = a := idxOf_finRange nA a
  have h2 : σ.idx (σ.uOf b) = b := idxOf_finRange nA b
  have h3 : σ.slot (σ.uOf a) ≤ σ.slot (σ.uOf b) := hmono (le_of_lt hab)
  have h4 : (a : ℕ) < b := hab
  rw [h1, h2]
  omega

theorem schedBatch_kI_lt {N S qH : ℕ} {slot : Fin N → ℕ} (hslot : ∀ k, slot k ≤ qH)
    (hmono : Monotone slot) {a b : Fin N × Fin S} (hab : a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) :
    (schedBatch N S qH slot hslot).kI a < (schedBatch N S qH slot hslot).kI b := by
  set σ := schedBatch N S qH slot hslot
  unfold Sched.kI
  rw [σ.pos_lt_iff (σ.valid_u _ (σ.r_kI a)) (σ.valid_u _ (σ.r_kI b))]
  have h1 : σ.idx (σ.uOf a) = a.1 := idxOf_finRange N a.1
  have h2 : σ.idx (σ.uOf b) = b.1 := idxOf_finRange N b.1
  have h3 : σ.slot (σ.uOf a) ≤ σ.slot (σ.uOf b) := by
    rcases hab with h | ⟨h, -⟩
    · exact hmono (le_of_lt h)
    · show slot a.1 ≤ slot b.1; rw [h]
  have he : ∀ x : Fin N × Fin S, (σ.e x : ℕ) = x.2 + S * x.1 := fun _ => rfl
  rw [h1, h2, he, he]
  have hu : ∀ x : Fin N × Fin S, σ.uOf x = x.1 := fun _ => rfl
  rw [hu, hu] at h3
  rw [hu, hu]
  rcases hab with h | ⟨h, h'⟩
  · have : (a.1 : ℕ) < b.1 := h
    omega
  · have e1 : (a.1 : ℕ) = b.1 := congrArg Fin.val h
    have e2 : (a.2 : ℕ) < b.2 := h'
    rw [h]
    omega

end QRejG

open QRej QRejG

section Full

variable {Mu W C G Z Mk : Type}
  [Fintype Mu] [DecidableEq Mu] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C] [AddCommGroup C] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Fintype Mk]

theorem nonempty_of_dy {P : Att Mk W C Z} (hdy1 : ∑ y, P.dy y = 1) : Nonempty Mk := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hdy1

theorem nonempty_of_init {Un : Type*} {A : Adv Mu W C G Un} (hinit : ‖A.init‖ = 1) :
    Nonempty (Lbl Mu W C G) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h2 : ‖A.init‖ ^ 2 = 0 := by rw [EuclideanSpace.norm_sq_eq]; simp
  rw [hinit] at h2
  norm_num at h2

/-- **`G₀ → G₁` of `thm:qrej`, proved from GHHM21 Thm. 1** (`ghhm_uniform_dist`):
`|G₀ - G₁| ≤ A_all (√((q_H + A_all) ε) + ½ (q_H + A_all) ε)`. Structural hypotheses (all
satisfied by the paper's game, see `LeanGames.QRejGhhm`): every attempt runs during the game
(`hslot`) and in index order (`hmono`); the functionality's step reads `μ` only through
`μIn r` (`hread`), records it for attempt `r` (`hrec`) and leaves the other records alone
(`hkeep`); the adversary's unitaries and final measurement commute with measuring the records
(`hU`, `hV`, `hK`). -/
theorem qrej_G01 {nA : ℕ} (sgn : Fin nA → (Mu → C × Option Z) → Equiv.Perm (Lbl Mu W C G))
    (muOf : Fin nA → G → Mu) (slot : Fin nA → ℕ) (A : Adv Mu W C G (Fin nA))
    (P : Att Mk W C Z) (qH : ℕ) (μIn : Fin nA → G → Mu)
    (hslot : ∀ r, slot r ≤ qH) (hmono : Monotone slot)
    (hread : ∀ r (φ : Mu → C × Option Z) (m : Lbl Mu W C G),
      sgn r φ m = sgn r (fun _ => φ (μIn r m.2.2)) m)
    (hrec : ∀ r (φ : Mu → C × Option Z) (m : Lbl Mu W C G), muOf r (sgn r φ m).2.2 = μIn r m.2.2)
    (hkeep : ∀ r (φ : Mu → C × Option Z) (m : Lbl Mu W C G) r', r' ≠ r →
      muOf r' (sgn r φ m).2.2 = muOf r' m.2.2)
    (hU : ∀ n (R : (Fin nA → Mu) → Bool) (v : Sp Mu W C G),
      A.U n (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) (A.U n v))
    (hV : ∀ r (R : (Fin nA → Mu) → Bool) (v : Sp Mu W C G),
      A.V r (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) (A.V r v))
    (hK : ∀ (R : (Fin nA → Mu) → Bool) (v : Sp Mu W C G),
      A.K.starProjection (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) (A.K.starProjection v))
    (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε) :
    |accG0 (rejIface sgn muOf slot) A (rejLogic nA) P qH -
        accG1 (rejIface sgn muOf slot) A (rejLogic nA) P qH| ≤
      (nA : ℝ) * (Real.sqrt (((qH + nA : ℕ) : ℝ) * ε) + ((qH + nA : ℕ) : ℝ) * ε / 2) := by
  classical
  haveI : Inhabited Mk := ⟨Classical.choice (nonempty_of_dy hdy1)⟩
  obtain ⟨ℓ0⟩ := nonempty_of_init hinit
  haveI : Inhabited Mu := ⟨ℓ0.1.1⟩
  haveI : Inhabited W := ⟨ℓ0.1.2⟩
  set σ := schedRej nA qH slot hslot
  have hprio : (rejIface sgn muOf slot).prio.Pairwise (fun i j => σ.kI j < σ.kI i) := by
    show (List.finRange nA).reverse.Pairwise _
    rw [List.pairwise_reverse]
    exact (List.pairwise_lt_finRange nA).imp fun hab => schedRej_kI_lt hslot hmono hab
  have h := hop_G01 (rejIface sgn muOf slot) A (rejLogic nA) P σ μIn rfl rfl (fun _ => rfl) hprio
    (fun i => by show i ∈ (List.finRange nA).reverse; simp)
    (fun u d d' hd => by
      have := hd u rfl
      simp only [rejLogic, this])
    hread (fun u φ m j hj => by
      have hj' : j = u := hj
      subst hj'; exact hrec j φ m)
    (fun u φ m j hj => hkeep u φ m j hj) hU hV hK hinit hdy hdy1 hent
  simpa [σ, schedRej] using h

/-- **`cor:qbatch`, hop `G₀ → G₁`**: the same bound with `A_all = N S`, under the same structural
hypotheses (batch `k` records `μ` for its attempts `(k, s)`). -/
theorem qbatch_G01 {N S : ℕ}
    (sgn : Fin N → (Mu → (Fin S → C) × Option (Fin S × Z)) → Equiv.Perm (Lbl Mu W C G))
    (muOf : Fin N → G → Mu) (slot : Fin N → ℕ) (A : Adv Mu W C G (Fin N))
    (P : Att Mk W C Z) (qH : ℕ) (μIn : Fin N → G → Mu)
    (hslot : ∀ k, slot k ≤ qH) (hmono : Monotone slot)
    (hread : ∀ k (φ : Mu → (Fin S → C) × Option (Fin S × Z)) (m : Lbl Mu W C G),
      sgn k φ m = sgn k (fun _ => φ (μIn k m.2.2)) m)
    (hrec : ∀ k (φ : Mu → (Fin S → C) × Option (Fin S × Z)) (m : Lbl Mu W C G),
      muOf k (sgn k φ m).2.2 = μIn k m.2.2)
    (hkeep : ∀ k (φ : Mu → (Fin S → C) × Option (Fin S × Z)) (m : Lbl Mu W C G) k', k' ≠ k →
      muOf k' (sgn k φ m).2.2 = muOf k' m.2.2)
    (hU : ∀ n (R : (Fin N × Fin S → Mu) → Bool) (v : Sp Mu W C G),
      A.U n (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) (A.U n v))
    (hV : ∀ k (R : (Fin N × Fin S → Mu) → Bool) (v : Sp Mu W C G),
      A.V k (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) (A.V k v))
    (hK : ∀ (R : (Fin N × Fin S → Mu) → Bool) (v : Sp Mu W C G),
      A.K.starProjection (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) (A.K.starProjection v))
    (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε) :
    |accG0 (batchIface sgn muOf slot) A (batchLogic N S) P qH -
        accG1 (batchIface sgn muOf slot) A (batchLogic N S) P qH| ≤
      ((N * S : ℕ) : ℝ) * (Real.sqrt (((qH + N * S : ℕ) : ℝ) * ε) +
        ((qH + N * S : ℕ) : ℝ) * ε / 2) := by
  classical
  haveI : Inhabited Mk := ⟨Classical.choice (nonempty_of_dy hdy1)⟩
  obtain ⟨ℓ0⟩ := nonempty_of_init hinit
  haveI : Inhabited Mu := ⟨ℓ0.1.1⟩
  haveI : Inhabited W := ⟨ℓ0.1.2⟩
  set σ := schedBatch N S qH slot hslot
  have hprio : (batchIface sgn muOf slot).prio.Pairwise (fun i j => σ.kI j < σ.kI i) := by
    show ((List.finRange N).reverse.flatMap fun k => (List.finRange S).reverse.map fun s => (k, s)).Pairwise _
    rw [List.pairwise_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · rw [List.pairwise_map, List.pairwise_reverse]
      refine (List.pairwise_lt_finRange S).imp fun {a b} hab => ?_
      exact schedBatch_kI_lt (a := (k, a)) (b := (k, b)) hslot hmono (Or.inr ⟨rfl, hab⟩)
    · rw [List.pairwise_reverse]
      refine (List.pairwise_lt_finRange N).imp fun {a b} hab => ?_
      intro x hx y hy
      simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hx hy
      obtain ⟨s1, rfl⟩ := hx
      obtain ⟨s2, rfl⟩ := hy
      exact schedBatch_kI_lt hslot hmono (Or.inl hab)
  have h := hop_G01 (batchIface sgn muOf slot) A (batchLogic N S) P σ μIn rfl rfl (fun _ => rfl)
    hprio
    (fun i => by
      show i ∈ (List.finRange N).reverse.flatMap fun k => (List.finRange S).reverse.map fun s => (k, s)
      simp)
    (fun u d d' hd => by
      have hd' : ∀ s, d (u, s) = d' (u, s) := fun s => hd (u, s) rfl
      simp only [batchLogic, firstAcc, hd'])
    hread (fun u φ m j hj => by
      have hj' : j.1 = u := hj
      subst hj'; exact hrec j.1 φ m)
    (fun u φ m j hj => hkeep u φ m j.1 hj) hU hV hK hinit hdy hdy1 hent
  simpa [σ, schedBatch] using h

/-- **`thm:qrej` without `hrepro`**: the paper's bound
`A_all (√((q_H + A_all) ε) + ½ (q_H + A_all) ε) + 2 q_H √(A_all ε / p₀)`, the hop `G₀ → G₁`
now proved (`qrej_G01`) under its structural hypotheses. -/
theorem qrej_bound_full {nA : ℕ}
    (sgn : Fin nA → (Mu → C × Option Z) → Equiv.Perm (Lbl Mu W C G))
    (muOf : Fin nA → G → Mu) (slot : Fin nA → ℕ) (A : Adv Mu W C G (Fin nA))
    (P : Att Mk W C Z) (S : SimAtt W C Z) (qH : ℕ) (μIn : Fin nA → G → Mu)
    (hslot : ∀ r, slot r ≤ qH) (hmono : Monotone slot)
    (hread : ∀ r (φ : Mu → C × Option Z) (m : Lbl Mu W C G),
      sgn r φ m = sgn r (fun _ => φ (μIn r m.2.2)) m)
    (hrec : ∀ r (φ : Mu → C × Option Z) (m : Lbl Mu W C G), muOf r (sgn r φ m).2.2 = μIn r m.2.2)
    (hkeep : ∀ r (φ : Mu → C × Option Z) (m : Lbl Mu W C G) r', r' ≠ r →
      muOf r' (sgn r φ m).2.2 = muOf r' m.2.2)
    (hU : ∀ n (R : (Fin nA → Mu) → Bool) (v : Sp Mu W C G),
      A.U n (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) (A.U n v))
    (hV : ∀ r (R : (Fin nA → Mu) → Bool) (v : Sp Mu W C G),
      A.V r (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) (A.V r v))
    (hK : ∀ (R : (Fin nA → Mu) → Bool) (v : Sp Mu W C G),
      A.K.starProjection (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j ℓ.2.2) = true) (A.K.starProjection v))
    (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε p₀ : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ ∑ y with (P.respond y c).1 = false, P.dy y) (hp₀pos : 0 < p₀)
    (hshift : ∀ c o, ∑ y with P.realOut y c = o, P.dy y =
      ∑ o' with o'.map (fun z => (z, S.simPoint z c)) = o, S.sa c o') :
    |accG0 (rejIface sgn muOf slot) A (rejLogic nA) P qH -
        accG3 (rejIface sgn muOf slot) A (rejLogic nA) S qH| ≤
      (nA : ℝ) * (Real.sqrt (((qH + nA : ℕ) : ℝ) * ε) + ((qH + nA : ℕ) : ℝ) * ε / 2) +
        2 * qH * Real.sqrt (nA * ε / p₀) :=
  qrej_bound sgn muOf slot A P S qH hinit hdy hdy1 hent hp₀ hp₀pos hshift
    (qrej_G01 sgn muOf slot A P qH μIn hslot hmono hread hrec hkeep hU hV hK hinit hdy hdy1 hent)

/-- **`cor:qbatch` without `hrepro`**. -/
theorem qbatch_bound_full {N S : ℕ}
    (sgn : Fin N → (Mu → (Fin S → C) × Option (Fin S × Z)) → Equiv.Perm (Lbl Mu W C G))
    (muOf : Fin N → G → Mu) (slot : Fin N → ℕ) (A : Adv Mu W C G (Fin N))
    (P : Att Mk W C Z) (Sm : SimAtt W C Z) (qH : ℕ) (μIn : Fin N → G → Mu)
    (hslot : ∀ k, slot k ≤ qH) (hmono : Monotone slot)
    (hread : ∀ k (φ : Mu → (Fin S → C) × Option (Fin S × Z)) (m : Lbl Mu W C G),
      sgn k φ m = sgn k (fun _ => φ (μIn k m.2.2)) m)
    (hrec : ∀ k (φ : Mu → (Fin S → C) × Option (Fin S × Z)) (m : Lbl Mu W C G),
      muOf k (sgn k φ m).2.2 = μIn k m.2.2)
    (hkeep : ∀ k (φ : Mu → (Fin S → C) × Option (Fin S × Z)) (m : Lbl Mu W C G) k', k' ≠ k →
      muOf k' (sgn k φ m).2.2 = muOf k' m.2.2)
    (hU : ∀ n (R : (Fin N × Fin S → Mu) → Bool) (v : Sp Mu W C G),
      A.U n (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) (A.U n v))
    (hV : ∀ k (R : (Fin N × Fin S → Mu) → Bool) (v : Sp Mu W C G),
      A.V k (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) (A.V k v))
    (hK : ∀ (R : (Fin N × Fin S → Mu) → Bool) (v : Sp Mu W C G),
      A.K.starProjection (mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) v) =
        mask (fun ℓ : Lbl Mu W C G => R (fun j => muOf j.1 ℓ.2.2) = true) (A.K.starProjection v))
    (hinit : ‖A.init‖ = 1) (hdy : ∀ y, 0 ≤ P.dy y) (hdy1 : ∑ y, P.dy y = 1)
    {ε p₀ : ℝ} (hent : ∀ w, ∑ y with P.wOf y = w, P.dy y ≤ ε)
    (hp₀ : ∀ c, p₀ ≤ ∑ y with (P.respond y c).1 = false, P.dy y) (hp₀pos : 0 < p₀)
    (hshift : ∀ c o, ∑ y with P.realOut y c = o, P.dy y =
      ∑ o' with o'.map (fun z => (z, Sm.simPoint z c)) = o, Sm.sa c o') :
    |accG0 (batchIface sgn muOf slot) A (batchLogic N S) P qH -
        accG3 (batchIface sgn muOf slot) A (batchLogic N S) Sm qH| ≤
      ((N * S : ℕ) : ℝ) * (Real.sqrt (((qH + N * S : ℕ) : ℝ) * ε) +
        ((qH + N * S : ℕ) : ℝ) * ε / 2) +
        2 * qH * Real.sqrt (((N * S : ℕ) : ℝ) * ε / p₀) :=
  qbatch_bound sgn muOf slot A P Sm qH hinit hdy hdy1 hent hp₀ hp₀pos hshift
    (qbatch_G01 sgn muOf slot A P qH μIn hslot hmono hread hrec hkeep hU hV hK hinit hdy hdy1 hent)

end Full

end QROM
