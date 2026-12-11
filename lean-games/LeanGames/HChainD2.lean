import LeanGames.HChainD

/-!
# `thm:hidden(b)`, hop `Pr[bad] ≤ Σ_v Adv_v^{EUF-CMA}`

Keys are drawn as a vector `K ← KG`; `hKG v` says that `v`'s key pair is drawn by `kg` independently
of the others (resampling `v`'s coordinate from `kg` leaves `KG`'s distribution unchanged), which
holds when the validators generate their keys independently.
-/

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.HChain

variable {U S C M X PK SK : Type} [DecidableEq U] [DecidableEq S] [DecidableEq C] [DecidableEq M]
  [SampleableType C] [Inhabited C] [Inhabited S]

variable (kg : ProbComp (PK × SK)) (KG : ProbComp (U → PK × SK)) (sgn : SK → M → ProbComp S)
  (vf : PK → M → S → Bool) (mstar : M) (k₀ : ℕ) (certX : C → ProbComp X)
  (lay : Bool → ℕ → Option U) {Ta : Type} (A₁ : (U → PK) → OracleComp (aspec U S C M) Ta)
  (A₂ : Ta → X → OracleComp (aspec U S C M) Bool)

/-- `G₁` with key vector `K` and hidden bit `β`. -/
def G1K (K : U → PK × SK) (β : Bool) : ProbComp (Bool × St U S C) :=
  G1 (sgK sgn K) mstar k₀ certX (lay β) (A₁ (pkOf K)) A₂

/-- **The reduction `𝓑_v`.** Given `v`'s public key and a signing oracle for it, it draws `β` and
the other keys, runs `G₁` (no vote needed) with `v`'s signing answered by its oracle, and outputs
the first valid vote of `v` on `(h, B)` among the adversary's hash queries. -/
def redB (v : U) (pk : PK) : OracleComp (espec M S) (M × S) := do
  let β ← liftComp ($ᵗ Bool) (espec M S)
  let K ← liftComp KG (espec M S)
  let z ← (simulateQ (bImpl sgn mstar v (Function.update K v (pk, (K v).2)))
    (A₁ (pkOf (Function.update K v (pk, (K v).2))))).run St.init
  let w ← liftComp (certify (lay β) k₀ unifLeaf realNode certX z.2) (espec M S)
  let r ← (simulateQ (bImpl sgn mstar v (Function.update K v (pk, (K v).2)))
    (A₂ z.1 w.1)).run w.2
  pure (mstar, findVote vf mstar pk v r.2.log)

lemma redB_run (v : U) (pk : PK) (sk : SK) :
    (simulateQ (eImpl sgn sk) (redB KG sgn vf mstar k₀ certX lay A₁ A₂ v pk)).run [] = (do
      let β ← $ᵗ Bool
      let K ← KG
      let z ← (simulateQ (composeSt (bImpl sgn mstar v (Function.update K v (pk, (K v).2)))
        (eImpl sgn sk)) (A₁ (pkOf (Function.update K v (pk, (K v).2))))).run (St.init, [])
      let w ← certify (lay β) k₀ unifLeaf realNode certX z.2.1
      let r ← (simulateQ (composeSt (bImpl sgn mstar v (Function.update K v (pk, (K v).2)))
        (eImpl sgn sk)) (A₂ z.1 w.1)).run (w.2, z.2.2)
      pure ((mstar, findVote vf mstar pk v r.2.1.log), r.2.2)) := by
  simp only [redB, simulateQ_bind, StateT.run_bind, eImpl_liftComp, run_simulateQ_compose,
    simulateQ_pure, StateT.run_pure, bind_map_left]

/-- `G₁` with `β` uniform and the keys from `KG`, returning the keys too. -/
def G1run : ProbComp ((U → PK × SK) × (Bool × St U S C)) :=
  ($ᵗ Bool) >>= fun β => KG >>= fun K =>
    G1K sgn mstar k₀ certX lay A₁ A₂ K β >>= fun r => pure (K, r)

/-- The reduction's run after `β` and the keys: `G₁`'s final state and the signing log. -/
def redW (v : U) (k : PK × SK) (K : U → PK × SK) (β : Bool) : ProbComp (St U S C × List M) := do
  let z ← (simulateQ (composeSt (bImpl sgn mstar v (Function.update K v (k.1, (K v).2)))
    (eImpl sgn k.2)) (A₁ (pkOf (Function.update K v (k.1, (K v).2))))).run (St.init, [])
  let w ← certify (lay β) k₀ unifLeaf realNode certX z.2.1
  let r ← (simulateQ (composeSt (bImpl sgn mstar v (Function.update K v (k.1, (K v).2)))
    (eImpl sgn k.2)) (A₂ z.1 w.1)).run (w.2, z.2.2)
  pure r.2

lemma redB_run' (v : U) (k : PK × SK) :
    (simulateQ (eImpl sgn k.2) (redB KG sgn vf mstar k₀ certX lay A₁ A₂ v k.1)).run [] = (do
      let β ← $ᵗ Bool
      let K ← KG
      let p ← redW sgn mstar k₀ certX lay A₁ A₂ v k K β
      pure ((mstar, findVote vf mstar k.1 v p.1.log), p.2)) := by
  rw [redB_run]
  simp only [redW, bind_assoc, pure_bind]

/-- The reduction's run, read without its signing log, is `G₁`'s run with `v`'s key the
challenger's. -/
lemma redW_fst (v : U) (k : PK × SK) (K : U → PK × SK) (β : Bool) :
    Prod.fst <$> redW sgn mstar k₀ certX lay A₁ A₂ v k K β =
      Prod.snd <$> G1K sgn mstar k₀ certX lay A₁ A₂ (Function.update K v k) β := by
  have hpk : pkOf (Function.update K v (k.1, (K v).2)) = pkOf (Function.update K v k) := by
    funext u; by_cases hu : u = v
    · subst hu; simp [pkOf]
    · simp [pkOf, Function.update_of_ne hu]
  have hA₂ : ∀ (z : Ta × (St U S C × List M)) (w : X × St U S C),
      (fun r => r.2.1) <$> (simulateQ (composeSt (bImpl sgn mstar v
          (Function.update K v (k.1, (K v).2))) (eImpl sgn k.2)) (A₂ z.1 w.1)).run (w.2, z.2.2) =
        Prod.snd <$> (simulateQ (cImpl (sgK sgn (Function.update K v k)) mstar)
          (A₂ z.1 w.1)).run w.2 := by
    intro z w
    rw [← composeSt_proj sgn mstar v K k.1 k.2 (A₂ z.1 w.1) (w.2, z.2.2), Functor.map_map]
    rfl
  simp only [redW, G1K, G1, runG, map_bind, map_pure]
  simp only [← bind_pure_comp] at hA₂
  simp only [hA₂]
  rw [← hpk, ← composeSt_proj sgn mstar v K k.1 k.2 _ (St.init, []), bind_map_left]
  refine bind_congr fun a => bind_congr fun b => ?_
  simp [Prod.map, bind_pure_comp]

/-- The reduction never asks for the vote message. -/
lemma redW_log (v : U) (k : PK × SK) (K : U → PK × SK) (β : Bool) :
    ∀ p ∈ support (redW sgn mstar k₀ certX lay A₁ A₂ v k K β), mstar ∉ p.2 := by
  intro p hp
  simp only [redW, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨z, hz, w, _, r, hr, rfl⟩ := hp
  exact bImpl_log sgn mstar v _ k.2 _ (w.2, z.2.2)
    (bImpl_log sgn mstar v _ k.2 _ (St.init, []) (by simp) z hz) r hr

/-- **One validator.** A logged valid vote of `v` in `G₁` is a forgery by `𝓑_v`. -/
lemma badV_le_eufAdv (v : U)
    (hKG : (do let kv ← kg; let K ← KG; pure (Function.update K v kv)) =ᵈ KG) :
    Pr{let w ← G1run KG sgn mstar k₀ certX lay A₁ A₂}[badV vf mstar (w.1 v).1 v w.2.2.log] ≤
      eufAdv kg sgn vf (redB KG sgn vf mstar k₀ certX lay A₁ A₂ v) := by
  classical
  -- `v`'s key drawn by `kg`, independently, and drawn first
  have hswap : G1run KG sgn mstar k₀ certX lay A₁ A₂ =ᵈ
      (kg >>= fun k => ($ᵗ Bool) >>= fun β => KG >>= fun K =>
        G1K sgn mstar k₀ certX lay A₁ A₂ (Function.update K v k) β >>= fun r =>
          pure (Function.update K v k, r)) := by
    unfold G1run
    refine (EvalDistEq.bind EvalDistEq.rfl fun β => EvalDistEq.bind hKG.symm
      fun K => EvalDistEq.rfl).trans ?_
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.bind_bind_swap _ _ _
  rw [hswap.prEvent_eq]
  simp only [eufAdv, eufExp]
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun k => mul_le_mul' le_rfl ?_
  rw [redB_run', bind_assoc, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun β => mul_le_mul' le_rfl ?_
  simp only [bind_assoc]
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun K => mul_le_mul' le_rfl ?_
  simp only [pure_bind]
  rw [LeanGames.Rej.prEvent_bind_pure']
  simp only [Function.update_self]
  calc Pr{let r ← G1K sgn mstar k₀ certX lay A₁ A₂ (Function.update K v k) β}[
          badV vf mstar k.1 v r.2.log]
      = Pr{let p ← redW sgn mstar k₀ certX lay A₁ A₂ v k K β}[badV vf mstar k.1 v p.1.log] := by
        have := congrArg (fun mx => Pr{let s ← mx}[badV vf mstar k.1 v (s : St U S C).log])
          (redW_fst sgn mstar k₀ certX lay A₁ A₂ v k K β)
        simp only [prEvent_map] at this
        exact this.symm
    _ ≤ _ := by
        rw [LeanGames.Rej.prEvent_bind_pure']
        refine prEvent_mono_of_support _ _ _ fun p hp hb => ?_
        have h1 := findVote_valid vf mstar k.1 v p.1.log hb
        have h2 := redW_log sgn mstar k₀ certX lay A₁ A₂ v k K β p hp
        simp [h1, h2]

/-- **`bad` is a forgery** (`thm:hidden(b)`, proof: "For `bad`, a reduction `𝓑_v` for each
`v ∈ Q₀ ∪ Q₁` runs `G₁`, which needs no vote at all. ... That vote is a forgery, because `𝓑_v`
never asked `v`'s signing oracle for any vote on `(h, B)`.")

With `β` uniform and the keys drawn by `KG`, the probability that the adversary's hash queries in
`G₁` contain a valid vote on `(h, B)` by a validator of `QQ = Q₀ ∪ Q₁` is at most
`Σ_{v ∈ QQ} Adv^{EUF-CMA}(𝓑_v)`.

Differences from the paper:
* `Adv^{EUF-CMA}` is `eufAdv` (`eufExp`): our own EUF-CMA experiment, shaped as VCV-io's
  `SignatureAlg.unforgeableExperiment` (key pair from `kg`, coins and a logged signing oracle,
  win = valid signature on an unlogged message), with deterministic verification `vf`;
* independent keys: `hKG v` (resampling `v`'s key from `kg` leaves `KG` unchanged); `𝓑_v` draws
  `β` and all keys but `v`'s itself;
* the adversary's signing oracle refuses the vote message `mstar` for every validator;
* fixed quorums (`lay β` the layout of `Q_β`), one certificate between two adversary phases. -/
theorem hop_bad_le (QQ : Finset U)
    (hKG : ∀ v, (do let kv ← kg; let K ← KG; pure (Function.update K v kv)) =ᵈ KG) :
    Pr{let w ← G1run KG sgn mstar k₀ certX lay A₁ A₂}[
        ∃ x ∈ w.2.2.log, badPt QQ (okK vf mstar w.1) x = true] ≤
      ∑ v ∈ QQ, eufAdv kg sgn vf (redB KG sgn vf mstar k₀ certX lay A₁ A₂ v) := by
  classical
  calc _ ≤ Pr{let w ← G1run KG sgn mstar k₀ certX lay A₁ A₂}[
            ∃ v ∈ QQ.toList, badV vf mstar (w.1 v).1 v w.2.2.log] := by
        refine prEvent_mono _ _ _ fun w hw => ?_
        obtain ⟨x, hx, hb⟩ := hw
        rcases x with ⟨i, _ | ⟨v, σ⟩⟩ | ⟨a, b⟩
        · simp [badPt] at hb
        · simp only [badPt, Bool.and_eq_true, decide_eq_true_eq, okK] at hb
          exact ⟨v, Finset.mem_toList.2 hb.1, _, hx, i, σ, rfl, hb.2⟩
        · simp [badPt] at hb
    _ ≤ (QQ.toList.map fun v => Pr{let w ← G1run KG sgn mstar k₀ certX lay A₁ A₂}[
            badV vf mstar (w.1 v).1 v w.2.2.log]).sum :=
        prEvent_exists_list_le _ _
          (fun v (w : (U → PK × SK) × (Bool × St U S C)) => badV vf mstar (w.1 v).1 v w.2.2.log)
    _ ≤ (QQ.toList.map fun v => eufAdv kg sgn vf (redB KG sgn vf mstar k₀ certX lay A₁ A₂ v)).sum :=
        List.sum_le_sum fun v _ => badV_le_eufAdv kg KG sgn vf mstar k₀ certX lay A₁ A₂ v (hKG v)
    _ = _ := Finset.sum_map_toList _ _

end LeanGames.HChain
