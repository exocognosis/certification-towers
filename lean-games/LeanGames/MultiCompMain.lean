import LeanGames.MultiCompRoute
import LeanGames.CompMain

/-!
# `thm:comp` with `H₅` on one shared oracle: `H₆` after every key is simulated, and the bound

* `splitImpl j H`, `split_run`: the product of per-key handlers with key `j`'s handler outside (the
  reduction's view: key `j` goes to the challenger, every other key is run by the reduction).
* `forge_wins_all`: in the all-simulated game, a forgery under key `j` has no charged attempt on
  its message under key `j`, and key `j`'s oracle holds the claimed `c̃` at the recomputed point.
* `redBS j`: the `H₆` reduction for key `j` after `hop_H5_shared`: it samples every key, plants
  the challenge public key at `j`, simulates every other key's signer itself with its
  `Sim_batch(A_k, t_k)`, and forwards key `j`'s signer queries to the challenger.
* `hop_H6_shared`: `Pr_{H₅}[forgery under key j] ≤ Adv(redBS j)`.
* `comp_bound_shared`, `comp_bound_shared_adv`: `eq:comp` with `ε_sim` for the total `A_all` and
  `q_H`, launches split among keys adaptively.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace LeanGames.Comp

open LeanGames.Rej LeanGames.Batch LeanGames.MultiBatch

/-! ## Splitting the product at one key -/

section Split
variable {K M W C Z σ : Type} [DecidableEq K] [DecidableEq M] [DecidableEq W] [SampleableType C]
  [DecidableEq C]

/-- The product of per-key handlers with key `j`'s queries forwarded to `cor:batch`'s interface
(and coins too), every other key run by its own handler on the interface's coins. -/
def splitImpl (j : K) (H : K → QueryImpl (bspec M W C Z) (StateT σ ProbComp)) :
    QueryImpl (mspec K M W C Z) (StateT (K → σ) (OracleComp (bspec M W C Z))) := fun t =>
  match t with
  | .coin n => StateT.mk fun s =>
      liftC (Msg := M) (W := W) (C := C) (Z := Z) (do let i ← $ᵗ Fin (n + 1); pure (i, s))
  | .sig k u => StateT.mk fun s =>
      if k = j then (fun a => (a, s)) <$> liftM (OracleSpec.query (spec := bspec M W C Z) u)
      else (fun r => (r.1, Function.update s k r.2)) <$>
        liftC (Msg := M) (W := W) (C := C) (Z := Z) ((H k u).run (s k))

lemma split_step (j : K) (H : K → QueryImpl (bspec M W C Z) (StateT σ ProbComp))
    (hcoin : ∀ k n s, (H k (.coin n)).run s = (do let i ← $ᵗ Fin (n + 1); pure (i, s)))
    (t : MIdx K M W) (p : (K → σ) × σ) :
    Prod.map id (fun p : (K → σ) × σ => Function.update p.1 j p.2) <$>
      (HChain.composeSt (splitImpl j H) (H j) t).run p =
      (prodImpl H t).run (Function.update p.1 j p.2) := by
  obtain ⟨s, r⟩ := p
  rcases t with n | ⟨k, u⟩
  · rw [composeSt_run_gen]
    simp only [splitImpl, StateT.run_mk]
    rw [run_liftC _ (hcoin j)]
    simp [prodImpl, Prod.map]
  · rw [composeSt_run_gen]
    by_cases hk : k = j
    · subst hk
      simp only [splitImpl, StateT.run_mk, ite_true, simulateQ_map, StateT.run_map,
        run_simulateQ_liftM, Functor.map_map, prodImpl, Function.update_self,
        Function.update_idem]
      rfl
    · simp only [splitImpl, StateT.run_mk, hk, ite_false, simulateQ_map, StateT.run_map,
        run_liftC _ (hcoin j), Functor.map_map, prodImpl, Function.update_of_ne hk]
      refine congrArg (· <$> (H k u).run (s k)) (funext fun x => ?_)
      simp only [Prod.map, id]
      rw [Function.update_comm hk]

/-- **Splitting at key `j`.** Running the split product against key `j`'s handler is the product,
key `j`'s final state being the outside handler's. -/
theorem split_run (j : K) (H : K → QueryImpl (bspec M W C Z) (StateT σ ProbComp))
    (hcoin : ∀ k n s, (H k (.coin n)).run s = (do let i ← $ᵗ Fin (n + 1); pure (i, s)))
    {α : Type} (X : OracleComp (mspec K M W C Z) α) (s : K → σ) (r : σ) :
    (simulateQ (H j) ((simulateQ (splitImpl j H) X).run' s)).run r =
      (fun z => (z.1, z.2 j)) <$> (simulateQ (prodImpl H) X).run (Function.update s j r) := by
  have hc := HChain.run_simulateQ_compose (splitImpl j H) (H j) X s r
  have hp := map_run_simulateQ_eq_of_query_map_eq (HChain.composeSt (splitImpl j H) (H j))
    (prodImpl H) (fun p : (K → σ) × σ => Function.update p.1 j p.2) (split_step j H hcoin) X (s, r)
  simp only at hp
  rw [← hp, StateT.run'_eq, simulateQ_map, StateT.run_map, hc, Functor.map_map, Functor.map_map]
  congr 1
  funext q
  simp [Prod.map]

end Split

variable {Q : ℕ} {Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig : Type}
  [DecidableEq Msg] [DecidableEq W] [SampleableType C] [DecidableEq C] [Zero Sec] [Add Sec]
  [DecidableEq Sec] [DecidableEq Vld]
  (P : Sys Msg W C Z St AM Tv Sec Vld D₁ V₁ D₂ V₂ Opn Sig)

/-! ## The freshness invariant with every key simulated -/

/-- Every message with a charged attempt under some key's simulator was launched under it. -/
def FreshInvAll (p : CSt Q Msg W C Z Sec Vld × (Fin Q → RState Msg W C (ℕ × Z))) : Prop :=
  ∀ k m, (p.2 k).ctr m ≠ 0 → (k, m) ∈ p.1.log

variable (md : Mode)

lemma compAll_other (keys : Fin Q → Key AM Tv Sec) (t : AQ Q Msg W Sec Vld)
    (ht : ∀ k u, t ≠ .sig k u) (s : CSt Q Msg W C Z Sec Vld)
    (ms : Fin Q → RState Msg W C (ℕ × Z)) :
    (HChain.composeSt (rimplAll P md keys) (msim P keys) t).run (s, ms) =
      (fun x => (x.1, (x.2, ms))) <$> (impl P md keys t).run s := by
  rw [composeSt_run_gen, rimplAll_other P md keys t ht, run_liftCM _ (msim_coin P keys),
    Functor.map_map]

lemma compAll_sig (keys : Fin Q → Key AM Tv Sec) (k : Fin Q) (u : Rej.Idx Msg W)
    (s : CSt Q Msg W C Z Sec Vld) (ms : Fin Q → RState Msg W C (ℕ × Z)) :
    (HChain.composeSt (rimplAll P md keys) (msim P keys) (.sig k u)).run (s, ms) =
      (fun x => (x.1, ({ s with log := logT k u s.log }, Function.update ms k x.2))) <$>
        (simOf P (keys k).1 u).run (ms k) := by
  rw [composeSt_run_gen, rimplAll_sig]
  simp only [simulateQ_map, StateT.run_map, run_simulateQ_liftM, Functor.map_map]
  rw [msim_sig, Functor.map_map]

lemma compAll_inv (keys : Fin Q → Key AM Tv Sec) (t : AQ Q Msg W Sec Vld)
    (p : CSt Q Msg W C Z Sec Vld × (Fin Q → RState Msg W C (ℕ × Z))) (h : FreshInvAll p)
    (y) (hy : y ∈ support ((HChain.composeSt (rimplAll P md keys) (msim P keys) t).run p)) :
    FreshInvAll y.2 := by
  obtain ⟨s, ms⟩ := p
  by_cases hsig : ∃ k u, t = .sig k u
  · obtain ⟨k, u, rfl⟩ := hsig
    rw [compAll_sig] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    intro k' m hm
    by_cases hk : k' = k
    · subst hk
      simp only [Function.update_self] at hm
      rcases sim_ctr P (keys k').1 u (ms k') x hx m hm with h' | h'
      · exact logT_sub k' u s.log _ (h k' m h')
      · subst h'; simp [logT]
    · simp only [Function.update_of_ne hk] at hm
      exact logT_sub k u s.log _ (h k' m hm)
  · rw [compAll_other P md keys t fun k u h => hsig ⟨k, u, h⟩] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact fun k m hm => impl_log P md keys t s x hx _ (h k m hm)

/-- **A forgery under key `j` wins on key `j`'s simulator state (`thm:comp`, `H₆`), every key
simulated.** On every run of the composition adversary against every key's `Sim_batch` on the
shared oracle, a forgery claimed under key `j` is on a message with no charged attempt under key
`j`, and key `j`'s part of the oracle holds the claimed `c̃` at the recomputed point.

Differences from the paper: as `forge_wins`. -/
theorem forge_wins_all (j : Fin Q) (keys : Fin Q → Key AM Tv Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    ∀ y ∈ support ((simulateQ (msim P keys) (wrapAll P md keys adv)).run mInit),
      y.1.2.2.2 = true → y.1.1 = j →
        (y.2 j).ctr y.1.2.1 = 0 ∧
        (y.2 j).cache y.1.2.1 (P.verPt (keys j).1 y.1.2.1 y.1.2.2.1).1 =
          some (P.verPt (keys j).1 y.1.2.1 y.1.2.2.1).2 := by
  intro y hy hf hj
  unfold wrapAll at hy
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, HChain.run_simulateQ_compose] at hy
  simp only [Functor.map_map, support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  unfold advF at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have hinv := simulateQ_run_preserves_inv_of_query
    (HChain.composeSt (rimplAll P md keys) (msim P keys)) FreshInvAll
    (fun t p hp y hy => compAll_inv P md keys t p hp y hy) adv
    (CSt.init, mInit) (fun k m hm => absurd rfl hm) w hw
  obtain ⟨x, ⟨s, ms⟩⟩ := w
  simp only [aq] at hz
  obtain ⟨p1, hp1, p2, hp2, hz⟩ := hz
  rw [run_simulateQ_liftM] at hp1 hp2
  obtain ⟨p3, hp3, hz⟩ := (mem_support_run_query_bind _
    (AQ.sig x.1 (.hash x.2.1 (P.verPt p1.1 x.2.1 x.2.2).1)) _ _ _).1 hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  dsimp only at hj hf ⊢
  subst hj
  rw [compAll_other P md keys _ (fun k u h => by cases h), impl_pub] at hp1
  simp only [map_pure, support_pure, Set.mem_singleton_iff] at hp1
  subst hp1
  rw [compAll_other P md keys _ (fun k u h => by cases h), impl_fresh] at hp2
  simp only [map_pure, support_pure, Set.mem_singleton_iff] at hp2
  subst hp2
  rw [compAll_sig] at hp3
  simp only [support_map, Set.mem_image] at hp3
  obtain ⟨c, hc, rfl⟩ := hp3
  simp only [simOf, bsimImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hc
  obtain ⟨c', -, rfl⟩ := hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  simp only [Function.update_self]
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hf.1 (hinv _ _ h)
  · simp [upd, hf.2]

/-! ## The reduction -/

/-- **The composition adversary does not use any secret** in `H₄'` once every signer is
outside: shares of `0`, the ideal check and no ghost. -/
theorem wrapAll_secret (j : Fin Q) (keys : Fin Q → Key AM Tv Sec) (s' : Sec)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    wrapAll P (mH 5) (Function.update keys j ((keys j).1, s')) adv = wrapAll P (mH 5) keys adv := by
  unfold wrapAll
  congr 2
  funext t
  by_cases ht : ∃ k u, t = .sig k u
  · obtain ⟨k, u, rfl⟩ := ht
    rfl
  · have ht' : ∀ k u, t ≠ .sig k u := fun k u h => ht ⟨k, u, h⟩
    have e := impl5_secret P j (Function.update keys j ((keys j).1, s')) keys
      (fun k => by by_cases hk : k = j <;> simp [hk])
      (fun k hk => by simp [Function.update_of_ne hk]) t (fun u => ht' j u)
    cases t with
    | sig k u => exact absurd rfl (ht' k u)
    | _ => simp only [rimplAll, e]

/-- The simulators read the public keys only. -/
lemma msim_congr (keys keys' : Fin Q → Key AM Tv Sec) (h : ∀ k, (keys k).1 = (keys' k).1) :
    msim P keys = msim P keys' := by
  unfold msim
  simp only [h]

/-- **The `H₆` reduction for key `j` after `hop_H5_shared`.** It samples every key itself, plants
the challenge public key at `j` with a dummy secret `0` (never used), runs the composition
adversary `wrapAll` with every key `k ≠ j` signed by `Sim_batch(A_k, t_k)` on its own part of the
oracle and key `j`'s signer and oracle queries forwarded to the challenger, and outputs the
forgery.

Differences from the paper: the reduction guesses no key (the guess is the sum over `j` in
`comp_bound_shared`); it signs with the other keys by their simulators (the paper: "signs with
the other keys itself"), as the game it must reproduce is `H₅`, where every key is simulated. -/
def redBS (j : Fin Q)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    (pk : AM × Tv) : OracleComp (bspec Msg W C Z) (Msg × Sig) := do
  let f ← liftC (sampleFun (kgen P) Q)
  let out ← (simulateQ (splitImpl j (fun k => simOf P (Function.update f j (pk, 0) k).1))
    (wrapAll P (mH 5) (Function.update f j (pk, 0)) adv)).run' mInit
  pure (out.2.1, out.2.2.1)

/-- **`H₆` (ML-DSA), `thm:comp`, after the shared-oracle `H₅`, for key `j`.** In `H₅` (every key
simulated on the shared oracle), a forgery claimed under key `j` is a win of `redBS j` in `simEuf`:
`Pr_{H₅}[forgery under key j] ≤ Adv(redBS j)`.

No hypothesis: the planting (`sampleFun_plant`), the split at key `j` (`split_run`), the absence
of secrets (`wrapAll_secret`) and the forgery's win on key `j`'s state (`forge_wins_all`) are
proved.

Differences from the paper: as `hop_H6` (`Adv_ML-DSA` is the advantage in `simEuf`; verification
is a table lookup; the guess over keys is the sum over `j`). -/
theorem hop_H6_shared (j : Fin Q)
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig)) :
    Pr{let z ← G5simAll P adv}[forged z ∧ z.1 = j] ≤
      Pr{let b ← simEuf P (redBS P j adv)}[b = true] := by
  have hplant : G5simAll P adv =ᵈ (do
      let key ← kgen P
      let f ← sampleFun (kgen P) Q
      (simulateQ (msim P (Function.update f j key))
        (wrapAll P (mH 5) (Function.update f j key) adv)).run' mInit) := by
    have h := EvalDistEq.bind_left (sampleFun_plant (kgen P) Q j) fun keys =>
      (simulateQ (msim P keys) (wrapAll P (mH 5) keys adv)).run' mInit
    simp only [bind_assoc, pure_bind] at h
    exact h.symm
  rw [hplant.prEvent_eq]
  unfold simEuf
  refine prEvent_bind_mono _ _ _ _ _ fun key => ?_
  have hR : (simulateQ (simOf P key.1) (redBS P j adv key.1)).run rInit =
      sampleFun (kgen P) Q >>= fun f =>
        (simulateQ (simOf P key.1)
          ((simulateQ (splitImpl j (fun k => simOf P (Function.update f j (key.1, 0) k).1))
            (wrapAll P (mH 5) (Function.update f j (key.1, 0)) adv)).run' mInit)).run rInit
          >>= fun y => pure ((y.1.2.1, y.1.2.2.1), y.2) := by
    unfold redBS
    simp only [simulateQ_bind, StateT.run_bind, run_liftC _ (simOf_coin P key.1), bind_map_left,
      simulateQ_pure, StateT.run_pure]
  rw [hR]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_mono _ _ _ _ _ fun f => ?_
  have hpk : ∀ k, (Function.update f j ((key.1, (0 : Sec)) : Key AM Tv Sec) k).1 =
      (Function.update f j key k).1 := fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  have hj : simOf P key.1 = simOf P (Function.update f j ((key.1, (0 : Sec)) : Key AM Tv Sec) j).1 := by
    simp
  have hs := split_run j (fun k => simOf P (Function.update f j ((key.1, (0 : Sec)) :
      Key AM Tv Sec) k).1) (fun k n s => simOf_coin P _ n s)
    (wrapAll P (mH 5) (Function.update f j (key.1, 0)) adv) mInit rInit
  have hm : Function.update (mInit (K := Fin Q) (M := Msg) (W := W) (C := C) (Z := Z)) j rInit =
      mInit := Function.update_eq_self _ _
  rw [hm] at hs
  have hprod : prodImpl (fun k => simOf P (Function.update f j ((key.1, (0 : Sec)) :
      Key AM Tv Sec) k).1) = msim P (Function.update f j key) :=
    msim_congr P _ _ hpk
  have hw := wrapAll_secret P j (Function.update f j key) 0 adv
  simp only [Function.update_idem, Function.update_self] at hw
  rw [← hj] at hs
  rw [hs, hprod, hw, LeanGames.Rej.prEvent_bind_pure', StateT.run'_eq, prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun y hy hf => ?_
  have hk : (Function.update f j key j).1 = key.1 := by simp
  have := forge_wins_all P (mH 5) j (Function.update f j key) adv y hy hf.1 hf.2
  rw [hk] at this
  simp [this.1, this.2]

/-! ## The composition bound -/

/-- **`thm:comp`, `eq:comp`, with `H₅` on one shared oracle.** In the abstract composition model
(`CompModel`), every adversary making at most `q_H` hash queries and `A_all` launches in total
over all keys, split among the keys adaptively, forges with probability at most
`L_T P_leak + L_C p_comm + Q_K Adv_MSIS(msisBg) + ε_sim + Σ_j Adv_simEuf(redBS j)` with
`ε_sim = 6 (S A_all)(q_H + 1 + S A_all) ε`.

Named hypotheses, each standing for a paper result not proved here: those of `comp_bound`
(`hleak`: `prop:leak`; `hcomm`: `p_comm`; `h₁`, `h₂`: `lem:priv`, `thm:minority`(a); `hhon`,
`hsound`: `prop:keycheck`; `hent`, `hp₀`, `hp3`, `hshift`: `lem:minent`, `thm:rej`).

Differences from the paper: as `comp_bound`, except that `H₅` replaces every key's signer at once
(`hop_H5_shared`, from `MultiBatch.cor_batch_multi_six`), so `ε_sim` is for the total budgets and
no per-key budgets are fixed in advance; `H₆` is then applied per key to the all-simulated game
(`hop_H6_shared`). `A_all` counts launch queries (each `S` attempts, refused ones included), not
`κ_max Q_S`; the oracle is on `((k, m), w)` (domain separation by the key). -/
theorem comp_bound_shared [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    {Sol : Type} (isSol : AM → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ : ℝ≥0∞) (qH Aall : ℕ)
    (hleak : ∀ ℓ < P.LT, Pr{let z ← gameRun P (mH 0) adv}[ℓ ∈ z.2.b1] ≤ Pleak)
    (hcomm : ∀ c < P.LC, Pr{let z ← gameRun P (mH 1) adv}[c ∈ z.2.b2] ≤ pcomm)
    (h₁ : PerfPriv P.deal₁ P.auth₁ P.see₁) (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hhon : ∀ A s, s ∈ support P.SD → P.kcheck A s 0 = true)
    (hsound : ∀ A s Δ, s ∈ support P.SD → P.kcheck A s Δ = true → Δ ≠ 0 → isSol A (sol Δ) = true)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : adv.IsQueryBoundP AQ.isHashAny qH) (hA : adv.IsQueryBoundP AQ.isLaunchAny Aall) :
    Pr{let z ← game P (mH 0) adv}[forged z] ≤
      P.LT * Pleak + P.LC * pcomm +
        (Q : ℝ≥0∞) * Pr{let b ← msisExp P isSol (msisBg P sol adv)}[b = true] +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ∑ j, Pr{let b ← simEuf P (redBS P j adv)}[b = true] := by
  -- `H₀ → H₄`: the chain
  have hchain : Pr{let z ← game P (mH 0) adv}[forged z] ≤ Pr{let z ← game P (mH 4) adv}[forged z] +
      (tv (game P (mH 0) adv) (game P (mH 1) adv) + tv (game P (mH 1) adv) (game P (mH 2) adv) +
        tv (game P (mH 2) adv) (game P (mH 3) adv) + tv (game P (mH 3) adv) (game P (mH 4) adv)) := by
    have h := prEvent_chain (fun n => game P (mH n) adv) 4 forged
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    exact h
  have h01 := hop_H1 P adv Pleak hleak
  have h12 := hop_H2 P adv pcomm hcomm
  have h23 := tv_eq_zero_of_evalDistEq (hop_H3 P h₁ h₂ adv)
  have h34 := hop_H4 P isSol sol adv hhon hsound
  rw [game_ghost] at hchain h34
  -- `H₄' → H₅` on the shared oracle, then `H₆` per key
  have h5 : Pr{let z ← game P (mH 5) adv}[forged z] ≤
      6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        ∑ j, Pr{let b ← simEuf P (redBS P j adv)}[b = true] := by
    rw [← (G5realAll_eq P adv).prEvent_eq]
    let _ : MeasurableSpace (Fin Q × Msg × Sig × Bool) := ⊤
    refine (prEvent_le_prEvent_add_measureETVDist _ (G5simAll P adv) _ measurable_from_top).trans ?_
    rw [add_comm]
    refine add_le_add (hop_H5_shared P adv hent hp₀ hp3 hshift hq hA) ?_
    rw [← KeyBias.guess_sum (G5simAll P adv) forged Prod.fst]
    exact Finset.sum_le_sum fun j _ => hop_H6_shared P j adv
  refine hchain.trans ?_
  rw [h23, add_zero]
  calc Pr{let z ← game P (mH 5) adv}[forged z] + (tv (game P (mH 0) adv) (game P (mH 1) adv) +
          tv (game P (mH 1) adv) (game P (mH 2) adv) + tv (game P (mH 3) adv) (game P (mH 5) adv))
      ≤ (6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
          ∑ j, Pr{let b ← simEuf P (redBS P j adv)}[b = true]) + (P.LT * Pleak + P.LC * pcomm +
          (Q : ℝ≥0∞) * Pr{let b ← msisExp P isSol (msisBg P sol adv)}[b = true]) :=
        add_le_add h5 (add_le_add (add_le_add h01 h12) h34)
    _ = _ := by ring

/-- **`thm:comp`, `eq:comp`, with `H₅` on one shared oracle, with advantages.** With `Adv_MSIS` and
`Adv_ML-DSA` bounding every adversary of `msisExp` and `simEuf`:
`Pr[forgery] ≤ L_T P_leak + L_C p_comm + Q_K Adv_MSIS + ε_sim + Q_K Adv_ML-DSA`, with
`ε_sim = 6 (S A_all)(q_H + 1 + S A_all) ε` for the adversary's total budgets `A_all`, `q_H` over
all keys, split adaptively.

Hypotheses: as `comp_bound_shared`; `hMSIS`, `hEUF` (definitions of `Adv_MSIS` and `Adv_ML-DSA`
as bounds over all adversaries of the model's games).

Differences from the paper: as `comp_bound_shared`. -/
theorem comp_bound_shared_adv [NeZero Q]
    (adv : OracleComp (aspec Q Msg W C Z AM Tv Sec Vld V₁ V₂ Opn) (Fin Q × Msg × Sig))
    {Sol : Type} (isSol : AM → Sol → Bool) (sol : Sec → Sol)
    (Pleak pcomm ε p₀ AdvMSIS AdvMLDSA : ℝ≥0∞) (qH Aall : ℕ)
    (hleak : ∀ ℓ < P.LT, Pr{let z ← gameRun P (mH 0) adv}[ℓ ∈ z.2.b1] ≤ Pleak)
    (hcomm : ∀ c < P.LC, Pr{let z ← gameRun P (mH 1) adv}[c ∈ z.2.b2] ≤ pcomm)
    (h₁ : PerfPriv P.deal₁ P.auth₁ P.see₁) (h₂ : PerfPriv P.deal₂ P.auth₂ P.see₂)
    (hhon : ∀ A s, s ∈ support P.SD → P.kcheck A s 0 = true)
    (hsound : ∀ A s Δ, s ∈ support P.SD → P.kcheck A s Δ = true → Δ ≠ 0 → isSol A (sol Δ) = true)
    (hent : ∀ key ∈ support (kgen P), ∀ w,
      Pr{let y ← P.commit key.1 key.2}[P.wOf key.1 key.2 y = w] ≤ ε)
    (hp₀ : ∀ key ∈ support (kgen P), ∀ c,
      p₀ ≤ Pr{let y ← P.commit key.1 key.2}[(P.respond key.1 key.2 y c).1 = false])
    (hp3 : 1 / 3 < p₀)
    (hshift : ∀ key ∈ support (kgen P), ∀ c,
      ((fun y => realOut (P.wOf key.1 key.2) (P.respond key.1 key.2) y c) <$> P.commit key.1 key.2)
        =ᵈ ((fun o => o.map fun z => (z, P.simPoint key.1 z c)) <$> P.simAtt key.1 c))
    (hq : adv.IsQueryBoundP AQ.isHashAny qH) (hA : adv.IsQueryBoundP AQ.isLaunchAny Aall)
    (hMSIS : ∀ B : AM → ProbComp Sol, Pr{let b ← msisExp P isSol B}[b = true] ≤ AdvMSIS)
    (hEUF : ∀ B : AM × Tv → OracleComp (bspec Msg W C Z) (Msg × Sig),
      Pr{let b ← simEuf P B}[b = true] ≤ AdvMLDSA) :
    Pr{let z ← game P (mH 0) adv}[forged z] ≤
      P.LT * Pleak + P.LC * pcomm + (Q : ℝ≥0∞) * AdvMSIS +
        6 * ((P.S * Aall : ℕ) : ℝ≥0∞) * ((qH + 1 + P.S * Aall : ℕ) : ℝ≥0∞) * ε +
        (Q : ℝ≥0∞) * AdvMLDSA := by
  refine (comp_bound_shared P adv isSol sol Pleak pcomm ε p₀ qH Aall hleak hcomm h₁ h₂ hhon hsound
    hent hp₀ hp3 hshift hq hA).trans ?_
  refine add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (hMSIS _))) le_rfl) ?_
  calc ∑ j, Pr{let b ← simEuf P (redBS P j adv)}[b = true] ≤ ∑ _j : Fin Q, AdvMLDSA :=
        Finset.sum_le_sum fun j _ => hEUF _
    _ = (Q : ℝ≥0∞) * AdvMLDSA := by simp

end LeanGames.Comp
