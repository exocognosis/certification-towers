import Mathlib

/-!
# The temporal level: a light client following epoch-key rotations

The light client starts from a genesis key and accepts a rotation for its current
epoch only if it verifies under its current key; a failed update leaves its state
unchanged. Unforgeability enters as an explicit hypothesis per epoch key
(`hunf`): a verifying signature under the honest key of epoch `e` is on a message
the honest committee of epoch `e` released. The honest committee releases only
the correct rotation (`hrot`), which `hrot_of_domain_sep` derives from domain
separation between rotation and checkpoint messages.

Conclusion (`run_tracks_keys`): after any sequence of updates, adversarial ones
included, the client's key is the honest key of its epoch, and every checkpoint
it accepts was released by the honest committee of that epoch
(`accepted_checkpoint_released`).
-/

namespace CertTowers

variable {K Msg Sig : Type*}

structure LC (K : Type*) where
  epoch : ℕ
  key : K

/-- One update attempt with a proposed next key and a signature. -/
def lcStep (rotMsg : ℕ → K → Msg) (verify : K → Msg → Sig → Bool)
    (s : LC K) (u : K × Sig) : LC K :=
  if verify s.key (rotMsg s.epoch u.1) u.2 then ⟨s.epoch + 1, u.1⟩ else s

def lcRun (rotMsg : ℕ → K → Msg) (verify : K → Msg → Sig → Bool)
    (s : LC K) (us : List (K × Sig)) : LC K :=
  us.foldl (lcStep rotMsg verify) s

theorem run_tracks_keys (rotMsg : ℕ → K → Msg) (verify : K → Msg → Sig → Bool)
    (keys : ℕ → K) (released : ℕ → Msg → Prop)
    (hunf : ∀ e m σ, verify (keys e) m σ = true → released e m)
    (hrot : ∀ e k', released e (rotMsg e k') → k' = keys (e + 1)) :
    ∀ (us : List (K × Sig)) (s : LC K), s.key = keys s.epoch →
      (lcRun rotMsg verify s us).key = keys (lcRun rotMsg verify s us).epoch := by
  intro us
  induction us with
  | nil => intro s hs; simpa [lcRun] using hs
  | cons u us ih =>
    intro s hs
    simp only [lcRun, List.foldl_cons] at ih ⊢
    apply ih
    unfold lcStep
    split
    · rename_i hv
      rw [hs] at hv
      exact hrot _ _ (hunf _ _ _ hv)
    · exact hs

/-- From genesis. -/
theorem genesis_tracks (rotMsg : ℕ → K → Msg) (verify : K → Msg → Sig → Bool)
    (keys : ℕ → K) (released : ℕ → Msg → Prop)
    (hunf : ∀ e m σ, verify (keys e) m σ = true → released e m)
    (hrot : ∀ e k', released e (rotMsg e k') → k' = keys (e + 1)) (us : List (K × Sig)) :
    (lcRun rotMsg verify ⟨0, keys 0⟩ us).key = keys (lcRun rotMsg verify ⟨0, keys 0⟩ us).epoch :=
  run_tracks_keys rotMsg verify keys released hunf hrot us _ rfl

/-- Any message (a checkpoint, with its height and block) accepted by a client in a
tracked state was released by the honest committee of the client's epoch. -/
theorem accepted_checkpoint_released (verify : K → Msg → Sig → Bool)
    (keys : ℕ → K) (released : ℕ → Msg → Prop)
    (hunf : ∀ e m σ, verify (keys e) m σ = true → released e m)
    (s : LC K) (hs : s.key = keys s.epoch) {m : Msg} {σ : Sig}
    (hacc : verify s.key m σ = true) : released s.epoch m := by
  rw [hs] at hacc; exact hunf _ _ _ hacc

/-- `hrot` from what the honest committee releases plus domain separation: it
releases only its correct rotation and checkpoint messages, rotation messages
never equal checkpoint messages, and a rotation message determines its epoch and
key. -/
theorem hrot_of_domain_sep {Cp : Type*} (rotMsg : ℕ → K → Msg) (cpMsg : ℕ → Cp → Msg)
    (keys : ℕ → K) (released : ℕ → Msg → Prop)
    (hrel : ∀ e m, released e m → m = rotMsg e (keys (e + 1)) ∨ ∃ c, m = cpMsg e c)
    (hsep : ∀ e k e' c, rotMsg e k ≠ cpMsg e' c)
    (hinj : ∀ e k e' k', rotMsg e k = rotMsg e' k' → e = e' ∧ k = k') :
    ∀ e k', released e (rotMsg e k') → k' = keys (e + 1) := by
  intro e k' h
  rcases hrel e _ h with h1 | ⟨c, h2⟩
  · exact (hinj _ _ _ _ h1).2
  · exact absurd h2 (hsep _ _ _ _)

end CertTowers
