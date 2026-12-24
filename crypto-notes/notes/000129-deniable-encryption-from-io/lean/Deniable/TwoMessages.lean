import Deniable.Hybrids.Reorder
import Deniable.Sanity

/-!
# One more test: two messages are not enough

Bendlin, Nielsen, Nordholt and Orlandi showed that a receiver cannot be deniable in two messages. When anyone can fake his
randomness, as here, the argument is short. An eavesdropper encrypts a plaintext of its own under Bob's message and fakes
randomness for it, and that randomness decrypts Alice's message as well as Bob's does. The main theorem does not use this.
-/

set_option synthInstance.maxSize 4000

noncomputable section
namespace Deniable
open Complexity Cryptography Filter

namespace Protocol
variable {ℓ : ℕ} (P : Protocol ℓ)

/-- The coercer encrypts `m` afresh in answer to Bob's message, and decrypts it with the randomness that Bob handed over. -/
def tryKey (m : Str ℓ) : Str P.crs × P.Evidence → Law (Str ℓ)
  | (crs, tr, _, r) => law fun s => P.decrypt crs r (tr.1, tr.2.1, P.message₃ crs s m tr.2.1)

/-- The eavesdropper makes a transcript of its own with the same first two messages, and decrypts with randomness faked for it. -/
def eavesdrop : Str P.crs × P.Transcript → Law (Str ℓ)
  | (crs, tr) => do
    let s ← unif (Str P.sender)
    let r ← P.fakeReceiver crs 0 (tr.1, tr.2.1, P.message₃ crs s 0 tr.2.1)
    pure (P.decrypt crs r tr)

variable {P} {μ₁ : Str P.crs → Str P.first} (silent : ∀ crs s, P.message₁ crs s = μ₁ crs) (m : Str ℓ)
include silent

theorem tryKey_fake : (P.view 0 (some 0) (some 0)).bind (P.tryKey m) = (P.overheard m).bind P.eavesdrop := by
  reorder [view, coerce, tryKey, overheard, eavesdrop, transcript, silent, Option.elim_some]

theorem tryKey_real : (((P.view 0 none none).bind (P.tryKey m)).pr (· ≠ m)) ≤ P.error := by
  have : (P.view 0 none none).bind (P.tryKey m) = P.setup.bind fun crs => (unif _).bind fun s => (unif _).bind fun r =>
      .pure (P.decrypt crs r (P.transcript crs s r m)) := by
    reorder [view, coerce, tryKey, transcript, silent, Option.elim_none]
  rw [this, error, unif_prod]
  exact P.setup.ex_mono fun crs => (unif _).ex_mono fun s => (unif _).pr_mono
    (E := fun r => P.decrypt crs r (P.transcript crs s r m) ≠ m) fun r wrong => ⟨m, wrong⟩

end Protocol

variable {ℓ : ℕ → ℕ} {P : ∀ n, Protocol (ℓ n)}

/-- **Two messages are not enough.** A correct protocol is not bideniable if Alice's first message does not depend on her
randomness. -/
theorem not_bideniable_of_two_messages (length : PolyTime ℓ) (efficient : IsEfficient P) (correct : Correct P)
    (silent : ∀ n crs s s', (P n).message₁ crs s = (P n).message₁ crs s') (pos : ∀ n, 0 < ℓ n) : ¬Bideniable P := fun h => by
  have := length.ptime
  obtain ⟨_, _, _, _, _, _⟩ := efficient.lengths length
  have h₃ := efficient_iff.1 efficient.message₃
  have h₄ := efficient_iff.1 efficient.decrypt
  have h₅ := ppt_iff.1 efficient.fakeReceiver
  simp only at h₃ h₄ h₅
  have silent n crs s := silent n crs s 0
  have fake (m : ∀ n, Str (ℓ n)) (hm : PTime enc m) :
      Indistinguishable (fun n => ((P n).view 0 none none).bind ((P n).tryKey (m n)))
        fun n => ((P n).overheard (m n)).bind (P n).eavesdrop :=
    ((h (fun _ => 0) fun _ => 0).ppt (ppt_iff.2 (by simp only [Protocol.tryKey]; ptime))).trans
      (.of_eq fun n => Protocol.tryKey_fake (silent n) (m n))
  have secret := (h.secret (fun _ => 1) fun _ => 0).ppt (f := fun n => (P n).eavesdrop)
    (ppt_iff.2 (by simp only [Protocol.eavesdrop, Law.bind_eq, Law.pure_eq]; ptime))
  have close := indistinguishable_iff_negligible.1
    (((fake (fun _ => 1) (by ptime)).trans secret).trans (fake (fun _ => 0) (by ptime)).symm)
    (fun n v => v ⟨0, pos n⟩) (.of_isProj fun _ => by fun_prop)
  refine absurd (((close.add correct).add correct).of_le (δ' := fun _ => 1) (.of_forall fun n => ?_) 0) (by simp)
  have zero := (Law.pr_mono _ (E := fun v : Str (ℓ n) => v ⟨0, pos n⟩ = 1) (E' := (· ≠ 0)) fun v one same => by simp [same] at one).trans
    (Protocol.tryKey_real (silent n) 0)
  have one := (Law.pr_mono _ (E := fun v : Str (ℓ n) => ¬v ⟨0, pos n⟩ = 1) (E' := (· ≠ 1)) fun v ne same => ne (by simp [same])).trans
    (Protocol.tryKey_real (silent n) 1)
  rw [Law.pr_not] at one
  rw [abs_one]
  linarith

end Deniable
