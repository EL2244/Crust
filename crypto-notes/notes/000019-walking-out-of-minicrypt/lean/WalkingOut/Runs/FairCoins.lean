import WalkingOut.Runs.Protocol
import WalkingOut.Runs.Sampling
import Shared.Cryptography.Asymptotics

/-!
# From walks to key agreement by circuits

Parties who toss fair coins draw the coins of a walk with an exponentially small error, which changes neither their own
error nor Eve's advantage noticeably. So walks of polynomial size, if they are correct and secure, give key agreement in
the sense of Section 10.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Filter

/-- Implementations with an exponentially small error are as correct and as secure as the sessions themselves. -/
theorem polynomially_of_implements {V W : ℕ → Type} [∀ ℓ, Bits (V ℓ)] [∀ ℓ, Bits (W ℓ)] {O : GateSet}
    {P : ∀ ℓ, Law (Outcome (V ℓ))} {Q : ∀ ℓ, Law (Outcome (W ℓ))}
    (implements : ∀ᶠ ℓ in atTop, Implements (Q ℓ) (P ℓ) (1 / 2 ^ ℓ))
    (good : Polynomially fun ℓ S ε => error (P ℓ) ≤ ε ∧ SecureWith O (P ℓ) S ε) :
    Polynomially fun ℓ S ε => error (Q ℓ) ≤ ε ∧ SecureWith O (Q ℓ) S ε := by
  have tiny : Polynomially fun ℓ _ ε => 1 / 2 ^ ℓ ≤ ε := Negligible.inv_two_pow.polynomially
  -- The reduction runs Eve once, adds no gates, and loses a factor of 2.
  refine (good.and tiny).of_reduces (.linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) ?_)
  filter_upwards [implements] with ℓ implements S ε _ ⟨⟨correct, secure⟩, tiny⟩
  push_cast
  exact ⟨by linarith [implements.error_le], (implements.secureWith secure).mono (by omega) (by linarith)⟩

variable {r N T : ℕ → ℕ} {A B I Q R : ℕ → Type} [∀ ℓ, Finite (A ℓ)] [∀ ℓ, Nonempty (A ℓ)] [∀ ℓ, Finite (B ℓ)]
  [∀ ℓ, Nonempty (B ℓ)] [∀ ℓ, Bits (A ℓ)] [∀ ℓ, Bits (B ℓ)] [∀ ℓ, Bits (I ℓ)] [∀ ℓ, Bits (Q ℓ)] [∀ ℓ, Bits (R ℓ)]
  {O : GateSet} (C : ∀ ℓ, Conversation (r ℓ) (A ℓ) (B ℓ) (I ℓ) (Q ℓ) (R ℓ)) (rounds : ∀ ℓ, 1 ≤ r ℓ)
  (hr : PolyBounded r) (hN : PolyBounded N) (hT : PolyBounded T) (hA : CanBeDrawn A) (hB : CanBeDrawn B)
include rounds hr hN hT hA hB

/-- Walks of polynomial size are carried out, up to `2^(-ℓ)`, by protocols of polynomial size that toss fair coins. -/
theorem exists_bitProtocols : ∃ n, PolyBounded n ∧ ∀ ℓ, (C ℓ).SizedWith O (T ℓ) →
    ∃ P : BitProtocol (n ℓ), P.messages = 2 * r ℓ + 1 ∧ HasSize O P (n ℓ) ∧
      Implements (execution P) (majorityVote (C ℓ).run (N ℓ)) (1 / 2 ^ ℓ) := by
  obtain ⟨U, hU, bob⟩ := (CanBeDrawn.bool.prod (hB.arrow hN)).exists_circuits (m := (· + 1)) (by fun_prop)
  obtain ⟨U', hU', alice⟩ := ((CanBeDrawn.bool.prod hA).arrow hN).exists_circuits (m := (· + 1)) (by fun_prop)
  let n (ℓ : ℕ) := Conversation.protocolSize (r ℓ) (N ℓ) (T ℓ) + (U ℓ + U' ℓ)
  refine ⟨n, by fun_prop, fun ℓ sized => ?_⟩
  obtain ⟨f, size_f, close_f⟩ := bob ℓ (n ℓ) (le_add_left le_self_add)
  obtain ⟨g, size_g, close_g⟩ := alice ℓ (n ℓ) (le_add_left le_add_self)
  obtain ⟨P, messages, size, implements⟩ := (sized.protocol (N ℓ)).on_strings (U := U ℓ + U' ℓ) (w := n ℓ)
    (size_f.with.mono le_self_add) (size_g.with.mono le_add_self) close_f close_g le_rfl (by simp)
  exact ⟨P, messages, size, (implements.trans ((C ℓ).protocol_implements (rounds ℓ) (N ℓ))).mono (le_of_eq (by ring))⟩

/-- **Correct and secure walks of polynomial size give key agreement** in `2r + 1` messages. -/
theorem agreementIn_of_conversations (sized : ∀ᶠ ℓ in atTop, (C ℓ).SizedWith O (T ℓ))
    (good : Polynomially fun ℓ S ε =>
      error (majorityVote (C ℓ).run (N ℓ)) ≤ ε ∧ SecureWith O (majorityVote (C ℓ).run (N ℓ)) S ε) :
    AgreementIn O fun ℓ => 2 * r ℓ + 1 := by
  have (n : ℕ) : Nonempty (BitProtocol n) := ⟨⟨unif _, unif _, 0, 0, 0, 0, 0⟩⟩
  obtain ⟨n, polynomial, protocols⟩ := exists_bitProtocols (O := O) C rounds hr hN hT hA hB
  choose! P messages size implements using protocols
  refine ⟨n, P, polynomial, sized.mono fun ℓ sized => ⟨size ℓ sized, (messages ℓ sized).le⟩, ?_⟩
  simpa only [error_execution] using polynomially_of_implements (sized.mono implements) good

end WalkingOut
