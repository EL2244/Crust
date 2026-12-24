import ManyRounds.Hint.Receiver.Masks
import ManyRounds.Hint.Receiver.Sender

/-! # Both parties can do their part

A block is so short that a circuit can search through all blocks. So we only have to say in terms of quantifiers what each
party looks for (`Receiver.Decides`). The steps are these.

* `Answers`: the answers of a stage determine its S-boxes at the inputs that were asked about.
* `Sender`: the sender selects his plaintexts, and with the answers he takes the later pools through one round.
* `Decryption`: working back from the last round, the receiver decrypts the covered ciphertexts that she was shown.
* `Masks`: from their words she assembles the masking plaintexts of a positive question, and encrypts the covered ones. -/

open scoped Classical

noncomputable section
namespace ManyRounds
open Pke Receiver

/-- Lemma 9.1 and the circuits of Section 9.4. The sender and the receiver need only polynomial size. -/
theorem dialogue_is_efficient (R D : ℕ) : ∃ c, ∀ u, Large R D u → ∀ (C : Design D u) (L : Lists C R)
    (P : ∀ j : Fin R, L.Placement j), Fintype.card L.Fact ≤ (4 ^ u) ^ c ∧ (Lists.dialogue P).Efficient ((4 ^ u) ^ c) := by
  refine ⟨2 * (R + gap R D) * (200 + 50 * R), fun u large C L P => ?_⟩
  have polynomial {c : ℕ} (le : c ≤ 200 + 50 * R) :=
    (IsBase.pow_le le).trans (sizeBase_pow_le (R := R) (D := D) large.u_pos _)
  exact ⟨(IsSmall.card_le (sizeBase R D u) L.Fact).trans (polynomial (by omega)),
    { ask := fun j => (sender_asks P j).within (polynomial (by omega))
      advance := fun j => (sender_advances P j large).within (polynomial (by omega))
      read := fun j => (receiver_reads large P j).within (polynomial le_rfl) }⟩

end ManyRounds
