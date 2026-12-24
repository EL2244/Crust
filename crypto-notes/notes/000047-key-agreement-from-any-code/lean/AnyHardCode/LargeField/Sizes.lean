import AnyHardCode.Calculus.Sizes.Crude
import AnyHardCode.LargeField.Staircase

/-! # The size of the staircase

With `ν = np`, which is about `2^Λ` here, it has `Õ(ν^4)` rounds of `Õ(ν^22)` bits. We make no attempt to keep the second
exponent small. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Derivation Finset

variable {α : Type} {Λ k : α → ℕ} {F G Y ι Ω : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)] [∀ a, Coded (F a)]
  [∀ a, Fintype (Ω a)] [∀ a, Coded (Ω a)] [∀ a, DecidableEq (Ω a)] [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)]
  [∀ a, DecidableEq (ι a)] [∀ a, Finite (Y a)] [∀ a, Coded (Y a)] [∀ a, Group (G a)] [∀ a, Finite (G a)] [∀ a, Coded (G a)]
  [∀ a, MulAction (G a) (Y a)] [∀ a, MulAction (G a) (Ω a)] {H : ∀ a, Masking (G a)} {Ψ : ∀ a, Y a → Gate (F a) (Ω a)}
  {covariant : ∀ a, IsCovariant (G a) (Ψ a)} {y : ∀ a, Y a} {mark : ∀ a, Y a → ι a → Y a} {σ : ∀ a, G a → ι a → ι a}
  {marking : ∀ a, IsMarking (F a) (y a) (mark a) (σ a)} {same : ∀ a i, Ψ a (mark a (y a) i) = Ψ a (y a)} {o : ∀ a, ι a}

@[size] theorem card_extraEdges (pairs : Count Λ Ω k) : Soft Λ (fun a => #(extraEdges (Ω a))) k :=
  Count.union (pairs.card.of_le fun _ => card_image_le) (pairs.card.of_le fun _ => card_image_le)

/-- There are at most `ν` restarts, and each goes through the `O(ν^2)` edges to the extra vertex. -/
@[size] theorem averagingStep_rounds (marks : Count Λ ι Λ) (field : Count Λ F Λ) (pairs : Count Λ Ω fun a => 2 * Λ a) :
    Within Λ (fun a => averagingStep (H a) (Ψ a) (covariant a) (y a) (mark a) (σ a) (marking a) (same a) (o a))
      .rounds fun a => 3 * Λ a := by size

/-- The largest rounds are those that multiply the chain by the matrix. -/
@[size] theorem averagingStep_bits (marks : Count Λ ι Λ) (field : Count Λ F Λ) (pairs : Count Λ Ω fun a => 2 * Λ a)
    (scalar : Soft Λ (fun a => width (F a)) Λ) (pair : Soft Λ (fun a => width (Ω a)) Λ)
    (marked : Soft Λ (fun a => width (Y a)) fun a => 2 * Λ a) :
    Within Λ (fun a => averagingStep (H a) (Ψ a) (covariant a) (y a) (mark a) (σ a) (marking a) (same a) (o a))
      .bits fun a => 22 * Λ a := by size

/-- The first line and the `2n` steps. The last line is read edge by edge, which takes another `ν^4` rounds. -/
theorem staircase_sizes [∀ a, DecidableEq (F a)] {n : α → ℕ} (large : ∀ a, n a < ringChar (F a))
    (prime : ∀ a, Fintype.card (F a)ˣ < ringChar (F a)) (x : ∀ a, Code (F a) (n a)) (length : Soft Λ n Λ) (field : Count Λ F Λ)
    (points : Count Λ (fun a => Point (F a) (n a)) Λ) (scalar : Soft Λ (fun a => width (F a)) Λ)
    (point : Soft Λ (fun a => width (Point (F a) (n a))) Λ)
    (marked : Soft Λ (fun a => width (Marked (F a) (n a))) fun a => 2 * Λ a) :
    Line.Within Λ (fun a => stair (x a) 0 0) (fun a => 7 * Λ a) ∧
      Within Λ (fun a => staircase (large a) (prime a) (x a)) .rounds (fun a => 4 * Λ a) ∧
      Within Λ (fun a => staircase (large a) (prime a) (x a)) .bits fun a => 22 * Λ a := by
  have units : Count Λ (fun a => (F a)ˣ) Λ :=
    ⟨inferInstance, field.soft.of_le fun _ => Nat.card_le_card_of_injective _ Units.val_injective⟩
  refine ⟨?_, ?_, ?_⟩ <;> size

end AnyHardCode.LargeField
