import AnyHardCode.Calculus.Sizes.Logic
import AnyHardCode.Calculus.Trees

/-! # The size of a tree of derivations -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {α F : Type} [Field F] [Fintype F] [Coded F] {Λ k depth : α → ℕ} {ι : α → Type}

@[size] theorem Soft.block {J : ∀ a, Block (ι a) (k a)} : Soft Λ (fun a => (J a).1.card) k :=
  Soft.two_pow.of_le fun a => (J a).2

namespace Derivation.Small
variable [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] [∀ a, DecidableEq (ι a)] {pos : ∀ a, 0 < Fintype.card (ι a)}
  {fits : ∀ a, Fintype.card (ι a) ≤ 2 ^ depth a}

/-- A node of height `l` may be as large as its `2^l` leaves together. -/
@[size] theorem treeFold {T : ∀ a, Finset (ι a) → Line F}
    {merge : ∀ a (l : Fin (depth a)) (J J' : Block (ι a) l), Apart J.1 J'.1 → (T a J.1 ⋏ T a J'.1 ⊢ T a (J.1 ∪ J'.1))}
    (lines : Line.Small (fun p : Σ p : Σ a, Fin (depth a + 1), Block (ι p.1) p.2 => Λ p.1.1) (fun p => T p.1.1 p.2.1)
      fun p => k p.1.1 + p.1.2)
    (merges : Small (α := {p : Σ p : Σ p : Σ a, Fin (depth a), Block (ι p.1) p.2, Block (ι p.1.1) p.1.2 // Apart p.1.2.1 p.2.1})
      (fun p => Λ p.1.1.1.1) (fun p => merge p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) fun p => k p.1.1.1.1 + p.1.1.1.2) :
    Small Λ (fun a => treeFold (T a) (depth a) (pos a) (fits a) (merge a)) fun a => depth a + k a := by
  have leaves : Count Λ ι depth := .of_card_le fits
  have leaf : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => T p.1 {p.2}) fun p => k p.1 :=
    lines.pull (fun p : Σ a, ι a => ⟨⟨p.1, 0, Nat.succ_pos _⟩, {p.2}, le_rfl⟩) _ fun _ => le_rfl
  have nodes : Soft (fun p : Σ _ : α, ℕ => Λ p.1) (fun p => (Fintype.card (ι p.1) - 1) / 2 ^ p.2) fun p => depth p.1 - p.2 :=
    Soft.two_pow.of_le fun p => Nat.div_le_of_le_mul <| ((Nat.sub_le ..).trans (fits p.1)).trans <| by
      rw [← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
  have node : Line.Small (fun p : Σ _ : Σ _ : α, ℕ, ℕ => Λ p.1.1) (fun p => T p.1.1 (block (ι p.1.1) p.1.2 p.2).1)
      fun p => k p.1.1 + p.1.2 :=
    lines.pull (fun p : Σ _ : Σ _ : α, ℕ, ℕ => ⟨⟨p.1.1, min p.1.2 (depth p.1.1), by omega⟩, (block (ι p.1.1) p.1.2 p.2).1, by
      rcases min_choice p.1.2 (depth p.1.1) with h | h <;> simp only [h]
      exacts [(block ..).2, (Finset.card_le_univ _).trans (fits _)]⟩) _ fun _ => Nat.add_le_add_left (min_le_left ..) _
  clear lines
  exact trans (by size) (trans (iterate' (Soft.self.of_le fun _ => by omega) (by size) (by size) (by size)) (by size))

@[size] theorem pullAll {A : ∀ a, ι a → Line F} {Y : α → Line F} (common : Line.Small Λ Y k)
    (inputs : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => pullAll (A a) (Y a) (depth a) (pos a) (fits a)) fun a => depth a + k a := by
  have : Count Λ ι depth := .of_card_le fits
  size

end Derivation.Small

end AnyHardCode
