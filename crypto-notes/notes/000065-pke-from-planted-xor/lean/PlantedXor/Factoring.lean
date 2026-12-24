import PlantedXor.Factoring.Larger
import PlantedXor.Factoring.Shorter

/-!
# Factorization (Section 12)

A random matrix has no spare digits, but it can be written as a product in which every secret factor has many.

Two steps alternate. `Factorization.larger` assembles a larger matrix from factored blocks, which makes the secrets larger
too. `Factorization.shorter` makes them small again, by lookups on the spare digits. Each round lets the number of digits
of the matrix grow by a fixed fraction, so the number of rounds is logarithmic.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

variable {D : ℕ} {α : Type} [Setting D α] {A B : α → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)]
  [∀ a, Fintype (B a)]

namespace Factoring

/-- The invariant: after `n` rounds, all matrices with `m` digits can be factored. A round wastes 8 digits. As long as `m`
stays below `2 ^ r`, it multiplies the number of factors by `2 ^ (r + D + 7)`. -/
def Reached (α : Type) [Setting D α] (r n m : ℕ) : Prop :=
  Factorization (fun a : α => Fin (q a ^ m)) (fun a => Fin (q a ^ m)) (fun a => Fin (q a ^ 4))
    (fun a => Fin (q a ^ (m + 38 * D + 8 * n))) (2 ^ (n * (r + D + 7)))

variable {r n m b : ℕ}

theorem Reached.start : Reached α r 0 0 := by
  have one := ((Sized.digits (α := α) 0).mono (Nat.zero_le 4)).exists_injective
  rw [Reached, Nat.zero_mul]
  exact (Factorization.small (R := fun a => Fin (q a ^ 4)) (I := fun a => Fin (q a ^ (0 + 38 * D + 8 * 0)))
    fun a => ⟨0, Nat.pow_pos (q_pos a)⟩).smaller one one

/-- **One round.** -/
theorem Reached.round (h : Reached α r n m) (few : b ≤ m / (8 * D) + 1) (le : b ≤ 2 ^ r) (handles : Handles α m) :
    Reached α r (n + 1) (m + b) := by
  have points := (Sized.grid (α := α) b).listed
  have admissible := handles.le_longest _ (Nat.mul_div_le m (8 * D))
  have spare : 2 * (D * (2 * (b + 4 + 4) + 1)) ≤ m + 38 * D + 8 * n := by
    linarith only [Nat.mul_le_mul_left (4 * D) few, Nat.mul_div_le m (8 * D)]
  have long : 4 * (D * (2 * (b + 4 + 4) + 1)) * 2 ^ (n * (r + D + 7)) ≤ 2 ^ ((n + 1) * (r + D + 7)) :=
    calc _ ≤ 4 * (2 ^ D * (32 * 2 ^ r)) * 2 ^ (n * (r + D + 7)) := by
          gcongr
          exacts [Nat.lt_two_pow_self.le, by have := Nat.two_pow_pos r; omega]
      _ = _ := by ring
  have blocks : Embeds (fun a : α => Fin (q a ^ (m + b))) fun a => Grid b (q a) × Fin (q a ^ m) :=
    embeds_of_le (.digits (m + b)) (fun a => (fun _ => ⟨0, q_pos a⟩, ⟨0, Nat.pow_pos (q_pos a)⟩))
      (by simp [pow_add, mul_comm])
  have larger := Factorization.larger h b
  have shorter := larger.shorter ((Sized.positions b _).prod (.digits 4)) (.digits _) spare long (by omega)
  rw [Reached, show m + b + 38 * D + 8 * (n + 1) = b + 4 + 4 + (m + 38 * D + 8 * n) by omega]
  exact shorter.smaller blocks blocks

/-- Each of `j` rounds adds up to `m / (8 D) + 1` digits. -/
theorem Reached.rounds (h : Reached α r n m) :
    ∀ j b, b ≤ j * (m / (8 * D) + 1) → b ≤ 2 ^ r → Handles α (m + b) → Reached α r (n + j) (m + b)
  | 0, b, few, _, _ => by rwa [show b = 0 by omega]
  | j + 1, b, few, le, handles => by
    rw [Nat.succ_mul] at few
    obtain ⟨b₁, b₂, rfl, few₁, few₂⟩ : ∃ b₁ b₂, b = b₁ + b₂ ∧ b₁ ≤ j * (m / (8 * D) + 1) ∧ b₂ ≤ m / (8 * D) + 1 :=
      ⟨b - (m / (8 * D) + 1), min b (m / (8 * D) + 1), (Nat.sub_add_min_cancel _ _).symm, Nat.sub_le_of_le_add few,
        min_le_right _ _⟩
    have handles : Handles α (m + b₁) := handles.mono (by omega)
    rw [← Nat.add_assoc m]
    exact (h.rounds j b₁ few₁ (by omega) handles).round
      (few₂.trans (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))) (by omega) handles

/-- It takes `8 D` rounds to double the number of digits. -/
theorem reached : ∀ s m, m < 2 ^ s → m ≤ 2 ^ r → Handles α m → Reached α r (8 * D * s) m
  | 0, m, lt, _, _ => (show 0 = m by omega) ▸ Reached.start
  | s + 1, m, lt, le, handles => by
    have pos : 0 < 8 * D := by have := Setting.two_le α; omega
    have enough := Nat.lt_mul_div_succ (m / 2) pos
    have half := reached s (m / 2) (by omega) (by omega) (handles.mono (by omega))
    have result := half.rounds (8 * D) (m - m / 2) (by omega) (by omega) (handles.mono (by omega))
    rwa [show m / 2 + (m - m / 2) = m by omega] at result

end Factoring

/-- **Lemma 12.3.** Every matrix with `m ≤ 2 ^ r` digits is a product of `2 ^ η` factors whose secrets touch four digits.
Both `η` and the number of digits by which the factors exceed the matrix are polynomial in `r`. -/
theorem factorization {m r : ℕ} (hA : Sized A m) (hB : Sized B m) (le : m ≤ 2 ^ r) (handles : Handles α m) :
    ∃ η ι, η ≤ (8 * D * (r + 1)) ^ 2 ∧ m ≤ ι ∧ ι ≤ m + (8 * D * (r + 1)) ^ 2 ∧
      Factorization A B (fun a => Fin (q a ^ 4)) (fun a => Fin (q a ^ ι)) (2 ^ η) := by
  have square := Factoring.reached (r + 1) m (le.trans_lt (Nat.pow_lt_pow_succ one_lt_two)) le handles
  have D_le : 8 * D ≤ 8 * D * (r + 1) := Nat.le_mul_of_pos_right _ r.succ_pos
  have r_lt : 16 * (r + 1) ≤ 8 * D * (r + 1) := by grw [← Setting.two_le α]
  generalize 8 * D * (r + 1) = rounds at square D_le r_lt ⊢
  exact ⟨_, _, by nlinarith, by omega, by nlinarith,
    Factorization.smaller square hA.exists_injective hB.exists_injective hA.listed hB.listed⟩

end PlantedXor
