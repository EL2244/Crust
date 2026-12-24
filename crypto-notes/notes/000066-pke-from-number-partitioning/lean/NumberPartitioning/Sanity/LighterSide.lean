import NumberPartitioning.Partition.Reals
import NumberPartitioning.Background.Polynomial

/-! # With no correction terms, the greedy signs leave an imbalance of about 1 -/

namespace NumberPartitioning
open Complexity Cryptography

theorem lighter_side_on_the_grid :
    ∃ c : ℕ, ∀ N m : ℕ, 2 ≤ m → 1 ≤ N → PartitionsGrid N (3 * m) (2 ^ (3 * m)) 1 (N * m ^ c) := by
  obtain ⟨c, one_pass⟩ := Greedy.hasCirc_subtracts
  apply Exists.intro
  intro N m hm hN
  have one : (Coeff.ofInt 1 1).val = 1 := rfl
  let signs (minus : Fin N → Bool) (i : Fin N) : Coeff 1 := if minus i then -.ofInt 1 1 else .ofInt 1 1
  refine ⟨fun A => .pure (signs (Greedy.subtracts fun i => (A i).val)), ?_, Law.const_le_ex (unif _) fun A => ?_⟩
  · have hG : 2 ^ (3 * m) ≤ 2 ^ (3 * m + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have hq : 2 ^ (3 * m + 2) ≤ 2 ^ (3 * m + 2) := le_rfl
    have room : 2 * 2 ^ (3 * m) < 2 ^ (3 * m + 2) := by rw [← pow_succ']; exact Nat.pow_lt_pow_succ one_lt_two
    apply Shared.Quantum.HasQCirc.mono
    · apply HasCirc.hasQCirc enoughGates
      apply HasCirc.comp (g := signs)
      · unfold signs
        circuit []
      · apply one_pass (y := fun (A : Fin N → ZMod (2 ^ (3 * m))) i => (A i).val) (Nat.le_add_left 2 (3 * m)) hq room
          fun A i => (A i).val_lt.le
        simp only [Int.cast_natCast]
        circuit [hasCirc_natCast_val]
    · polynomial [Coeff.len_le 1]
  · refine (ite_eq_left ⟨fun i => by simp only [signs]; split_ifs <;> simp [one], ?_⟩).ge
    have total := Greedy.natAbs_total_le (fun i => ((A i).val : ℤ)) (fun _ => 2 ^ (3 * m))
      (fun i => ⟨(A i).val_lt.le, Nat.le_add_right _ _⟩) N le_rfl
    rw [← Greedy.sum_eq_total] at total
    refine le_of_eq_of_le (congrArg Int.natAbs (Finset.sum_congr rfl fun i _ => ?_)) total
    simp only [signs]
    split_ifs <;> simp only [Coeff.val_neg, one, neg_one_mul, one_mul]

end NumberPartitioning
