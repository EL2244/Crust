import WalkingOut.Codes.Moves

/-!
# Checks on codes and on the assumption

The theorems speak of every finite field with a faithful way of writing its elements. These exist, masks and moves act
on codes as the paper says, and the decision assumption is not false for a trivial reason.

The checks on the search problem are in `SearchToDecision.Sanity`. A large circuit always solves it (`exists_solvable`),
and a solver that ignores the masked copy almost never does (`success_of_first_code_le`).
-/

namespace WalkingOut.Sanity
open Complexity Cryptography Matrix
open SearchToDecision (advantage_of_first_code advantage_of_second_code indist_iff_advantage_le)
open scoped RightActions
variable {F : Type} [Field F] {n k : ℕ}

/-- There is such a field of every prime-power order. -/
theorem fields_exist (p : ℕ) [Fact p.Prime] {m : ℕ} (pos : m ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Bits F), Faithful F ∧ Fintype.card F = p ^ m :=
  let F := GaloisField p m
  letI := Fintype.ofFinite F
  ⟨F, inferInstance, inferInstance, (inferInstance : Bits (Hot F)), (inferInstance : Faithful (Hot F)),
    Fintype.card_eq_nat_card.trans (GaloisField.card p m pos)⟩

/-- `xg = {vg : v ∈ x}`, where `(vg)_j = γ_j v_(π j)`. -/
theorem masks_act_on_words (x : Code F n k) (g : Mask F n) (w : Fin n → F) :
    w ∈ (x <• g).words ↔ ∃ v ∈ x.words, (fun j => g.scalar j * v (g.perm j)) = w := by
  simp [Code.smul_mask, Code.mem_words_smul, funext_iff, mul_comm]

/-- The move `(i, j, c)` subtracts `c` times entry `i` from entry `j` of every word. -/
theorem moves_act_on_words (x : Code F n k) {i j : Fin n} (ne : i ≠ j) (c : F) (w : Fin n → F) :
    w ∈ (x <• move (some (i, j, c))).words ↔ ∃ v ∈ x.words, Function.update v j (v j - c * v i) = w := by
  have moved (v : Fin n → F) : v ᵥ* (move (some (i, j, c))).val = Function.update v j (v j - c * v i) :=
    funext fun l => (mul_move_apply (replicateRow Unit v) i j c () l).trans (by simp [Function.update_apply, ne])
  simp only [Code.mem_words_smul, moved]

/-- The decision assumption holds against circuits without gates. Such a circuit reads only one of the two codes, and
each of them alone is uniform. -/
theorem dce_without_gates [Fintype F] [Bits F] [Fact (k ≤ n)] : DCE F n k 0 0 := by
  rw [DCE, indist_iff_advantage_le]
  rintro D ⟨_, gates, _, circuit, output⟩
  obtain rfl := Nat.le_zero.1 gates
  cases circuit
  -- The output is a bit of the first code, a bit of the second, or a constant.
  obtain ⟨_, ⟨i | i, rfl⟩ | ⟨c, rfl⟩, rfl⟩ : ∃ wire ∈ inputs _, D = fun x => F2.toBool (wire x) :=
    ⟨_, output (), funext fun _ => (F2.toBool_ofBool _).symm⟩
  · exact (advantage_of_first_code fun x => F2.toBool (bit i x)).le
  · exact (advantage_of_second_code fun x => F2.toBool (bit i x)).le
  · exact (advantage_of_first_code fun _ => F2.toBool c).le

end WalkingOut.Sanity
