import Shared.Cryptography.Definitions.Attackers
import Shared.Complexity.Circuit.Numbers

/-!
# The size of a circuit that counts votes

The reduction has to find the sign of a sum of integers, each of which is selected by one bit. It adds them one after
another in binary, modulo a large enough power of two. Only the number of gates matters here, and not the depth.
-/

namespace WeightedVote.Coins
open Complexity Cryptography

/-- The binary digits of `z` modulo `2 ^ b`. -/
def residue (b : ℕ) (z : ℤ) : Str b := bin b (z % 2 ^ b).toNat

theorem num_residue (b : ℕ) (z : ℤ) : (num (residue b z) : ℤ) = z % 2 ^ b := by
  rw [residue, num_bin_eq_mod]
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_emod]

theorem residue_add (b : ℕ) (y z : ℤ) : residue b (y + z) = bin b (num (residue b y) + num (residue b z)) := by
  refine num_injective (Int.ofNat_inj.1 ?_)
  rw [num_residue, num_bin_eq_mod]
  push_cast
  rw [num_residue, num_residue, Int.add_emod]

variable {α ι : Type} [Bits α] {f : ι → α → F2} {c : ℕ}

/-- Every term costs one gate for each digit to select it, and five to add it. -/
theorem hasCirc_residue_sum (hf : ∀ i, HasCirc (f i) c) (w : ι → F2 → ℤ) (b : ℕ) (start : ℤ) (S : Finset ι) :
    HasCirc (fun x => residue b (∑ i ∈ S, w i (f i x) + start)) (S.card * (c + 6 * b)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (IsProj.const (residue b (0 + start))).hasCirc
  | insert i S hi ih =>
    have select : HasCirc (fun y : F2 => residue b (w i y)) (Fintype.card (Fin b) * 1) :=
      .pi_const fun j => IsProj.op (fun y _ => residue b (w i y) j) .id .id
    have add : HasCirc (fun p : Str b × Str b => bin b (num p.1 + num p.2)) (5 * b) :=
      IsProj.comp_circ (g := fun (z : Str (b + 1)) (j : Fin b) => z j.castSucc) (by fun_prop) (hasCirc_num_add b)
    refine ((add.comp ((select.comp (hf i)).prodMk ih)).congr fun x => ?_).mono (le_of_eq ?_)
    · rw [Finset.sum_insert hi, add_assoc, residue_add]
    · rw [Finset.card_insert_of_notMem hi, Fintype.card_fin]
      ring

/-- The sign of a sum of fewer than `2 ^ k` terms, each of absolute value at most `2 ^ k`. -/
theorem hasCirc_sum_pos [Fintype ι] (hf : ∀ i, HasCirc (f i) c) (w : ι → F2 → ℤ) {k : ℕ} (few : Fintype.card ι < 2 ^ k)
    (small : ∀ i y, |w i y| ≤ 2 ^ k) :
    HasCirc (fun x => if 0 < ∑ i, w i (f i x) then (1 : F2) else 0) ((Fintype.card ι + 1) * (c + 6 * (2 * k + 1))) := by
  have compare := (hasCirc_num_lt (2 * k + 1)).comp
    (((IsProj.const (residue (2 * k + 1) (2 ^ (2 * k)))).hasCirc (s := 0)).prodMk
      (hasCirc_residue_sum hf w (2 * k + 1) (2 ^ (2 * k)) .univ))
  refine hasCirc_decide.1 ((compare.congr fun x => decide_eq_decide.2 ?_).mono
    (by rw [add_one_mul, Finset.card_univ]; omega))
  have bound : |∑ i, w i (f i x)| < 2 ^ (2 * k) := calc
    _ ≤ ∑ _ : ι, (2 : ℤ) ^ k := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => small i _)
    _ = Fintype.card ι * 2 ^ k := by simp
    _ < 2 ^ k * 2 ^ k := mul_lt_mul_of_pos_right (mod_cast few) (by positivity)
    _ = _ := by ring
  rw [abs_lt] at bound
  rw [← Int.ofNat_lt, num_residue, num_residue, pow_succ, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end WeightedVote.Coins
