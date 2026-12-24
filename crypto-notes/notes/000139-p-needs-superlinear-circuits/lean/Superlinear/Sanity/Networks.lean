import Superlinear.Bundles.ExactLookups
import Superlinear.Sorting

/-! # Sorting networks are in the model

The bounds of Theorems 1.2 and 7.4 stop below what a sorting network achieves: with `O(w²)` gates for each bit, a
Boolean circuit sorts, and it predicts the parity perfectly. -/

noncomputable section
namespace Superlinear.Sanity
open Complexity Matrix Finset

/-- The shared library's sorting network solves the task of Theorem 1.2 with `O(w³ 2ʷ)` gates. -/
theorem sorting_by_network : ∃ C, ∀ w > 0, ∃ f, HasCirc f (C * (w ^ 3 * 2 ^ w)) ∧ ∀ x, Sorts w x (f x) := by
  have length : PTime (budgetOn enc fun w : ℕ => w) fun w => w := ptree_budgetOn
  have power : PTime (budgetOn enc fun w : ℕ => w) fun w => 2 ^ w := ptime_budgetOn
  have double : PTime (budgetOn enc fun w : ℕ => w) fun w => 2 ^ (w + 1) := power.mulNat (.const 2)
  obtain ⟨C, searching⟩ := (UCircO.search_by_network (B := fun w => Fin w) power power length.succ length
    (.fin length) double.pbound (fun w => (Nat.two_pow_succ w).ge) Nat.lt_succ_self).hasCirc
  refine ⟨C * 37, fun w pos => ?_⟩
  -- Each place is looked up among the keys.
  have records : HasCirc (fun x : (Word w → Word w) × (Word w → Word w) =>
      (fun j : Fin (2 ^ w) => (x.1 (bin w j), x.2 (bin w j)), fun j : Fin (2 ^ w) => bin w j)) 0 := by gates
  have places : IsProj fun (y : Fin (2 ^ w) → Word w) (j : Word w) => y ⟨num j, num_lt j⟩ := by fun_prop
  refine ⟨_, ((places.hasCirc (s := 0)).comp ((searching w).comp records)).mono ?_, ?_⟩
  · have entries := Nat.two_pow_pos w
    rw [Fintype.card_fin, Nat.mul_assoc C, zero_add, add_zero]
    refine Nat.mul_le_mul_left C ?_
    calc _ ≤ 3 * 2 ^ w * (2 * w) ^ 2 * (3 * w) + w ^ 3 * 2 ^ w :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega))
            (Nat.mul_pos (Nat.pow_pos pos) entries)
      _ = _ := by ring
  · rintro ⟨key, word⟩ distinct i
    simp only [bin_num]
    rw [Record.search_eq (value := Function.extend key word 0) (fun j => (distinct.extend_apply word 0 _).symm)
      ⟨⟨num i, num_lt i⟩, by simp only [bin_num]⟩, distinct.extend_apply]

/-- So `O(w²)` gates for each bit give a mean correlation of 1, for any number of lists. -/
theorem predictor_by_network : ∃ C, ∀ k t, ∀ w > 0, ¬NoPredictor k t w (C * w ^ 2) 1 := by
  obtain ⟨C, sorting⟩ := sorting_by_network
  refine ⟨C + 4, fun k t w pos none => ?_⟩
  obtain ⟨sort, circuit, sorts⟩ := sorting w pos
  let guess (x : ParityInput t w) : F2 := ∑ ι, ∑ j, x.2.1 ι j ⬝ᵥ sort (dropPadding x.1 ι, x.2.2 ι) j
  have right (π Y Z) : guess (permute π (addressLabels t w), Y, Z) = ∑ ι, ∑ j, permute π Y ι j ⬝ᵥ Z ι j := by
    simp only [guess, dropPadding_permute]
    refine sum_congr rfl fun ι _ => ?_
    rw [← Equiv.sum_comp (π ι).symm]
    exact sum_congr rfl fun j _ => congrArg _ (sorts (_, Z ι) (π ι).symm.injective j)
  have list (ι : Fin t) : HasCirc (fun x : ParityInput t w => ∑ j, x.2.1 ι j ⬝ᵥ sort (dropPadding x.1 ι, x.2.2 ι) j)
      (3 * (w * 2 ^ w) + (0 + C * (w ^ 3 * 2 ^ w))) := by
    have words : IsProj fun x : ParityInput t w => x.2.1 ι := by fun_prop
    have question : IsProj fun x : ParityInput t w => (dropPadding x.1 ι, x.2.2 ι) := by fun_prop
    have parity : HasCirc (fun y : (Word w → Word w) × (Word w → Word w) => ∑ j, y.1 j ⬝ᵥ y.2 j) (3 * (w * 2 ^ w)) :=
      hasCirc_sum_dotProduct pos (by fun_prop) (by fun_prop)
    have both := parity.comp ((words.hasCirc (s := 0)).prodMk (circuit.comp_proj question))
    exact both
  have all : HasCirc guess _ := HasCirc.sum univ fun ι _ => list ι
  have small := none.boolean (addressLabels t w) guess (all.mono ?_)
  · simp only [meanCorrelation, right, bitSign_mul_self, Law.ex_const, abs_one, lt_self_iff_false] at small
  · have data : w * 2 ^ w ≤ w ^ 3 * 2 ^ w := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) w)
    have entries := Nat.mul_pos pos (Nat.two_pow_pos w)
    rw [card_univ, Fintype.card_fin, len_F2]
    calc _ ≤ t * ((C + 4) * (w ^ 3 * 2 ^ w)) := Nat.mul_le_mul_left t (by rw [add_mul]; omega)
      _ = _ := by ring

end Superlinear.Sanity
