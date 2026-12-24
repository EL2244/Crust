import Majority.Background.MonotoneSize
import Shared.Complexity.Boolean.Compose
import Shared.Complexity.Circuit.Sorting

/-!
# Sorting the bits with a monotone circuit

On bits, a comparator is an AND and an OR. So Batcher's network is a monotone circuit with n ⌈log n⌉² gates and depth
⌈log n⌉², and each threshold function is one of its outputs.
-/

namespace Majority.Sorting
open Complexity Complexity.Batcher Finset

variable {n : ℕ}

/-- Each wire of a layer is one gate. -/
theorem mapInSizeDepth_layer (m : ℕ) : MapInSizeDepth .monotone (layer id m : (Fin n → Bool) → Fin n → Bool) n 1 := by
  refine (MapInSizeDepth.pi (s := 1) fun i => ?_).mono (by simp) le_rfl
  rcases le_total i (partner m i) with h | h
  · refine ((InSizeDepth.gate (.inl rfl)).rename ![i, partner m i]).congr fun x => ?_
    simp only [layer, max_eq_right h, min_eq_left h, Gate.and, Fin.forall_fin_two]
    cases hi : x i <;> cases hj : x (partner m i) <;> simp [hi, hj]
  · refine ((InSizeDepth.gate (.inr rfl)).rename ![i, partner m i]).congr fun x => ?_
    simp only [layer, max_eq_left h, min_eq_right h, Gate.or, Fin.exists_fin_two]
    cases hi : x i <;> cases hj : x (partner m i) <;> simp [hi, hj]

theorem mapInSizeDepth_sort :
    MapInSizeDepth .monotone (Batcher.sort id : (Fin n → Bool) → Fin n → Bool) (n * Nat.clog 2 n ^ 2) (Nat.clog 2 n ^ 2) := by
  refine MapInSizeDepth.mono ?_ (Nat.mul_le_mul_left _ (length_masks_le _)) (length_masks_le _)
  unfold Batcher.sort
  induction masks (Nat.clog 2 n) with
  | nil => exact .wiring .inl
  | cons m ms ih => exact (ih.comp (mapInSizeDepth_layer m)).mono (by simp [mul_add, add_comm]) (by simp [add_comm])

/-- In a sorted string, the k-th bit from the end says whether there are at least k ones. -/
theorem sorted_eq_threshold {y : Fin n → Bool} (sorted : Monotone y) (i : Fin n) : y i = threshold n (n - i) y := by
  rw [threshold, ones_eq_card, Bool.eq_iff_iff, decide_eq_true_iff]
  refine ⟨fun one => (Fin.card_Ici i).ge.trans (card_le_card fun j hj => ?_), fun many => by_contra fun zero => ?_⟩
  · simpa using Bool.le_iff_imp.1 (sorted (mem_Ici.1 hj)) one
  · have : #{j | y j = true} ≤ #(Ioi i) := card_le_card fun j hj =>
      mem_Ioi.2 (not_le.1 fun le => zero (Bool.le_iff_imp.1 (sorted le) (by simpa using hj)))
    rw [Fin.card_Ioi] at this
    omega

theorem inSizeDepth_threshold {k : ℕ} (low : 1 ≤ k) (high : k ≤ n) :
    InSizeDepth .monotone (threshold n k) (n * Nat.clog 2 n ^ 2) (Nat.clog 2 n ^ 2) := by
  refine (mapInSizeDepth_sort.apply ⟨n - k, by omega⟩).congr fun x => ?_
  obtain ⟨σ, hσ⟩ := sort_perm id x
  rw [sorted_eq_threshold (y := Batcher.sort id x) (sort_monotone id x), hσ]
  simp only [threshold, Nat.sub_sub_self high, ones_eq_card, decide_eq_decide]
  rw [show #{i | (x ∘ σ) i = true} = #{i | x i = true} from card_equiv σ (by simp)]

end Majority.Sorting
