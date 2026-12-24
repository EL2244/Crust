import TensorIsomorphism.Tensors.Moves
import TensorIsomorphism.Tensors.Schedule

/-!
# Tensors form a ladder (the proof of Theorem 8.2)

Each pass lowers the bound on the rank of Bob's sum by one. After `n` Drops the sum is zero, and the slices are visibly
dependent.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix Schedule

variable {F : GF} {n : ℕ} {f : Format}

/-! ## The conditions -/

/-- Each level keeps the bound on the rank, and one that contains a Drop lowers it. -/
theorem tensorStep_steers (mem : f ∈ formats n) (t : ℕ) :
    (tensorStep F n f).2.Steers (RankAtMost t) (RankAtMost (t - if DropsAt n f then 1 else 0)) := by
  obtain ⟨_, _, _, _, columns⟩ := mem
  by_cases cuts : n < f.n₁
  · rw [tensorStep, ite_eq_left cuts, ite_eq_right (show ¬DropsAt n f by unfold DropsAt; omega)]
    exact cut_steers (by omega)
  by_cases rows : f.n₂ < 2 * n
  · rw [tensorStep, ite_eq_right cuts, ite_eq_left rows, ite_eq_right (show ¬DropsAt n f by unfold DropsAt; omega)]
    exact row_steers.andThen (cut_steers (by omega))
  · rw [tensorStep, ite_eq_right cuts, ite_eq_right rows, ite_eq_left (show DropsAt n f by unfold DropsAt; omega)]
    exact drop_steers.andThen (col_steers.andThen (cut_steers (by omega)))

/-- The conditions on a ladder, given the preimage samplers, which `Tensors/Feasible` puts together. -/
theorem tensorLadder_valid (three : 3 ≤ n) {size : ℕ} (sampling : ∀ j < (tensorLadder F n).L,
    (tensorStep F n (tensorFormat F n j)).2.HasPreimageSampler (unif _) (unif _) (1 / F.q ^ n) size) :
    (tensorLadder F n).Valid (1 / F.q ^ n) (1 / F.q ^ n) size where
  one_le := Nat.le_add_left ..
  erases _ _ := maskTensor_erases
  invariant _ _ := maskTensor_invariant
  mask_live j _ g _ _ := maskTensor_live (t := n - drops n j) g
  top := ⟨rfl, fun _ mem => by
    obtain ⟨M : Fin n → Mat F n n, rfl⟩ := mem_support_law.1 mem
    show RankAtMost (n - drops n 0) M (unitVector 0)
    rw [drops_zero (by omega)]
    exact ⟨unitVector_ne_zero (by omega), rank_le_height _⟩⟩
  correct_child j _ := by
    have steers := tensorStep_steers (F := F) (format_mem F (by omega : 1 ≤ n) j) (n - drops n j)
    rwa [Nat.sub_sub, ← drops_succ F (by omega)] at steers
  preimage_sampling := sampling
  read := by
    obtain ⟨-, slices, rows, -, columns⟩ := format_mem F (by omega : 1 ≤ n) (tensorLadder F n).L
    have bottom : n - drops n (tensorLadder F n).L = 0 := by rw [drops_length F (by omega), Nat.sub_self]
    have room := Nat.mul_le_mul (three.trans rows) columns.ge
    exact ⟨fun _ _ live => SumHas.dependent ⟨live.1, rank_eq_zero_iff.1 (Nat.le_zero.1 (live.2.trans_eq bottom))⟩,
      pr_dependent_le (by simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]; omega),
      F.inv_pow_le_half (by omega)⟩

/-! ## The counts -/

theorem tensorLadder_length (pos : 1 ≤ n) : (tensorLadder F n).L + n = n ^ 3 + n ^ 2 + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show m * ((m + 1) ^ 2 + (m + 1)) + (m + 1) ^ 2 + 1 + (m + 1) = _
  ring

/-- A level has `n (q + 1)` children if it contains a Drop, and `q + 1` otherwise. -/
theorem tensorStep_children (mem : f ∈ formats n) :
    Fintype.card (tensorStep F n f).2.Child = (F.q + 1) * (1 + (n - 1) * if DropsAt n f then 1 else 0) := by
  obtain ⟨_, _, _, _, columns⟩ := mem
  by_cases cuts : n < f.n₁
  · rw [tensorStep, ite_eq_left cuts, ite_eq_right (show ¬DropsAt n f by unfold DropsAt; omega)]
    exact show Fintype.card (Ratio F) = _ by simp
  by_cases rows : f.n₂ < 2 * n
  · rw [tensorStep, ite_eq_right cuts, ite_eq_left rows, ite_eq_right (show ¬DropsAt n f by unfold DropsAt; omega)]
    exact show Fintype.card (Unit × Ratio F) = _ by simp
  · rw [tensorStep, ite_eq_right cuts, ite_eq_right rows, ite_eq_left (show DropsAt n f by unfold DropsAt; omega)]
    exact show Fintype.card (Position f.n₃ × Unit × Ratio F) = _ by simp [columns, mul_comm, add_comm]

theorem tensorLadder_children (pos : 1 ≤ n) :
    (tensorLadder F n).D = (F.q + 1) * ((tensorLadder F n).L - n + n ^ 2) := by
  have upTo (L : ℕ) : ∑ j : Fin L, Fintype.card (tensorStep F n (tensorFormat F n j)).2.Child =
      (F.q + 1) * (L + (n - 1) * drops n L) := by
    simp only [tensorStep_children (format_mem F pos _)]
    induction L with
    | zero => simp [drops_zero pos]
    | succ L ih => rw [Fin.sum_univ_castSucc, drops_succ F pos]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring
  refine (upTo _).trans (congrArg _ ?_)
  have : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have : n ^ 2 < (tensorLadder F n).L := Nat.lt_succ_of_le (Nat.le_add_left ..)
  rw [drops_length F pos, Nat.sub_one_mul, ← sq]
  omega

theorem tensorLadder_formats (two : 2 ≤ n) : tensorFormat F n '' Set.Icc 1 (tensorLadder F n).L = formats n := by
  refine subset_antisymm (Set.image_subset_iff.2 fun j _ => format_mem F (by omega) j) fun f mem => ?_
  obtain ⟨j, ⟨one, le⟩, eq⟩ := exists_level F (by omega) mem
  exact ⟨j, ⟨one, le_add_right (le_add_right (le.trans (Nat.le_mul_of_pos_left _ (by omega))))⟩, eq⟩

end TensorIsomorphism
