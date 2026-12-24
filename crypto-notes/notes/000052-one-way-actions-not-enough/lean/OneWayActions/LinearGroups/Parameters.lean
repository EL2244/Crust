import OneWayActions.LinearGroups.TwoSidedTower
import OneWayActions.LinearGroups.EasySubgroups

/-!
# The parameters for Theorem 6.1(b)

The kernels must have dimension `Ω(n)` for the hardness to be exponential, and must be small enough for the patterns to
fit. We make no effort to get good constants.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open MatrixGroups
open Matrix.SpecialLinearGroup (toGL)
open Fintype (card)

/-- The dimension of the kernels at the top of the tower. It is at least 6, unless it is 0 and the tower has no height. -/
def kernelDim (n : ℕ) : ℕ := 6 * (n / 96000)

/-- The hardness that we prove, over the field `F`. -/
def hardness (F : Type) [Fintype F] (n : ℕ) : ℝ := card F ^ (n / 2000000 : ℝ)

variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {e n : ℕ}

theorem hardness_pos : 0 < hardness F n := Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _

/-- There are far fewer vectors with two nonzero coordinates than there are in a subspace of dimension `3 n / 4`. -/
theorem few_sparse_vectors (large : 96000 ≤ n) : n ^ 2 * card F ≤ 2 * card F ^ (3 * n / 4) := by
  have linear : n ≤ card F ^ (n / 8 + 3) := by
    refine le_trans (b := 2 ^ (n / 8 + 3)) ?_ (Nat.pow_le_pow_left Fintype.one_lt_card _)
    have := Nat.lt_two_pow_self (n := n / 8)
    rw [pow_add]
    omega
  calc n ^ 2 * card F ≤ (card F ^ (n / 8 + 3)) ^ 2 * card F := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left linear 2)
    _ = card F ^ ((n / 8 + 3) * 2 + 1) := by rw [← pow_mul, ← pow_succ]
    _ ≤ card F ^ (3 * n / 4) := Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ ≤ 2 * card F ^ (3 * n / 4) := Nat.le_mul_of_pos_left _ two_pos

/-- **The tower misses every subgroup whose copy lies in an easy subgroup.** -/
theorem misses_of_isEasy [Algebra F E] (degree : e = 1 ∨ e = 2) (size : card E = card F ^ e) (C : Copy E F (n / e) n)
    {H : Subgroup (GL (Fin n) F)} (easy : IsEasy H) {K : Subgroup SL(n / e, E)}
    (sub : ∀ g ∈ K, C.embed g ∈ H) : (twoSidedTower E (n / e) (kernelDim n)).Misses K := by
  by_cases! large : 96000 ≤ n
  · have thin : IsThin (K.map toGL) (2 * card F ^ (3 * n / 4)) :=
      (C.isThin_of_isEasy easy (few_sparse_vectors large)).mono (Subgroup.map_le_iff_le_comap.2 sub) le_rfl
    have fits : 6 ≤ kernelDim n ∧ 8000 * kernelDim n ≤ n / e ∧ 6 + 3 * n / 4 ≤ e * (n / e - 2 * kernelDim n) := by
      unfold kernelDim
      rcases degree with rfl | rfl <;> omega
    refine misses_twoSidedTower thin fits.1 fits.2.1 ?_
    calc 32 * (2 * card F ^ (3 * n / 4)) = 2 ^ 6 * card F ^ (3 * n / 4) := by ring
      _ ≤ card F ^ 6 * card F ^ (3 * n / 4) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Fintype.one_lt_card 6)
      _ ≤ _ := by rw [size, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right Fintype.card_pos fits.2.2
  · intro j pos low
    rw [height_twoSidedTower, kernelDim, Nat.div_eq_of_lt large, Nat.mul_zero, pow_zero, Nat.log_one_right] at low
    omega

omit [Field E] in
/-- The classes at the top of the tower are much larger than the hardness. -/
theorem hardness_le (degree : e = 1 ∨ e = 2) (size : card E = card F ^ e) (large : 2000000 ≤ n) {k : ℕ} (le : k ≤ 101) :
    2 * hardness F n ^ k ≤ card E ^ (kernelDim n - 1) := by
  have two : (2 : ℝ) ≤ card F := by exact_mod_cast Fintype.one_lt_card
  have exponent : (n * k + 2000000 : ℝ) ≤ 2000000 * (e * (kernelDim n - 1) : ℕ) := by
    have := Nat.mul_le_mul_left n le
    norm_cast
    unfold kernelDim
    rcases degree with rfl | rfl <;> omega
  rw [hardness, size, Nat.cast_pow, ← pow_mul]
  generalize (card F : ℝ) = q at two
  have pos : 0 < q := by linarith
  calc 2 * (q ^ (n / 2000000 : ℝ)) ^ k ≤ q * (q ^ (n / 2000000 : ℝ)) ^ k := by gcongr
    _ = q ^ (n / 2000000 * k + 1 : ℝ) := by rw [Real.rpow_add_one pos.ne', Real.rpow_mul_natCast pos.le, mul_comm]
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_natCast _ _)

/-- So the tower is high enough for that hardness. -/
theorem hardness_le_height (degree : e = 1 ∨ e = 2) (size : card E = card F ^ e) (large : 2000000 ≤ n) :
    hardness F n ^ 101 ≤ 2 ^ (twoSidedTower E (n / e) (kernelDim n)).height := by
  have log : card E ^ (kernelDim n - 1) ≤ 2 * 2 ^ Nat.log 2 (card E ^ kernelDim n) :=
    (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le _ _)).trans
      ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans_eq (pow_succ' _ _))
  rw [height_twoSidedTower]
  exact le_of_mul_le_mul_left ((hardness_le degree size large le_rfl).trans (by exact_mod_cast log)) two_pos

end OneWayActions.LinearGroups
