import FourierGrowth.Definitions
import Shared.Probability.Fourier.Degree
/-!
# The noisy norm

It is a seminorm, it bounds every level of the Fourier spectrum, and it can be computed one variable at a time
(`noisyNorm_succ`). Nothing here depends on the degree.
-/
namespace FourierGrowth
open Finset Cube

variable {ι κ : Type} [Fintype ι] [Fintype κ] {ρ ρ' : ℝ} (F G : (ι → Bool) → ℝ)

/-! ## A seminorm -/

/-- More noise gives a smaller norm. -/
theorem noisyNorm_mono (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') : noisyNorm ρ F ≤ noisyNorm ρ' F :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ h _) (abs_nonneg _)

@[simp] theorem noisyNorm_const (c : ℝ) : noisyNorm ρ (fun _ : ι → Bool => c) = |c| := by
  classical
  simp [noisyNorm, coeff_const, apply_ite abs]

theorem noisyNorm_const_mul (c : ℝ) : noisyNorm ρ (fun x => c * F x) = |c| * noisyNorm ρ F := by
  simp only [noisyNorm, coeff_const_mul, abs_mul, mul_sum, mul_left_comm]

theorem noisyNorm_neg : noisyNorm ρ (fun x => -F x) = noisyNorm ρ F := by
  simp only [noisyNorm, coeff_neg, abs_neg]

theorem noisyNorm_add_le (hρ : 0 ≤ ρ) : noisyNorm ρ (fun x => F x + G x) ≤ noisyNorm ρ F + noisyNorm ρ G := by
  simp only [noisyNorm, coeff_add, ← sum_add_distrib, ← mul_add]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hρ _)

theorem noisyNorm_sub_le (hρ : 0 ≤ ρ) : noisyNorm ρ (fun x => F x - G x) ≤ noisyNorm ρ F + noisyNorm ρ G := by
  simpa only [noisyNorm_neg, sub_eq_add_neg] using noisyNorm_add_le F (fun x => -G x) hρ

/-! ## Levels -/

/-- The second form of equation (1.1), with level zero set apart. -/
theorem noisyNorm_eq_levels :
    noisyNorm ρ F = |(unif (ι → Bool)).ex F| + ∑ k ∈ Icc 1 (Fintype.card ι), ρ ^ k * levelL1 F k := by
  have levels : range (Fintype.card ι + 1) = insert 0 (Icc 1 (Fintype.card ι)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have level (k : ℕ) : ∑ S ∈ univ.powersetCard k, ρ ^ S.card * |coeff F S| = ρ ^ k * levelL1 F k := by
    rw [levelL1, mul_sum]
    exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2]
  rw [noisyNorm, ← sum_levels, levels, sum_insert (by simp)]
  simp [level]

/-- The norm bounds every level. -/
theorem levelL1_le_noisyNorm (hρ : 0 < ρ) (k : ℕ) : levelL1 F k ≤ noisyNorm ρ F * ρ⁻¹ ^ k := by
  rw [inv_pow, le_mul_inv_iff₀ (pow_pos hρ k), levelL1, sum_mul]
  calc ∑ S ∈ univ.powersetCard k, |coeff F S| * ρ ^ k
      = ∑ S ∈ univ.powersetCard k, ρ ^ S.card * |coeff F S| :=
        sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2, mul_comm]
    _ ≤ noisyNorm ρ F :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (pow_nonneg hρ.le _) (abs_nonneg _)

variable {F} in
theorem levelL1_le_of_noisyNorm_le_one (hρ : 0 < ρ) (h : noisyNorm ρ F ≤ 1) (k : ℕ) : levelL1 F k ≤ ρ⁻¹ ^ k :=
  (levelL1_le_noisyNorm F hρ k).trans (mul_le_of_le_one_left (by positivity) h)

theorem levelL1_one_sub {k : ℕ} (hk : 1 ≤ k) : levelL1 (fun x => 1 - F x) k = levelL1 F k := by
  classical
  refine sum_congr rfl fun S hS => ?_
  have nonempty : S ≠ ∅ := (card_pos.1 ((mem_powersetCard.1 hS).2 ▸ hk)).ne_empty
  rw [coeff_sub, coeff_const, ite_eq_right nonempty, zero_sub, abs_neg]

theorem levelL1_add_le (k : ℕ) : levelL1 (fun x => F x + G x) k ≤ levelL1 F k + levelL1 G k := by
  simp only [levelL1, coeff_add, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

/-! ## Renaming the variables -/

omit [Fintype ι] [Fintype κ] in
theorem chi_map (e : ι ↪ κ) (S : Finset ι) (x : κ → Bool) : chi (S.map e) x = chi S fun i => x (e i) :=
  prod_map _ _ _

theorem coeff_rename (e : ι ≃ κ) (S : Finset ι) :
    coeff (fun x : κ → Bool => F fun i => x (e i)) (S.map e.toEmbedding) = coeff F S := by
  simp only [coeff, chi_map]
  exact ex_unif_equiv (e.arrowCongr (Equiv.refl Bool)).symm fun x => F x * chi S x

theorem noisyNorm_rename (e : ι ≃ κ) : noisyNorm ρ (fun x : κ → Bool => F fun i => x (e i)) = noisyNorm ρ F := by
  refine (Fintype.sum_equiv e.finsetCongr _ _ fun S => ?_).symm
  rw [Equiv.finsetCongr_apply, coeff_rename, card_map]

/-! ## One variable at a time -/

/-- With no variables, the norm is the absolute value. -/
theorem noisyNorm_zero_vars (F : (Fin 0 → Bool) → ℝ) (x : Fin 0 → Bool) : noisyNorm ρ F = |F x| := by
  rw [show F = fun _ => F x from funext fun y => congrArg F (Subsingleton.elim y x), noisyNorm_const]

/-- A set of variables either omits or contains the first one. -/
theorem sum_finset_succ {n : ℕ} (g : Finset (Fin (n + 1)) → ℝ) :
    ∑ S, g S = ∑ S : Finset (Fin n), g (S.map (Fin.succEmb n)) +
      ∑ S : Finset (Fin n), g (insert 0 (S.map (Fin.succEmb n))) := by
  have split : (univ : Finset (Fin (n + 1))) = insert 0 (univ.map (Fin.succEmb n)) := by
    ext i
    cases i using Fin.cases <;> simp
  have others : (univ.map (Fin.succEmb n)).powerset = univ.map ⟨map (Fin.succEmb n), map_injective _⟩ := by
    ext S
    simp [subset_map_iff, eq_comm]
  rw [← powerset_univ, split, sum_powerset_insert (by simp [Fin.succ_ne_zero]), others, sum_map, sum_map]
  rfl

/-- The mean over the cube, with the first variable averaged first. -/
theorem ex_cube_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    (unif _).ex F = 1 / 2 * (unif (Fin n → Bool)).ex fun y => F (Fin.cons false y) + F (Fin.cons true y) := by
  rw [← ex_unif_equiv (Fin.consEquiv fun _ => Bool), ex_unif_pair, ex_unif_bool, Law.ex_add, one_div_mul_eq_div]
  rfl

/-- **Equations (2.1) and (5.1).** The norm of a function, from the sum and the difference of its two halves. The paper
splits on the last variable, and we split on the first. -/
theorem noisyNorm_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    noisyNorm ρ F = 1 / 2 * noisyNorm ρ (fun y : Fin n → Bool => F (Fin.cons false y) + F (Fin.cons true y)) +
      ρ / 2 * noisyNorm ρ fun y : Fin n → Bool => F (Fin.cons false y) - F (Fin.cons true y) := by
  have fresh (S : Finset (Fin n)) : 0 ∉ S.map (Fin.succEmb n) := by simp [Fin.succ_ne_zero]
  have without (S : Finset (Fin n)) : coeff F (S.map (Fin.succEmb n)) =
      1 / 2 * coeff (fun y : Fin n → Bool => F (Fin.cons false y) + F (Fin.cons true y)) S := by
    rw [coeff, ex_cube_succ]
    simp [coeff, chi_map, add_mul]
  have within (S : Finset (Fin n)) : coeff F (insert 0 (S.map (Fin.succEmb n))) =
      1 / 2 * coeff (fun y : Fin n → Bool => F (Fin.cons false y) - F (Fin.cons true y)) S := by
    rw [coeff, ex_cube_succ]
    simp [coeff, chi_insert (fresh S), chi_map, add_mul, sub_eq_add_neg]
  rw [noisyNorm, sum_finset_succ]
  simp only [noisyNorm, without, within, card_insert_of_notMem (fresh _), card_map, abs_mul,
    abs_of_pos (one_half_pos (α := ℝ)), mul_sum]
  congr 1 <;> exact sum_congr rfl fun S _ => by ring

end FourierGrowth
