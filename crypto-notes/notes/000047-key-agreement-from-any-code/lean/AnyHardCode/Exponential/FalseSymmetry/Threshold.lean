import Shared.Complexity.Circuit.Majority
import Shared.Complexity.Circuit.Numbers
import Shared.Probability.Concentration.Hoeffding

/-! # Comparing an acceptance probability with a threshold

An acceptance probability can only be estimated. But if it takes few values, some threshold is far from all of them, and
then one fixed sample of coins tells exactly on which side of the threshold it lies. -/

noncomputable section
namespace AnyHardCode
open Complexity Finset

/-- An interval that is long compared with the number of values has a point far from all of them. -/
theorem exists_far_threshold (V : Finset ℝ) {u v ε : ℝ} (pos : 0 < ε) (long : 2 * (#V + 1) * ε ≤ |u - v|) :
    ∃ θ, ¬(θ ≤ u ↔ θ ≤ v) ∧ ∀ z ∈ V, ε ≤ |z - θ| := by
  wlog le : u ≤ v
  · obtain ⟨θ, apart, far⟩ := this V pos (abs_sub_comm u v ▸ long) (le_of_not_ge le)
    exact ⟨θ, fun h => apart h.symm, far⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)] at long
  -- Cut it into cells of width `2 ε`, and take the middle of an empty cell.
  obtain ⟨j, hj, empty⟩ := exists_mem_notMem_of_card_lt_card (s := V.image fun z => ⌊(z - u) / (2 * ε)⌋₊) (t := Iic #V)
    (card_image_le.trans_lt (by simp))
  have low : 0 ≤ j * ε := by positivity
  have high : j * ε ≤ #V * ε := by grw [mem_Iic.1 hj]
  refine ⟨u + (2 * j + 1) * ε, fun h => by linarith [h.2 (by linarith)], fun z hz => not_lt.1 fun near => empty ?_⟩
  rw [abs_lt] at near
  exact mem_image.2 ⟨z, hz, Nat.floor_eq_on_Ico _ _
    ⟨(le_div_iff₀ (by positivity)).2 (by linarith), (div_lt_iff₀ (by positivity)).2 (by linarith)⟩⟩

variable {W : Type} [Bits W] {T b : ℕ}

/-- A threshold of `2^b` bits takes nearly linear size: count in binary, and compare. -/
theorem hasCirc_le_card {C : Fin (2 ^ b) → W → F2} (hC : ∀ i, HasCirc (C i) T) (t : ℕ) :
    HasCirc (fun w => decide (t ≤ #{i | C i w = 1})) (2 ^ b * (T + (b + 5) ^ 2)) := by
  have count := hasCirc_bin_card univ (fun i _ => hC i) (b + 2)
  have compare := (hasCirc_num_lt _).comp (count.prodMk ((IsProj.const (bin (b + 2) (min t (2 ^ b + 1)))).hasCirc (s := 0)))
  refine (compare.not.congr fun w => decide_eq_decide.2 ?_ |>.trans decide_not).mono ?_
  · have most : #{i | C i w = 1} ≤ 2 ^ b := card_finset_fin_le _
    have fits : 2 ^ b + 1 < 2 ^ (b + 2) := by grind
    rw [num_bin (by omega), num_bin (by omega)]
    omega
  · rw [card_fin]
    nlinarith [b.two_pow_pos]

/-- Let `test ξ` be decided by a circuit of size `T` for all coins `ξ`, on inputs that stand for one of `2^B` cases. If its
probability is never within `ε` of `θ`, then about `B / ε²` of these circuits decide on which side it lies. -/
theorem exists_threshold_circuit {Ξ Y : Type} [Fintype Y] (ρ : Law Ξ) {view : W → Y → Prop} {test : Y → Ξ → Prop}
    {θ ε : ℝ} {B : ℕ} (circuits : ∀ ξ, ∃ C : W → F2, HasCirc C T ∧ ∀ w y, view w y → (C w = 1 ↔ test y ξ))
    (pos : 0 < ε) (far : ∀ y, ε ≤ |ρ.pr (test y) - θ|) (few : Fintype.card Y ≤ 2 ^ B) (enough : B + 1 ≤ 2 ^ b * ε ^ 2) :
    ∃ D : W → F2, HasCirc D (2 ^ b * (T + (b + 5) ^ 2)) ∧ ∀ w y, view w y → (D w = 1 ↔ θ ≤ ρ.pr (test y)) := by
  classical
  choose C hC right using circuits
  obtain ⟨ξ, -, close⟩ := ρ.exists_sample_forall_abs_lt (Fin (2 ^ b)) (univ : Finset Y)
      (fun y ξ => if test y ξ then 1 else 0) (l := 0) (u := 1) (fun _ _ _ => by split_ifs <;> norm_num) pos.le <| by
    have card : (Fintype.card Y : ℝ) * 2 ≤ Real.exp (B + 1) := calc
      (Fintype.card Y : ℝ) * 2 ≤ 2 ^ (B + 1) := by exact_mod_cast Nat.mul_le_mul_right 2 few
      _ ≤ Real.exp (B + 1) := by grw [Real.exp_one_gt_two, Real.exp_one_pow, Nat.cast_succ]
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    rw [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    refine card.trans_lt (Real.exp_lt_exp.2 ?_)
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, sub_zero, one_pow, div_one]
    linarith
  refine ⟨_, hasCirc_decide.1 (hasCirc_le_card (fun i => hC (ξ i)) ⌈θ * 2 ^ b⌉₊), fun w y h => ?_⟩
  have near : |#{i | C (ξ i) w = 1} / (2 : ℝ) ^ b - ρ.pr (test y)| < ε := by
    simpa [right _ w y h, Law.pr] using close y (mem_univ y)
  rw [one_ne_zero.ite_eq_left_iff, Nat.ceil_le, ← le_div_iff₀ (by positivity)]
  obtain ⟨low, high⟩ := abs_lt.1 near
  rcases le_abs.1 (far y) with below | above <;> constructor <;> intro <;> linarith

end AnyHardCode
