import BackdooredHashes.Parameters
import BackdooredHashes.Information.Divergence

/-!
# Reprogramming is hard to spot

This file does the work of Lemma 8.4. In a round that starts with a question about `x`, the table `y` is overwritten at
the positions `S` that the distinguisher has read, to agree with `x` and the readings. Both the overwritten bits and
their replacements are nearly uniform, so the law `Y` stays close to the law `Z` (the paper's `Ỹ`) that ignores them.

The potential `drift` holds the divergence between the two, together with the extrinsic information of the read
positions, which pays for the divergence that they will add. Here `X` is the first table *without* the condition that
the answer imposes.
-/

noncomputable section
namespace BackdooredHashes
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] (P : Parameters) (X Y Z : Source I) (U S : Finset I)

/-- The total extrinsic information of the positions that have been read. -/
def exposure : ℝ := ∑ i ∈ S, extrinsic P.η X U i

/-- The part of the potential that pays for reprogramming. -/
def drift : ℝ := P.g ^ S.card / P.η * (divergence P.η Y Z U + 6 * (exposure P X U S + exposure P Y U S))

theorem exposure_nonneg : 0 ≤ exposure P X U S := by rw [exposure]; positivity

positivity_lemma exposure_nonneg

private theorem inv_le_scale (s : ℕ) : P.η⁻¹ ≤ P.g ^ s / P.η :=
  one_div P.η ▸ div_le_div_of_nonneg_right (P.one_le_g_pow s) P.η_nonneg

private theorem scale_nonneg (s : ℕ) : 0 ≤ P.g ^ s / P.η := by positivity

variable {Y Z} in
theorem drift_nonneg (within : Y.support ⊆ Z.support) : 0 ≤ drift P X Y Z U S := by
  have := divergence_nonneg P.η within U
  rw [drift]
  positivity

variable {Y Z U S} {j : I}

/-- At the start of a round nothing is predictable, so the drift is tiny. -/
theorem drift_le (few : S.card ≤ P.n) (quiet : ∀ j ∈ S, extrinsic P.η X U j ≤ P.θ ∧ extrinsic P.η Y U j ≤ P.θ) :
    drift P X Y Y U S ≤ 2 * P.η := by
  have small {X : Source I} (h : ∀ j ∈ S, extrinsic P.η X U j ≤ P.θ) : exposure P X U S ≤ P.n * P.θ :=
    (sum_le_sum h).trans (by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) P.θ_pos.le)
  rw [drift, divergence_self, zero_add]
  calc _ ≤ 7 / 6 / P.η * (6 * (P.n * P.θ + P.n * P.θ)) := by
        gcongr
        exacts [P.g_pow_le few, small fun j hj => (quiet j hj).1, small fun j hj => (quiet j hj).2]
    _ = 56 * P.ε * P.η := by rw [Parameters.θ, ← P.n_mul_η]; field_simp; ring
    _ ≤ 2 * P.η := mul_le_mul_of_nonneg_right (by linarith [P.ε_le]) P.η_nonneg

/-! ## A position that has not been read -/

theorem exposure_fix (hj : j ∈ U) (unread : j ∉ S) :
    ((symbol P.η X j).ex fun u => exposure P (restrict X j u) (U.erase j) S) = exposure P X U S :=
  (Law.ex_sum _ _ _).trans <| sum_congr rfl fun _ hi =>
    extrinsic_martingale X P.η_nonneg P.η_le_one hj (ne_of_mem_of_not_mem hi unread)

/-- By the chain rule, the drift pays for the difference between `Y` and `Z` at this position. -/
theorem drift_fix (within : Y.support ⊆ Z.support) (hj : j ∈ U) (unread : j ∉ S) :
    ((symbol P.η X j).ex fun u => (symbol P.η Y j).ex fun w =>
      drift P (restrict X j u) (restrict Y j w) (restrict Z j w) (U.erase j) S) +
      P.η⁻¹ * klDiv (symbol P.η Y j) (symbol P.η Z j) ≤ drift P X Y Z U S := by
  simp only [drift, Law.ex_const_mul, Law.ex_add, Law.ex_const, exposure_fix P _ hj unread]
  linarith [mul_le_mul_of_nonneg_left (divergence_chain P.η_nonneg P.η_le_one within hj) (scale_nonneg P S.card),
    mul_le_mul_of_nonneg_right (inv_le_scale P S.card) (klDiv_nonneg (support_symbol_mono P.η within j))]

/-! ## A position that has been read -/

theorem exposure_reveal (hj : j ∈ U) (S : Finset I) :
    (1 - P.η) * (X.ex fun x => exposure P (restrict X j (some (x j))) (U.erase j) (S.erase j)) ≤
      exposure P X U (S.erase j) := by
  simp only [exposure, Law.ex_sum, mul_sum]
  exact sum_le_sum fun i hi => extrinsic_reveal X P.η_nonneg P.η_le_one hj (ne_of_mem_erase hi)

omit [Fintype I] [DecidableEq I] in
/-- Two nearly uniform bits give nearly the same mean to any nonnegative function. -/
theorem ex_reprogrammed_le (small : |bias Y j| ≤ 1 / 2) (b : Bit) {h : Bit → ℝ} (nonneg : ∀ w, 0 ≤ h w) :
    (X.ex fun x => h (x j + b)) ≤ (1 + 2 * (|bias X j| + |bias Y j|)) * Y.ex fun y => h (y j) := by
  rw [ex_bit X j fun u => h (u + b), ex_bit Y j h, mul_sum, ← Equiv.sum_comp (Equiv.addRight b) fun w => _ * (_ * h w)]
  refine sum_le_sum fun u _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((chance_le X j u).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (le_chance Y j _) (by positivity)))) (nonneg _)
  linarith [mul_le_mul_of_nonneg_left small (add_nonneg (abs_nonneg (bias X j)) (abs_nonneg (bias Y j)))]

private theorem le_η_of_drift (within : Y.support ⊆ Z.support) (low : drift P X Y Z U S ≤ 1) :
    divergence P.η Y Z U + 6 * (exposure P X U S + exposure P Y U S) ≤ P.η := by
  have := divergence_nonneg P.η within U
  rw [← div_le_one P.η_pos, div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_right (inv_le_scale P _) (by positivity)).trans low

/-- While the drift is small, a bit that is to be overwritten can take either value. -/
theorem abs_bias_le_of_drift (within : Y.support ⊆ Z.support) (read : j ∈ S) (low : drift P X Y Z U S ≤ 1) :
    |bias Y j| ≤ 1 / 2 := by
  have own : extrinsic P.η Y U j ≤ exposure P Y U S := single_le_sum (fun i _ => extrinsic_nonneg Y P.η U i) read
  linarith [le_η_of_drift P X within low, divergence_nonneg P.η within U, exposure_nonneg P X U S, P.η_le,
    bias_sq_le_extrinsic Y P.η U j, sq_abs (bias Y j), sq_nonneg (|bias Y j| - 1 / 2)]

/-- The drift survives overwriting `yⱼ` with `xⱼ ⊕ b`, and pays for the squared bias of `yⱼ`. -/
theorem drift_reprogram (within : Y.support ⊆ Z.support) (hj : j ∈ U) (read : j ∈ S) (low : drift P X Y Z U S ≤ 1)
    (b : Bit) :
    (X.ex fun x => drift P (restrict X j (some (x j))) (restrict Y j (some (x j + b))) Z (U.erase j) (S.erase j)) +
      P.η⁻¹ * bias Y j ^ 2 ≤ drift P X Y Z U S := by
  -- `h w` is the share of the second table, after `yⱼ` is set to `w`.
  let h (w : Bit) := divergence P.η (restrict Y j (some w)) Z (U.erase j) +
    6 * exposure P (restrict Y j (some w)) (U.erase j) (S.erase j)
  have nonneg (w) : 0 ≤ h w :=
    add_nonneg (divergence_nonneg _ ((Y.support_cond_subset _).trans within) _) (by positivity)
  have split (X : Source I) : exposure P X U S = exposure P X U (S.erase j) + extrinsic P.η X U j :=
    (sum_erase_add S _ read).symm
  have βX := extrinsic_nonneg X P.η U j
  have βY := extrinsic_nonneg Y P.η U j
  -- With its own value for `yⱼ`, that share would hardly grow.
  set H := Y.ex fun y => h (y j) with hH
  have H0 : 0 ≤ H := Y.ex_nonneg _ fun _ => nonneg _
  have natural : (1 - P.η) * H ≤ divergence P.η Y Z U + extrinsic P.η Y U j + 6 * exposure P Y U (S.erase j) := by
    simp only [hH, h, Law.ex_add, Law.ex_const_mul]
    linarith [exposure_reveal P Y hj S, mul_nonneg P.η_nonneg (add_nonneg (divergence_nonneg P.η within U) βY),
      mul_le_mul_of_nonneg_left (divergence_reveal P.η within U j) (sub_nonneg.2 P.η_le_one)]
  -- The new value costs a factor that is linear in the biases, but the share is so small that their squares pay for it.
  have small : H ≤ 3 / 2 * P.η := by
    linarith [le_η_of_drift P X within low, split Y, exposure_nonneg P X U S, mul_le_mul_of_nonneg_right P.η_le H0]
  have square (a : ℝ) : 2 * |a| * H ≤ P.η * H + 3 / 2 * a ^ 2 := by
    linarith [sq_abs a, sq_nonneg (3 * |a| - 2 * H), mul_le_mul_of_nonneg_right small H0]
  have second : (X.ex fun x => h (x j + b)) ≤ (1 + 2 * P.η) * H + 3 / 2 * (bias X j ^ 2 + bias Y j ^ 2) := by
    linarith [ex_reprogrammed_le X (abs_bias_le_of_drift P X within read low) b nonneg, square (bias X j),
      square (bias Y j)]
  have first := P.le_g_mul (X.ex_nonneg _ fun _ => exposure_nonneg ..) (exposure_reveal P X hj S)
  have both : (X.ex fun x => h (x j + b)) +
      6 * (X.ex fun x => exposure P (restrict X j (some (x j))) (U.erase j) (S.erase j)) + bias Y j ^ 2 ≤
      P.g * (divergence P.η Y Z U + 6 * (exposure P X U S + exposure P Y U S)) := by
    rw [split X, split Y]
    linarith [P.mul_le_g_mul H0 natural, bias_sq_le_extrinsic X P.η U j, bias_sq_le_extrinsic Y P.η U j,
      mul_le_mul_of_nonneg_right P.one_le_g βX, mul_le_mul_of_nonneg_right P.one_le_g βY]
  simp only [h, drift, Law.ex_const_mul, Law.ex_add, ← card_erase_add_one read, pow_succ P.g,
    mul_div_right_comm] at both ⊢
  linarith [mul_le_mul_of_nonneg_left both (scale_nonneg P (S.erase j).card),
    mul_le_mul_of_nonneg_right (inv_le_scale P (S.erase j).card) (sq_nonneg (bias Y j))]

end BackdooredHashes
