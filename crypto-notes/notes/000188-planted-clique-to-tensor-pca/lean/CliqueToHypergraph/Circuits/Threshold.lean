import Mathlib
import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Circuit.Numbers

/-!
# A threshold gate with real weights has a small Boolean circuit

This is the only place where real numbers are turned into bits. It replaces the rounding argument of Section 5.5, and it
is exact. The weights are first replaced by integers of polynomially many digits that define the same function
(Muroga's theorem, proved here as Frank and Tardos do, by repeated simultaneous approximation).
-/

namespace CliqueToHypergraph

open Complexity Finset

variable {ι : Type} [Fintype ι]

open MeasureTheory in
/-- Simultaneous approximation, which is Dirichlet's theorem on a torus. -/
theorem exists_simultaneous_approximation (b : ι → ℝ) (m : ℕ) :
    ∃ (q : ℕ) (p : ι → ℤ), 0 < q ∧ q ≤ (m + 1) ^ Fintype.card ι ∧ ∀ i, |q * b i - p i| ≤ 1 / (m + 1) := by
  have arc : volume (Metric.closedBall (0 : UnitAddCircle) (1 / (m + 1) / 2)) = (m + 1 : ENNReal)⁻¹ := by
    rw [AddCircle.volume_closedBall, mul_div_cancel₀ _ two_ne_zero, min_eq_right (div_le_self zero_le_one (by simp)),
      one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_cast
  obtain ⟨q, ⟨pos, small⟩, near⟩ := NormedAddCommGroup.exists_norm_nsmul_le (μ := .pi fun _ => volume)
    (fun i => (b i : UnitAddCircle)) (n := (m + 1) ^ Fintype.card ι) (by positivity) (1 / (m + 1)) <| by
      rw [Measure.pi_closedBall _ _ (by positivity)]
      simp only [Pi.zero_apply, arc, succ_nsmul]
      exact le_add_right (by simp [Measure.pi_univ, ← mul_pow, ENNReal.mul_inv_cancel])
  refine ⟨q, fun i => round (q * b i), pos, small, fun i => ?_⟩
  have := (norm_le_pi_norm _ i).trans near
  rwa [Pi.smul_apply, ← AddCircle.coe_nsmul, UnitAddCircle.norm_eq, nsmul_eq_mul] at this

/-- After scaling, real weights are small integers plus a remainder that is tiny and has smaller support. -/
private theorem exists_integer_part (a : ι → ℝ) (j : ι) (hj : a j ≠ 0) (largest : ∀ i, |a i| ≤ |a j|) :
    ∃ (c : ℝ) (p : ι → ℤ), 0 < c ∧ (∀ i, |p i| ≤ (Fintype.card ι + 1) ^ Fintype.card ι) ∧
      (∀ S : Finset ι, |∑ i ∈ S, (c * a i - p i)| < 1) ∧ ∀ i, a i = 0 ∨ i = j → c * a i - p i = 0 := by
  have pos := abs_pos.2 hj
  obtain ⟨q, p, hq, small, near⟩ := exists_simultaneous_approximation (fun i => a i / |a j|) (Fintype.card ι)
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have tiny (S : Finset ι) : |∑ i ∈ S, (q / |a j| * a i - p i)| < 1 := by
    simp only [div_mul_eq_mul_div, mul_div_assoc]
    refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum fun i _ => near i).trans_lt ?_)
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_succ_of_le (card_le_univ S)
  have near₁ (i : ι) : |q / |a j| * a i - p i| < 1 := by simpa only [sum_singleton] using tiny {i}
  refine ⟨q / |a j|, p, div_pos hq pos, fun i => ?_, tiny, fun i hi => ?_⟩
  · have le : |q / |a j| * a i| ≤ q := by
      rw [abs_mul, abs_of_pos (div_pos hq pos), div_mul_eq_mul_div, div_le_iff₀ pos]
      exact mul_le_mul_of_nonneg_left (largest i) hq.le
    obtain ⟨_, _⟩ := abs_le.1 le
    obtain ⟨_, _⟩ := abs_lt.1 (near₁ i)
    have : |(p i : ℝ)| < q + 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have : |p i| < q + 1 := by exact_mod_cast this
    exact (Int.lt_add_one_iff.1 this).trans (by exact_mod_cast small)
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, q / |a j| * a i = z := by
      rcases hi with h | rfl
      · exact ⟨0, by simp [h]⟩
      rcases abs_choice (a i) with h | h <;> rw [h]
      · exact ⟨q, by push_cast; field_simp⟩
      · exact ⟨-q, by push_cast; field_simp⟩
    have : |z - p i| < 1 := by exact_mod_cast hz ▸ near₁ i
    rw [hz, sub_eq_zero.1 (Int.abs_lt_one_iff.1 this), sub_self]

/-- **Muroga's theorem.** Real weights can be replaced by integers of polynomially many digits. -/
theorem exists_integer_weights (T : Finset ι) (a : ι → ℝ) (ha : ∀ i ∉ T, a i = 0) :
    ∃ w : ι → ℤ, (∀ i, |w i| ≤ ((Fintype.card ι + 2) ^ (Fintype.card ι + 1)) ^ T.card) ∧
      ∀ S : Finset ι, 0 < ∑ i ∈ S, a i ↔ 0 < ∑ i ∈ S, w i := by
  classical
  induction T using Finset.strongInduction generalizing a with | H T ih => ?_
  have hS (S : Finset ι) : (S.card : ℤ) ≤ Fintype.card ι := Nat.cast_le.2 (card_le_univ S)
  by_cases zero : ∀ i, a i = 0
  · exact ⟨fun _ => 0, fun _ => abs_zero.trans_le (pow_nonneg (pow_nonneg (by omega) _) _), by simp [zero]⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 zero
  obtain ⟨j, -, largest⟩ := exists_max_image univ (fun i => |a i|) ⟨i₀, mem_univ _⟩
  have hj : a j ≠ 0 := abs_pos.1 ((abs_pos.2 hi₀).trans_le (largest i₀ (mem_univ _)))
  have hjT : j ∈ T := not_not.1 fun h => hj (ha j h)
  obtain ⟨c, p, hc, hp, tiny, vanishes⟩ := exists_integer_part a j hj fun i => largest i (mem_univ _)
  obtain ⟨w, hw, same⟩ := ih (T.erase j) (erase_ssubset hjT) (fun i => c * a i - p i) fun i hi =>
    vanishes i (by by_cases h : i = j; exacts [.inr h, .inl (ha i fun hT => hi (mem_erase.2 ⟨h, hT⟩))])
  rw [← card_erase_add_one hjT, pow_succ _ (T.erase j).card]
  clear ih
  generalize Fintype.card ι = d at *
  have hB : (1 : ℤ) ≤ ((d + 2) ^ (d + 1)) ^ (T.erase j).card := one_le_pow₀ (one_le_pow₀ (by omega))
  generalize (((d : ℤ) + 2) ^ (d + 1)) ^ (T.erase j).card = B at *
  have hdB : 0 ≤ d * B := mul_nonneg (by omega) (by omega)
  -- The integer part decides unless it sums to zero, so it gets a weight that the remainder cannot outweigh.
  refine ⟨fun i => (d * B + 1) * p i + w i, fun i => ?_, fun S => ?_⟩
  · have hp : |p i| ≤ (d + 2) ^ d := (hp i).trans (pow_le_pow_left₀ (by omega) (by omega) _)
    have one : (1 : ℤ) ≤ (d + 2) ^ d := one_le_pow₀ (by omega)
    calc |(d * B + 1) * p i + w i| ≤ (d * B + 1) * |p i| + |w i| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (by omega)])
      _ ≤ (d * B + B) * (d + 2) ^ d + B * (d + 2) ^ d :=
          add_le_add (mul_le_mul (by omega) hp (abs_nonneg _) (by omega))
            ((hw i).trans (le_mul_of_one_le_right (by omega) one))
      _ = _ := by ring
  · have light : |∑ i ∈ S, w i| ≤ d * B := (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun i _ => hw i).trans <| by
      rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hS S) (by omega)
    have tiny := tiny S
    have same := same S
    rw [sum_sub_distrib, ← mul_sum, ← Int.cast_sum] at tiny same
    rw [sum_add_distrib, ← mul_sum, ← mul_pos_iff_of_pos_left hc]
    generalize ∑ i ∈ S, p i = z at *
    obtain ⟨_, _⟩ := abs_lt.1 tiny
    obtain ⟨_, _⟩ := abs_le.1 light
    obtain h | rfl | h : z ≤ -1 ∨ z = 0 ∨ 1 ≤ z := by omega
    · have : (z : ℝ) ≤ -1 := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ d * B + 1 by omega)
      exact iff_of_false (by linarith) (by omega)
    · simpa using same
    · have : (1 : ℝ) ≤ z := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ d * B + 1 by omega)
      exact iff_of_true (by linarith) (by omega)

/-- Adding up, in `b` binary digits, the weights of the inputs that are set. -/
theorem hasCirc_weighted_sum (b : ℕ) (w : ι → ℕ) (T : Finset ι) :
    HasCirc (fun x : ι → Bool => bin b (∑ i ∈ T, if x i then w i else 0)) (T.card * (8 * b)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (IsProj.const (bin b 0)).hasCirc
  | insert i T hi ih =>
    have term := HasCirc.ifThenElse (p := fun x : ι → Bool => x i = true) (u := 0) (s := 0) (t := 0)
      ((IsProj.apply i).hasCirc.congr (by simp)) (IsProj.const (bin b (w i))).hasCirc (IsProj.const (bin b 0)).hasCirc
    have low : IsProj fun (z : Fin (b + 1) → F2) (j : Fin b) => z j.castSucc := by fun_prop
    refine ((low.comp_circ ((hasCirc_num_add b).comp (term.prodMk ih))).congr fun x => ?_).mono ?_
    · show _ = bin b _
      rw [sum_insert hi, ← apply_ite (bin b), num_bin_eq_mod, num_bin_eq_mod, ← bin_mod, Nat.add_mod, bin_mod]
    · simp only [card_insert_of_notMem hi, len_fun, len_F2, Fintype.card_fin, Nat.succ_mul]
      omega

/-- A threshold gate with `d` inputs and any real weights has a Boolean circuit of size `O(d⁴)`. -/
theorem hasCirc_threshold (a : ι → ℝ) :
    HasCirc (fun x : ι → Bool => decide (0 < ∑ i, if x i then a i else 0)) (16 * (Fintype.card ι + 2) ^ 4) := by
  obtain ⟨w, small, same⟩ := exists_integer_weights univ a (by simp)
  rw [card_univ] at small
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card ι = d := ⟨_, rfl⟩
  rw [hd] at small
  have fits (u : ι → ℤ) (hu : ∀ i, |u i| = |w i|) (x : ι → Bool) :
      (∑ i, if x i then (u i).toNat else 0) < 2 ^ (d + 2) ^ 3 :=
    calc _ ≤ ∑ _i : ι, ((d + 2) ^ (d + 1)) ^ d := sum_le_sum fun i _ => by
          split_ifs
          · exact Int.toNat_le.2 (by push_cast; exact (le_abs_self _).trans ((hu i).trans_le (small i)))
          · exact Nat.zero_le _
      _ < (d + 2) * ((d + 2) ^ (d + 1)) ^ d := by
          rw [sum_const, card_univ, hd, smul_eq_mul]
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = (d + 2) ^ ((d + 1) * d + 1) := by rw [← pow_mul, pow_succ, mul_comm]
      _ ≤ (2 ^ (d + 2)) ^ (d + 2) ^ 2 :=
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
            (Nat.pow_le_pow_right (by positivity) (by nlinarith only))
      _ = _ := by rw [← pow_mul, ← pow_succ']
  refine (((hasCirc_num_lt ((d + 2) ^ 3)).comp ((hasCirc_weighted_sum _ (fun i => (-w i).toNat) univ).prodMk
    (hasCirc_weighted_sum _ (fun i => (w i).toNat) univ))).congr fun x => ?_).mono ?_
  · simp only [num_bin (fits _ (fun _ => abs_neg _) x), num_bin (fits w (fun _ => rfl) x), decide_eq_decide]
    rw [← sum_filter, ← sum_filter, ← sum_filter, same, ← Nat.cast_lt (α := ℤ), Nat.cast_sum, Nat.cast_sum,
      ← sub_pos (a := ∑ _ ∈ _, ((_ : ℕ) : ℤ)), ← sum_sub_distrib]
    simp only [Int.toNat_sub_toNat_neg]
  · rw [card_univ, hd, pow_succ _ 3]
    generalize (d + 2) ^ 3 = b
    nlinarith only [Nat.zero_le b]

end CliqueToHypergraph
