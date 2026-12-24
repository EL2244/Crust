import AffineExtractors.Ladder.Time
import AffineExtractors.Pattern

/-!
# Extractors for dimension `n ^ 0.9`

The extractor of Theorem 8.5 is the lowest rung of the ladder for `T ≈ 6n/k`. By inequality (8.3) it has at least `16 m`
copies, so by Corollary 8.3 its outputs at `x` and at `x + d` are jointly close to uniform.
-/

namespace AffineExtractors

open Complexity Module

variable {n k m T : ℕ}

/-- If a pair is close to uniform, then its first member is close to uniform given the second. -/
theorem uniformGiven_of_close_pair {Ω : Type*} {X : Law Ω} {A Z : Ω → BitString m} {ε : ℝ}
    (h : Close ε (X.map fun x => (A x, Z x)) (unif _)) : X.UniformGiven A Z (2 * ε) := by
  have second : Close ε (X.map Z) (unif _) := by
    simpa only [Law.map_map, unif_map, law_snd (Ξ := BitString m) fun z : BitString m => z, law_id] using h.map (·.2)
  rw [← unif_prod_unif] at h
  exact (h.trans ((Close.refl _).prod second.symm)).mono (by linarith)

/-- The polynomial is explicit: one machine computes the first `m` coordinates of `P`, given `m`, `T` and `R`. -/
theorem explicit_rung : Explicit fun n (p : ℕ × ℕ × ℕ) => rung (l := n) p.1 p.2.1 p.2.2 := by
  unfold Explicit
  polytime

/-- A rung with `16 m` copies is a directional extractor. -/
theorem rung_directional {R : ℕ} (hT : 3 ≤ T) (hR : 7 * T * (T + 1) ≤ R) (pos : 0 < m)
    (enough : 16 * m ≤ copies (nextPrime n) T R) (dimension : 3 * nextPrime n ≤ T * k) :
    IsDirectionalExtractor k (2 ^ (-m : ℝ)) (rung (l := n) m T R) := fun x₀ U hU d hd => by
  have short : m ≤ nextPrime n := by
    have : copies (nextPrime n) T R ≤ nextPrime n := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    omega
  have admissible := Admissible.of_prime (prime_nextPrime n) hT hR (by omega)
  have pad := resize_injective (le_nextPrime n)
  have joint := (many_output_bits _ T R m (primeField n) ⟨Fin.castLE short, Fin.castLE_injective short⟩
    (resize _ x₀) (resize _ d) (U.map (resize _)) admissible
    (by rw [Submodule.finrank_map_of_injective pad]; exact dimension.trans (Nat.mul_le_mul_left T hU))
    ((map_ne_zero_iff _ pad).2 hd)).2 enough
  have error : (2 : ℝ) ^ (-m : ℝ) = 2 * 2 ^ (-(m + 1 : ℝ)) := by
    rw [mul_comm, ← Real.rpow_add_one two_ne_zero, neg_add, neg_add_cancel_right]
  rw [← affineSource_map, Law.map_map] at joint
  refine error ▸ uniformGiven_of_close_pair ?_
  simp only [rung, map_add, fun y => funext (resize_of_le short y)]
  exact joint

/-- Inequality (8.3) for `T ≤ 7n/k`. -/
theorem enough_copies {N : ℕ} (hT : 3 ≤ T) (pos : 0 < n) (le : n ≤ N) (small : T * k ≤ 7 * n)
    (hm : m ≤ (16 * 2 ^ 21 * 7 ^ (9.65 : ℝ))⁻¹ * n * (k / n : ℝ) ^ (9.65 : ℝ)) :
    16 * m ≤ copies N T (7 * T * (T + 1)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have ratio : (k / n : ℝ) ≤ 7 / T := by rw [div_le_div_iff₀ hn hT', mul_comm]; exact_mod_cast small
  have bound : 16 * (m : ℝ) ≤ N / (2 ^ 21 * (T : ℝ) ^ (9.65 : ℝ)) :=
    calc 16 * (m : ℝ) ≤ 16 * ((16 * 2 ^ 21 * 7 ^ (9.65 : ℝ))⁻¹ * N * (7 / T : ℝ) ^ (9.65 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (hm.trans ?_) (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.2 le) (by positivity))
            (Real.rpow_le_rpow (by positivity) ratio (by norm_num)) (by positivity) (by positivity)
      _ = _ := by rw [Real.div_rpow (by norm_num) hT'.le]; field_simp
  have := many_copies N T hT
  exact Nat.le_of_lt_add_one (Nat.cast_lt (α := ℝ).1 (by push_cast; linarith))

/-- The choice `T = ⌊6n/k⌋ + 1`. -/
theorem choice_of_T (pos : 0 < k) (le : k ≤ n) :
    3 ≤ 6 * n / k + 1 ∧ 6 * n ≤ (6 * n / k + 1) * k ∧ (6 * n / k + 1) * k ≤ 7 * n := by
  have := Nat.div_add_mod' (6 * n) k
  have := Nat.mod_lt (6 * n) pos
  exact ⟨Nat.succ_le_succ ((Nat.le_div_iff_mul_le pos).2 (by omega)), by rw [add_mul]; omega⟩

/-- **Theorem 8.5.** -/
theorem directional_extractor : DirectionalExtractor := by
  let T (n k : ℕ) := 6 * n / k + 1
  refine ⟨(16 * 2 ^ 21 * 7 ^ (9.65 : ℝ))⁻¹, fun n km => rung km.2 (T n km.1) (7 * T n km.1 * (T n km.1 + 1)),
    by positivity, by simp only [Explicit, T]; polytime, fun n k m pos le hm => ?_⟩
  have hk : 0 < k := Nat.pos_of_ne_zero fun zero => by
    rw [zero, Nat.cast_zero, zero_div, Real.zero_rpow (by norm_num), mul_zero] at hm
    exact hm.not_gt (Nat.cast_pos.2 pos)
  obtain ⟨three, large, small⟩ := choice_of_T hk le
  exact rung_directional three le_rfl pos (enough_copies three (hk.trans_le le) (le_nextPrime n) small hm)
    (large.trans' (by have := nextPrime_le (hk.trans_le le); omega))

/-- For prime `n` no padding is needed, and `n (k/n) ^ 9.65 ≥ n ^ 0.035` when `k ≥ n ^ 0.9`. -/
theorem polynomial_alone : PolynomialAlone := by
  refine ⟨(16 * 2 ^ 21 * 7 ^ (9.65 : ℝ))⁻¹, by positivity, fun n k m 𝕃 position prime hk le hm x₀ U hU => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 prime.pos
  obtain ⟨three, large, small⟩ := choice_of_T (Nat.cast_pos.1 ((Real.rpow_pos_of_pos hn _).trans_le hk)) le
  generalize 6 * n / k + 1 = T at three large small ⊢
  obtain rfl | pos := m.eq_zero_or_pos
  · exact (close_one _ _).mono (by simp)
  have exponent : (n : ℝ) ^ (0.035 : ℝ) = n * ((n : ℝ) ^ (0.9 : ℝ) / n) ^ (9.65 : ℝ) := by
    rw [← Real.rpow_sub_one hn.ne', ← Real.rpow_mul hn.le, mul_comm (n : ℝ), ← Real.rpow_add_one hn.ne']
    norm_num
  have enough := enough_copies three prime.pos le_rfl small (hm.trans (by rw [exponent, ← mul_assoc]; gcongr))
  have close := (many_output_bits n T _ m 𝕃 position x₀ 1 U (.of_prime prime three le_rfl (by omega))
    (le_trans (by omega) (Nat.mul_le_mul_left T hU)) fun h => one_ne_zero (congrFun h ⟨0, prime.pos⟩)).1 (by omega)
  refine close.1.mono (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ((le_div_iff₀' (by norm_num)).2 ?_)))
  exact_mod_cast enough.trans' (by omega)

end AffineExtractors
