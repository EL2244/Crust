import PolynomialFactoring.Zeta.PrimeIdeals

/-!
# One field cannot have as many small primes as two

The smooth count of the prime ideals is about `1` in every field, and it is decided by the ideals whose norms are small
primes. Since `1 + 1 ≠ 1`, one field cannot have as many of these as two others together.
-/

noncomputable section

namespace PolynomialFactoring

open NumberField Real
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg vonMangoldt_apply_prime)

theorem taylorWeight_nonneg (k n : ℕ) : 0 ≤ taylorWeight k n := by
  have := log_natCast_nonneg n
  unfold taylorWeight
  positivity

theorem taylorWeight_le (k : ℕ) {n : ℕ} (pos : (0 : ℝ) < n) (t : ℝ) (ht : 0 < t) :
    taylorWeight k n ≤ n ^ (t⁻¹ - 2) * t ^ k := by
  have := pow_div_factorial_le_exp _ (div_nonneg (log_natCast_nonneg n) ht.le) k
  rw [div_pow, div_right_comm, div_le_iff₀ (by positivity)] at this
  rw [rpow_sub pos, rpow_two, rpow_def_of_pos pos, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right this (by positivity)

theorem log_mul_rpow_le {n : ℕ} (t : ℝ) (ht : t + 1 / 8 ≠ 0) : log n * n ^ t ≤ 8 * (n : ℝ) ^ (t + 1 / 8) := by
  grw [log_natCast_le_rpow_div n (ε := 1 / 8) (by norm_num), rpow_add' n.cast_nonneg ht]
  linarith

/-- The higher powers of the primes are sparse, since each is a square times a cube. -/
theorem summable_higher_powers :
    Summable ({n : ℕ | IsPrimePow n ∧ ¬ n.Prime}.indicator fun n => log n * (n : ℝ) ^ (-3 / 4 : ℝ)) := by
  have powerful (n : {n : ℕ | IsPrimePow n ∧ ¬ n.Prime}) : ∃ x : ℕ × ℕ, x.1 ^ 2 * x.2 ^ 3 = n := by
    obtain ⟨_, ⟨l, m, prime, pos, rfl⟩, higher⟩ := n
    have : m ≠ 1 := fun one => higher (by simpa [one] using prime.nat_prime)
    refine ⟨(l ^ (m / 2 - m % 2), l ^ (m % 2)), ?_⟩
    simp only [← pow_mul, ← pow_add]
    exact congrArg _ (by omega)
  choose parts eq using powerful
  have summable := ((summable_nat_rpow (p := -5 / 4)).2 (by norm_num)).mul_of_nonneg
    ((summable_nat_rpow (p := -15 / 8)).2 (by norm_num)) (fun n => rpow_nonneg n.cast_nonneg _)
    fun n => rpow_nonneg n.cast_nonneg _
  have inj : parts.Injective := fun m n h => Subtype.ext (by rw [← eq m, h, eq n])
  refine summable_subtype_iff_indicator.1 (((summable.comp_injective inj).mul_left 8).of_nonneg_of_le
    (fun n => mul_nonneg (log_natCast_nonneg _) (by positivity)) fun n => (log_mul_rpow_le _ (by norm_num)).trans ?_)
  rw [← eq n]
  push_cast
  rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul (by positivity), ← rpow_natCast_mul (by positivity)]
  norm_num

/-- Higher powers, the primes that divide `D` and the primes beyond `T ^ 4` add little to a smooth count. -/
theorem exists_bound_of_small_primes : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℕ → ℝ) (A T total : ℝ) (D k : ℕ), 0 ≤ A → 0 < T → D ≠ 0 →
    (∀ n, |f n| ≤ A * log n) → (∀ n, ¬ IsPrimePow n → f n = 0) → (∀ l : ℕ, l.Prime → ¬ l ∣ D → l ≤ T ^ 4 → f l = 0) →
    HasSum (fun n => f n * taylorWeight k n) total → |total| ≤ A * ((C + log D) * (4 / 5) ^ k + C * (2 ^ k / T)) := by
  have nonneg (n : ℕ) (t : ℝ) : 0 ≤ log n * (n : ℝ) ^ t := mul_nonneg (log_natCast_nonneg n) (by positivity)
  obtain ⟨C₁, higher⟩ := summable_higher_powers
  obtain ⟨C₂, large⟩ := (((summable_nat_rpow (p := -5 / 4 + 1 / 8)).2 (by norm_num)).mul_left 8).of_nonneg_of_le
    (nonneg · (-5 / 4)) fun n => log_mul_rpow_le _ (by norm_num)
  refine ⟨|C₁| + |C₂|, by positivity, fun f A T total D k hA hT hD bound powers small sum => ?_⟩
  have divisors : HasSum ((D.divisors : Set ℕ).indicator vonMangoldt) (log D) :=
    vonMangoldt_sum ▸ hasSum_subtype_iff_indicator.1 (D.divisors.hasSum _)
  refine (sum.norm_le_of_bounded ((((higher.add divisors).mul_right ((4 / 5) ^ k)).add
    (large.mul_right (2 ^ k / T))).mul_left A) fun n => ?_).trans
    (by gcongr <;> linarith [le_abs_self C₁, le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₂])
  have first := Set.indicator_nonneg (s := {n : ℕ | IsPrimePow n ∧ ¬ n.Prime}) (fun n _ => nonneg n (-3 / 4)) n
  have second := Set.indicator_nonneg (s := (D.divisors : Set ℕ)) (fun n _ => vonMangoldt_nonneg (n := n)) n
  have near := mul_nonneg (add_nonneg first second) (by positivity : (0 : ℝ) ≤ (4 / 5) ^ k)
  have far := mul_nonneg (nonneg n (-5 / 4)) (by positivity : 0 ≤ 2 ^ k / T)
  by_cases zero : f n = 0
  · rw [zero, zero_mul, norm_zero]
    exact mul_nonneg hA (add_nonneg near far)
  have power : IsPrimePow n := not_imp_comm.1 (powers n) zero
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 power.pos
  have pos := one_pos.trans_le one
  have := log_natCast_nonneg n
  rw [norm_mul, norm_of_nonneg (taylorWeight_nonneg k n)]
  refine (mul_le_mul_of_nonneg_right (bound n) (taylorWeight_nonneg k n)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  by_cases good : n.Prime ∧ ¬ n ∣ D
  · have beyond : T ≤ (n : ℝ) ^ (4⁻¹ : ℝ) := (le_rpow_inv_iff_of_pos hT.le pos.le four_pos).2
      (mod_cast le_of_not_ge fun le => zero (small n good.1 good.2 le))
    refine le_add_of_nonneg_of_le near ?_
    calc log n * taylorWeight k n ≤ log n * (n ^ (-5 / 4 - 4⁻¹ : ℝ) * 2 ^ k) := by
          gcongr
          exact (taylorWeight_le k pos 2 two_pos).trans_eq (by norm_num)
      _ ≤ log n * (n ^ (-5 / 4 : ℝ) / T * 2 ^ k) := by rw [rpow_sub pos]; gcongr
      _ = _ := by ring
  · have weight : taylorWeight k n ≤ n ^ (-3 / 4 : ℝ) * (4 / 5) ^ k :=
      (taylorWeight_le k pos (4 / 5) (by norm_num)).trans_eq (by norm_num)
    refine le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left weight this).trans ?_) far
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases prime : n.Prime
    · refine le_add_of_nonneg_of_le first ?_
      rw [Set.indicator_of_mem (Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨not_and_not_right.1 good prime, hD⟩)),
        vonMangoldt_apply_prime prime]
      exact mul_le_of_le_one_right this (rpow_le_one_of_one_le_of_nonpos one (by norm_num))
    · exact le_add_of_le_of_nonneg (by rw [Set.indicator_of_mem (by exact ⟨power, prime⟩)]) second

/-- If the numbers of ideals add up at the primes up to a fixed power of `2 ^ j`, then `2 ^ j` is small. -/
theorem ZeroFreeHalfPlane.exists_bound_of_counts_add (free : ZeroFreeHalfPlane) : ∃ c e : ℕ, ∀ (K L M : Type) [Field K]
    [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M] (D j : ℕ) (B : ℝ), D ≠ 0 → log D ≤ B →
    fieldSize K ≤ B → fieldSize L ≤ B → fieldSize M ≤ B →
    (∀ l : ℕ, l.Prime → ¬ l ∣ D → l ≤ ((2 : ℝ) ^ j) ^ e → idealCount K l = idealCount L l + idealCount M l) →
    2 ^ j ≤ B ^ c := by
  obtain ⟨c, A, θ, hA, hθ, lt_one, primes⟩ := free.prime_ideal_theorem
  obtain ⟨C, hC, rest⟩ := exists_bound_of_small_primes
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (3 * A + 2 + 4 * C) one_lt_two
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := 2⁻¹) (y := max θ (4 / 5)) (by norm_num)
    (max_lt lt_one (by norm_num))
  refine ⟨a + (c + 2), (m + 1) * 4, fun K L M _ _ _ _ _ _ D j B hD logD hK hL hM add => ?_⟩
  have two := (two_le_fieldSize K).trans hK
  have halves {t : ℝ} (nonneg : 0 ≤ t) (le : t ≤ max θ (4 / 5)) : t ^ (m * j) ≤ (2 ^ j)⁻¹ := by
    rw [pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ (pow_nonneg nonneg m) ((pow_le_pow_left₀ nonneg le m).trans hm.le) j
  have decay := halves hθ (le_max_left ..)
  have decay' := halves (by norm_num) (le_max_right ..)
  have count (K : Type) [Field K] [NumberField K] (hK : fieldSize K ≤ B) : (∀ n, mangoldt K n ≤ B * log n) ∧
      ∃ total, HasSum (fun n => mangoldt K n * taylorWeight (m * j) n) total ∧
        |total - 1| ≤ A * B ^ c * (2 ^ j)⁻¹ := by
    have := two_le_fieldSize K
    exact ⟨fun n => mangoldt_le.trans (mul_le_mul_of_nonneg_right ((finrank_le_fieldSize K).trans hK)
      (log_natCast_nonneg n)), (primes K (m * j)).imp fun _ h => ⟨h.1, h.2.trans (by gcongr)⟩⟩
  obtain ⟨leK, x, sumK, hx⟩ := count K hK
  obtain ⟨leL, y, sumL, hy⟩ := count L hL
  obtain ⟨leM, z, sumM, hz⟩ := count M hM
  -- The three smooth counts `x`, `y` and `z` are close to `1`, and yet `y + z` is close to `x`.
  have close := rest (fun n => mangoldt L n + mangoldt M n - mangoldt K n) (2 * B) ((2 ^ j) ^ (m + 1)) (y + z - x) D
    (m * j) (by positivity) (by positivity) hD
    (fun n => abs_sub_le_of_nonneg_of_le (add_nonneg mangoldt_nonneg mangoldt_nonneg) (by linarith [leL n, leM n])
      mangoldt_nonneg (by linarith [leK n, mangoldt_nonneg (K := K) (n := n)]))
    (fun n h => by simp [mangoldt_eq_zero h])
    (fun l prime good le => by simp [mangoldt_prime prime, add l prime good (le.trans_eq (by ring)), add_mul])
    (by simpa only [sub_mul, add_mul] using (sumL.add sumM).sub sumK)
  rw [show (2 : ℝ) ^ (m * j) / (2 ^ j) ^ (m + 1) = (2 ^ j)⁻¹ by rw [pow_mul', pow_succ _ m]; field_simp] at close
  replace close : |y + z - x| ≤ 2 * B * ((C + B) * (2 ^ j)⁻¹ + C * (2 ^ j)⁻¹) := close.trans (by gcongr)
  have one : 1 ≤ B := by linarith
  calc 2 ^ j ≤ 3 * A * B ^ c + 2 * B ^ 2 + 4 * C * B ^ 1 := by
        rw [← one_le_div (by positivity), div_eq_mul_inv]
        linarith [(abs_le.1 hx).2, (abs_le.1 hy).1, (abs_le.1 hz).1, (abs_le.1 close).2]
    _ ≤ 3 * A * B ^ (c + 2) + 2 * B ^ (c + 2) + 4 * C * B ^ (c + 2) := by gcongr <;> omega
    _ = (3 * A + 2 + 4 * C) * B ^ (c + 2) := by ring
    _ ≤ _ := by rw [pow_add B a]; gcongr; exact ha.le.trans (by gcongr)

/-- Of three number fields, one does not have as many ideals as the other two together at some small prime. The prime
can be chosen not to divide `D`. -/
theorem ZeroFreeHalfPlane.exists_prime_idealCount_ne (free : ZeroFreeHalfPlane) : ∃ c : ℕ, ∀ (K L M : Type) [Field K]
    [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M] (D : ℕ) (B : ℝ), D ≠ 0 → log D ≤ B →
    fieldSize K ≤ B → fieldSize L ≤ B → fieldSize M ≤ B →
    ∃ l : ℕ, l.Prime ∧ ¬ l ∣ D ∧ l ≤ B ^ c ∧ idealCount K l ≠ idealCount L l + idealCount M l := by
  obtain ⟨c, e, small⟩ := free.exists_bound_of_counts_add
  refine ⟨(c + 1) * e, fun K L M _ _ _ _ _ _ D B hD logD hK hL hM => ?_⟩
  have two := (two_le_fieldSize K).trans hK
  obtain ⟨j, below, above⟩ := exists_nat_pow_near (one_le_pow₀ (n := c) (one_le_two.trans two)) one_lt_two
  by_contra! add
  refine above.not_ge (small K L M D (j + 1) B hD logD hK hL hM fun l prime good le => add l prime good (le.trans ?_))
  rw [pow_mul, pow_succ _ j, pow_succ _ c]
  gcongr

end PolynomialFactoring
