import CoinFlipping.Teams.SpectralSample.FixedVariables
import CoinFlipping.Teams.SpectralSample.FreeVariables

/-!
# Small subsets of the spectral sample (Section 7)

There are weights on the `j`-tuples of players under which, typically, every tuple of elements of the spectral sample
weighs at least `exp (-O(I(f) + j²))`. For `j = 1` this is the argument of Kahn, Kalai and Linial. To double `j`, we pass
to a random restriction with a quarter of the total influence, average its weights, and take pairs.
-/

namespace CoinFlipping

open Finset Real TupleWeights

variable {n j : ℕ}

/-! ## Single players -/

/-- Bonami's inequality for the derivative in direction `i`. -/
private theorem bonami_derivative (f : (Fin n → Bool) → Bool) (i : Fin n) :
    ((spectralSample f).ex fun S => if i ∈ S then (1 / 3) ^ #S else 0) ≤ influence (unif _) f {i} ^ (3 / 2 : ℝ) := by
  have abs (x : Fin n → Bool) :
      |(bitSign (f x) - bitSign (f (Cube.flipAt i x))) / 2| = if f (Cube.flipAt i x) ≠ f x then 1 else 0 := by
    cases f x <;> cases f (Cube.flipAt i x) <;> norm_num
  have := Cube.small_set_expansion (ρ := 1 / 3) (α := influence (unif _) f {i}) (by norm_num) (by norm_num)
    (fun x => (abs x).trans_le (by split_ifs <;> norm_num))
    (by rw [influence_singleton, Law.pr_eq]; exact (Law.ex_congr _ abs).le)
  refine (sum_congr rfl fun S _ => ?_).trans_le (this.trans_eq (by norm_num))
  rw [Cube.coeff_half_sub_flipAt fun x => bitSign (f x)]
  by_cases h : i ∈ S <;> simp [h, mul_comm]

/-- The case `j = 1`: weigh each player by its influence. -/
private theorem exists_weights_one (f : (Fin n → Bool) → Bool) :
    ∃ w : TupleWeights n 1, w.cost f ≤ 5 * totalInfluence (unif _) f := by
  have each (i : Fin n) := influence_nonneg (unif _) f {i}
  set I := totalInfluence (unif _) f with hI
  have I0 : 0 ≤ I := sum_nonneg fun i _ => each i
  obtain ⟨v, pos, total, heavy⟩ :
      ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∑ i, v i ≤ 1 ∧ ∀ i, influence (unif _) f {i} ≤ 2 * I * v i := by
    have floor (i : Fin n) : (0 : ℝ) < 1 / n := one_div_pos.2 (Nat.cast_pos.2 i.pos)
    refine ⟨fun i => (influence (unif _) f {i} / I + 1 / n) / 2,
      fun i => by linarith [div_nonneg (each i) I0, floor i], ?_, fun i => ?_⟩
    · simp only [← sum_div, sum_add_distrib]
      rw [← totalInfluence, ← hI, sum_const, card_univ, Fintype.card_fin, nsmul_one]
      linarith [div_self_le_one I, div_self_le_one (n : ℝ)]
    · have le : influence (unif _) f {i} ≤ I := single_le_sum (fun i _ => each i) (mem_univ i)
      have := div_mul_cancel_of_imp fun h : I = 0 => (le.trans h.le).antisymm (each i)
      linarith [mul_nonneg I0 (floor i).le]
  let w : TupleWeights n 1 := ⟨fun U => v (U 0), fun _ => pos _, ((Equiv.funUnique (Fin 1) _).sum_comp v).trans_le total⟩
  -- `X S` is at least `3 ^ (-|S|) w[S] ^ (-1/2)`.
  let X (S : Finset (Fin n)) := ∑ i, (if i ∈ S then (1 / 3) ^ #S else 0) * v i ^ (-(1 / 2) : ℝ)
  have term (S : Finset (Fin n)) (i) : 0 ≤ (if i ∈ S then (1 / 3) ^ #S else 0) * v i ^ (-(1 / 2) : ℝ) :=
    mul_nonneg (by split_ifs; exacts [pow_nonneg (by norm_num) _, le_rfl]) (rpow_nonneg (pos i).le _)
  have X0 (S) : 0 ≤ X S := sum_nonneg fun i _ => term S i
  have three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' hx (by norm_num), rpow_one]
  have mean : (spectralSample f).ex X ≤ (2 * I) ^ (3 / 2 : ℝ) := calc
    _ ≤ ∑ i, influence (unif _) f {i} * (2 * I) ^ (1 / 2 : ℝ) := by
      simp only [X, Law.ex_sum, Law.ex_mul_const]
      refine sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_right (bonami_derivative f i) (rpow_nonneg (pos i).le _)).trans ?_
      rw [three_halves (each i), mul_assoc, rpow_neg (pos i).le, ← div_eq_mul_inv, ← div_rpow (each i) (pos i).le]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow (div_nonneg (each i) (pos i).le) ((div_le_iff₀ (pos i)).2 (heavy i)) (by norm_num)) (each i)
    _ ≤ _ := by
      rw [← sum_mul, three_halves (by linarith)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left I0 one_le_two) (rpow_nonneg (by linarith) _)
  refine ⟨w, ?_⟩
  calc _ ≤ (spectralSample f).ex fun S => X S ^ (2 / 3 : ℝ) := Law.ex_mono _ fun S => by
        obtain h | ⟨U, hU, h⟩ := w.rarity_cases S <;> rw [h]
        · exact (mul_zero _).trans_le (rpow_nonneg (X0 S) _)
        refine le_trans ?_ (rpow_le_rpow (term S (U 0)) (single_le_sum (fun i _ => term S i) (mem_univ _)) (by norm_num))
        rw [ite_eq_left (hU 0), mul_rpow (pow_nonneg (by norm_num) _) (rpow_nonneg (pos _).le _), ← rpow_mul (pos _).le,
          show -(3 * (1 : ℕ) : ℝ)⁻¹ = -(1 / 2) * (2 / 3) by norm_num]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (pos _).le _)
        rw [← rpow_natCast, ← rpow_mul (by norm_num), mul_comm (#S : ℝ), rpow_mul (by norm_num),
          show -(3 * #S / (1 : ℕ) : ℝ) = -3 * #S by push_cast; ring, rpow_mul two_pos.le]
        exact rpow_le_rpow (by positivity) (by numerical) (Nat.cast_nonneg _)
    _ ≤ _ := Law.jensen_rpow_of_le_one _ (fun S _ => X0 S) (by norm_num) (by norm_num)
    _ ≤ _ := rpow_le_rpow (Law.ex_nonneg _ _ X0) mean (by norm_num)
    _ = 2 * I := by rw [← rpow_mul (by linarith)]; norm_num
    _ ≤ 5 * I := by linarith

/-! ## From `j` to `2j` -/

/-- A restriction that leaves a quarter of the variables free has a quarter of the total influence. -/
private theorem ex_totalInfluence_restriction (f : (Fin n → Bool) → Bool) :
    ((randomSubset (Fin n) (1 / 4)).ex fun J => (unif _).ex fun z => totalInfluence (unif _) (restriction f J z)) =
      totalInfluence (unif _) f / 4 := by
  have fixed (J : Finset (Fin n)) : ((unif _).ex fun z => totalInfluence (unif _) (restriction f J z)) =
      (spectralSample f).ex fun S => #(S ∩ J) := by
    simp only [← ex_card_spectralSample, ex_spectralSample, Law.ex_sum, Law.ex_mul_const, restriction,
      Cube.ex_coeff_restrict_sq fun x => bitSign (f x), sum_mul]
    refine (sum_congr rfl fun V _ => sum_congr rfl fun S hS => ?_).trans (sum_fiberwise univ (· ∩ J) _)
    rw [(mem_filter.1 hS).2]
  rw [Law.ex_congr _ fixed, Law.ex_comm, ← ex_card_spectralSample, ← Law.ex_div_const]
  refine Law.ex_congr _ fun S => ?_
  simp only [← filter_mem_eq_inter]
  rw [Law.ex_card_filter _ S fun i (J : Finset (Fin n)) => i ∈ J,
    sum_congr rfl fun i _ => pr_randomSubset_mem (by norm_num) (by norm_num) i, sum_const, nsmul_eq_mul, mul_one_div]

private theorem exists_weights_double (hj : 1 ≤ j)
    (ih : ∀ f, ∃ w : TupleWeights n j, w.cost f ≤ 5 ^ j * totalInfluence (unif _) f) (f : (Fin n → Bool) → Bool) :
    ∃ w : TupleWeights n (j + j), w.cost f ≤ 5 ^ (j + j) * totalInfluence (unif _) f := by
  choose w hw using fun J z => ih (restriction f J z)
  let μ := randomSubset (Fin n) (1 / 4)
  have I0 : 0 ≤ totalInfluence (unif _) f := sum_nonneg fun i _ => influence_nonneg _ _ _
  have powers : (5 * 4 ^ j : ℝ) ≤ 4 * 5 ^ j := by
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ, pow_succ]
    linarith [pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 5) l]
  refine ⟨(average μ fun J => average (unif _) (w J)).pairs, ?_⟩
  calc _ ≤ (spectralSample f).ex fun S =>
          2 ^ (-(3 * #S / (j + j) : ℝ)) * (average μ fun J => average (unif _) (w J)).rarity S := by
        rw [cost, Nat.cast_add]
        exact Law.ex_mono _ fun S => mul_le_mul_of_nonneg_left (rarity_pairs_le _ S) (rpow_nonneg two_pos.le _)
    _ ≤ _ := Law.ex_mono _ (average_free_variables hj _)
    _ ≤ 5 * 4 ^ j * μ.ex fun J => (unif _).ex fun z => 5 ^ j * totalInfluence (unif _) (restriction f J z) := by
        rw [Law.ex_const_mul, Law.ex_comm]
        exact mul_le_mul_of_nonneg_left
          (μ.ex_mono fun J => (average_fixed_variables hj f J (w J)).trans (Law.ex_mono _ (hw J))) (by positivity)
    _ ≤ _ := by
        simp only [Law.ex_const_mul, μ, ex_totalInfluence_restriction, pow_add]
        linarith [mul_le_mul_of_nonneg_right powers (mul_nonneg (by positivity : (0 : ℝ) ≤ 5 ^ j) I0)]

/-- **Lemma 7.1.** For every power of two `j`, some weights on `j`-tuples have cost at most `5 ^ j I(f)`. -/
theorem exists_tuple_weights {k : ℕ} (hj : j = 2 ^ k) (f : (Fin n → Bool) → Bool) :
    ∃ w : TupleWeights n j, w.cost f ≤ 5 ^ j * totalInfluence (unif _) f := by
  induction k generalizing j f with
  | zero =>
    obtain rfl : j = 1 := hj
    simpa only [pow_one] using exists_weights_one f
  | succ k ih =>
    obtain rfl : j = 2 ^ k + 2 ^ k := by omega
    exact exists_weights_double Nat.one_le_two_pow (ih rfl) f

end CoinFlipping
