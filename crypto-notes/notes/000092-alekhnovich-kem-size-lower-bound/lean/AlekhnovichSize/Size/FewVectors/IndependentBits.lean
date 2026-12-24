import AlekhnovichSize.Size.FewVectors.NearlyDisjoint

/-!
# The noise that a vector of independent bits causes

This is Step 2 of Lemma A.10. The positions that belong to one of the recipient's vectors alone flip the bits of the column
independently. Each contested position then changes the probability of every column by a small factor.
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Complexity Cryptography Finset Real Cube

variable {n ℓ : ℕ} {η p γ θ : ℝ} {e : Fin ℓ → Str n} {T : Finset (Fin n)}

/-- The noise that the positions in `T` cause, if each has an error with probability `η`. -/
def noiseFrom (η : ℝ) (e : Fin ℓ → Str n) (T : Finset (Fin n)) : Law (Str ℓ) :=
  (bernoulliBits (Fin n) η).map fun f i => ∑ ν ∈ T, e i ν * f ν

/-- The chance of an odd number of errors in `m` positions. -/
def oddChance (η : ℝ) (m : ℕ) : ℝ := (1 - (1 - 2 * η) ^ m) / 2

/-- The Poisson approximation. -/
theorem abs_oddChance_sub_le (η0 : 0 ≤ η) (η1 : η ≤ 1) (θ0 : 0 ≤ θ) (m : ℕ) :
    |oddChance η m - flipRate θ| ≤ m * η * η + |m * η - θ| := by
  have lipschitz {x y : ℝ} (hy : y ≤ 0) : exp y - exp x ≤ |y - x| :=
    (exp_sub_exp_le x y).trans
      ((mul_le_mul (le_abs_self _) (exp_le_one_iff.2 hy) (exp_pos _).le (abs_nonneg _)).trans_eq (mul_one _))
  have mean : |exp (m * (-2 * η)) - exp (-2 * θ)| ≤ |m * (-2 * η) - -2 * θ| := abs_sub_le_iff.2
    ⟨lipschitz (mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg (by linarith)), (lipschitz (by linarith)).trans_eq (abs_sub_comm ..)⟩
  rw [show m * (-2 * η) - -2 * θ = -(2 * (m * η - θ)) by ring, abs_neg, abs_mul, abs_two, exp_nat_mul] at mean
  have one : |1 - 2 * η - exp (-2 * η)| ≤ 2 * η ^ 2 := abs_le.2
    ⟨by linarith [exp_le_quadratic_of_nonpos (x := -2 * η) (by linarith)], by linarith [add_one_le_exp (-2 * η), sq_nonneg η]⟩
  have many := (abs_pow_sub_pow_le_mul (x := 1 - 2 * η) (y := exp (-2 * η)) (abs_le.2 ⟨by linarith, by linarith⟩)
    (by rw [abs_exp, exp_le_one_iff]; linarith) m).trans (mul_le_mul_of_nonneg_left one m.cast_nonneg)
  rw [abs_le] at mean many ⊢
  unfold oddChance flipRate
  constructor <;> linarith

/-- Positions that are not contested flip the bits independently. -/
theorem noiseFrom_uncontested (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) (alone : ∀ ν ∈ T, degree e ν ≤ 1) :
    noiseFrom η e T = Law.pi fun i => bernoulliBit (oddChance η (hits T (e i))) := by
  have bit (m : ℕ) : ((bernoulliBit (oddChance η m)).ex fun b => bitSign b) = (1 - 2 * η) ^ m := by
    have h0 : 0 ≤ (1 - 2 * η) ^ m := pow_nonneg (by linarith) m
    have h1 : (1 - 2 * η) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [oddChance, ex_bernoulliBit_bitSign (by linarith) (by linarith)]
    ring
  refine Law.ext_bias fun y => ?_
  let q : Str n := fun ν => if ν ∈ T then ∑ i ∈ ones y, e i ν else 0
  have parity (f : Str n) : (y ⬝ᵥ fun i => ∑ ν ∈ T, e i ν * f ν) = q ⬝ᵥ f := by
    rw [dotProduct_eq_sum_ones, sum_comm]
    simp [q, dotProduct, sum_mul]
  have weight : hammingNorm q = ∑ i ∈ ones y, hits T (e i) := by
    simp only [hammingNorm_eq_sum, hits, card_filter]
    rw [sum_comm, ← sum_subset (subset_univ T) fun ν _ h => by simp [q, h]]
    refine sum_congr rfl fun ν hν => ?_
    have : #{i ∈ ones y | e i ν = 1} ≤ 1 := (card_le_card (filter_subset_filter _ (subset_univ _))).trans (alone ν hν)
    simp only [q, ite_eq_left hν, F2.sum_eq_card (ones y), ← card_filter]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]
  rw [Law.bias_pi, noiseFrom, Law.bias_map]
  simp only [bit, parity, prod_pow_eq_pow_sum, ← weight]
  exact bias_bernoulli η0 (by linarith) q

theorem mass_noiseFrom_insert (η0 : 0 ≤ η) (η1 : η ≤ 1) {a : Fin n} (fresh : a ∉ T) (ξ : Str ℓ) :
    (noiseFrom η e (insert a T)).mass ξ =
      η * (noiseFrom η e T).mass (fun i => e i a + ξ i) + (1 - η) * (noiseFrom η e T).mass ξ := by
  have split (f : Str n) (b i) : ∑ ν ∈ insert a T, e i ν * Function.update f a b ν = e i a * b + ∑ ν ∈ T, e i ν * f ν := by
    rw [sum_insert fresh, Function.update_self]
    exact congrArg _ (sum_congr rfl fun ν hν => by rw [Function.update_of_ne (by rintro rfl; exact fresh hν)])
  have move (a b c : F2) : a + b = c ↔ b = a + c := by revert a b c; decide
  simp only [noiseFrom, Law.mass_map, bernoulliBits]
  rw [Law.pr_pi_update _ a]
  simp only [split, Law.pr_eq, ex_bernoulliBit η0 η1, Law.ex_add, Law.ex_const_mul, mul_one, mul_zero, zero_add, funext_iff, move]

/-- Flipping a bit multiplies the probability of a column by at most `1 / p`. -/
theorem mass_flip_le (p0 : 0 < p) (p1 : p ≤ 1 / 2) (c ξ : Str ℓ) :
    (bernoulliBits (Fin ℓ) p).mass (fun i => c i + ξ i) ≤ p⁻¹ ^ #{i | c i = 1} * (bernoulliBits (Fin ℓ) p).mass ξ := by
  simp only [bernoulliBits, Law.mass_pi]
  rw [← prod_const, prod_filter, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => Law.mass_nonneg ..) fun i _ => ?_
  split_ifs with h
  · rw [le_inv_mul_iff₀ p0, mass_bernoulliBit p0.le (by linarith) (ξ i)]
    exact (mul_le_of_le_one_right p0.le (Law.mass_le_one ..)).trans (by split_ifs <;> linarith)
  · simp [F2.ne_one_iff.1 h]

/-- If the uncontested positions flip each bit with probability `(1 ± γ) p`, then the whole noise is close to that of a binary
symmetric channel. -/
theorem near_noiseFrom (p0 : 0 < p) (p1 : p ≤ 1 / 2) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1 / 2)
    (rows : ∀ i, |oddChance η (hits (contested e)ᶜ (e i)) - p| ≤ γ * p) (ξ : Str ℓ) :
    Near (ℓ * (2 * γ) + 2 * η * crowding p⁻¹ e) ((noiseFrom η e univ).mass ξ) ((bernoulliBits (Fin ℓ) p).mass ξ) := by
  suffices ∀ S ⊆ contested e, ∀ ξ, Near (ℓ * (2 * γ) + 2 * η * ∑ ν ∈ S, p⁻¹ ^ degree e ν)
      ((noiseFrom η e (S ∪ (contested e)ᶜ)).mass ξ) ((bernoulliBits (Fin ℓ) p).mass ξ) by
    simpa only [union_compl, crowding] using this _ subset_rfl ξ
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ ξ
    have bit (i) :
        Near (2 * γ) ((bernoulliBit (oddChance η (hits (contested e)ᶜ (e i)))).mass (ξ i)) ((bernoulliBit p).mass (ξ i)) := by
      have close := abs_le.1 ((rows i).trans (mul_le_mul_of_nonneg_right γ1 p0.le))
      rw [mass_bernoulliBit (by linarith) (by linarith), mass_bernoulliBit p0.le (by linarith)]
      split_ifs
      · exact .of_abs_sub_le p0.le γ0 γ1 (rows i)
      · refine .of_abs_sub_le (by linarith) γ0 γ1 ?_
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact (rows i).trans (mul_le_mul_of_nonneg_left (by linarith) γ0)
    rw [empty_union, noiseFrom_uncontested η0 η1 (by simp [contested])]
    simpa [bernoulliBits, Law.mass_pi] using Near.prod univ bit
  | insert a S fresh ih =>
    intro sub ξ
    rw [insert_subset_iff] at sub
    rw [insert_union, mass_noiseFrom_insert η0 (by linarith) (by simp [fresh, sub.1]), sum_insert fresh]
    have Q0 := (bernoulliBits (Fin ℓ) p).mass_nonneg
    have factor : η ≤ η * p⁻¹ ^ degree e a := le_mul_of_one_le_right η0 (one_le_pow₀ ((one_le_inv₀ p0).2 (by linarith)))
    refine ((((ih sub.2 _).const_mul η).add ((ih sub.2 ξ).const_mul (1 - η)) (mul_nonneg η0 (Q0 _))
      (mul_nonneg (by linarith) (Q0 _))).trans (Δ' := 2 * (η * p⁻¹ ^ degree e a))
      (.of_le (by linarith) (Q0 _) ?_ ?_)).mono (by linarith)
    · have : exp (-(2 * (η * p⁻¹ ^ degree e a))) ≤ 1 - η := (exp_le_exp.2 (by linarith)).trans (exp_neg_two_mul_le_one_sub η0 η1)
      exact le_add_of_nonneg_of_le (mul_nonneg η0 (Q0 _)) (mul_le_mul_of_nonneg_right this (Q0 _))
    · have flip : _ ≤ p⁻¹ ^ degree e a * _ := mass_flip_le p0 p1 (e · a) ξ
      have : η * p⁻¹ ^ degree e a + (1 - η) ≤ exp (2 * (η * p⁻¹ ^ degree e a)) := le_trans (by linarith) (add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left flip η0, mul_le_mul_of_nonneg_right this (Q0 ξ)]

end AlekhnovichSize.FewVectors
