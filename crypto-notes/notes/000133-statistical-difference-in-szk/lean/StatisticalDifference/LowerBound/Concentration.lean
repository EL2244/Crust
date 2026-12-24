import StatisticalDifference.LowerBound.Tables
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Jensen

/-!
# The distance of a random instance (Lemma 7.6)

A table with two halves describes two functions. Each outputs an entry of its half, and the second negates the sign. Up to
sampling error, the bias at the index `j` is `± x j`, so the distance between the functions is close to the average of `|x|`.
-/

noncomputable section
namespace StatisticalDifference.LowerBound
open Complexity Finset Real

/-! ## Sampling error -/

section
variable {Y : Type} (ρ : Law Y) (ι : Type) [Fintype ι] [Nonempty ι]

/-- Errors in two distributions carry over to their distance. -/
theorem abs_statDist_sub_le (P₀ P₁ Q₀ Q₁ : Law Y) (c : ℝ) :
    |statDist P₀ P₁ - c| ≤ statDist P₀ Q₀ + statDist P₁ Q₁ + |statDist Q₀ Q₁ - c| :=
  (abs_sub_le _ (statDist Q₀ Q₁) c).trans <| add_le_add (abs_le.2
    ⟨by linarith [statDist_triangle Q₀ P₀ Q₁, statDist_triangle P₀ P₁ Q₁, statDist_comm P₀ Q₀],
      by linarith [statDist_triangle P₀ Q₀ P₁, statDist_triangle Q₀ Q₁ P₁, statDist_comm P₁ Q₁]⟩) le_rfl

/-- The error of an empirical mean. -/
theorem ex_abs_empirical_sub_le (f : Y → ℝ) :
    ((ρ.iid ι).ex fun w => |(law w).ex f - ρ.ex f|) ≤ √((ρ.ex fun y => f y ^ 2) / Fintype.card ι) := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have total := Law.variance_pi_sum (fun _ : ι => ρ) univ fun _ => f
  rw [Law.variance, Law.ex_pi_sum (fun _ : ι => ρ) univ fun _ => f] at total
  simp only [sum_const, card_univ, nsmul_eq_mul] at total
  have scale (w : ι → Y) :
      ((law w).ex f - ρ.ex f) ^ 2 = (∑ i, f (w i) - Fintype.card ι * ρ.ex f) ^ 2 / Fintype.card ι / Fintype.card ι := by
    rw [law, Law.ex_map, ex_unif, div_div, ← sq, ← div_pow, sub_div, mul_div_cancel_left₀ _ pos.ne']
  refine (Law.ex_abs_le_sqrt_ex_sq _ _).trans (sqrt_le_sqrt ?_)
  simp only [scale, Law.ex_div_const, total, mul_div_cancel_left₀ _ pos.ne', Law.variance_eq]
  exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) pos.le

/-- The error of an empirical distribution. -/
theorem ex_statDist_empirical_le [Fintype Y] :
    ((ρ.iid ι).ex fun w => statDist (law w) ρ) ≤ √(Fintype.card Y / Fintype.card ι) / 2 := by
  classical
  have each (y : Y) : ((ρ.iid ι).ex fun w => |(law w).mass y - ρ.mass y|) ≤ √(ρ.mass y) * √((Fintype.card ι : ℝ)⁻¹) := by
    rw [← sqrt_mul (ρ.mass_nonneg y)]
    have square (y' : Y) : (if y' = y then 1 else 0 : ℝ) ^ 2 = if y' = y then 1 else 0 := by split_ifs <;> norm_num
    simpa only [Law.mass_def, Law.pr_eq, square, div_eq_mul_inv] using
      ex_abs_empirical_sub_le ρ ι fun y' => if y' = y then 1 else 0
  simp only [statDist_eq_half_sum, Law.ex_div_const, Law.ex_sum]
  refine div_le_div_of_nonneg_right (((sum_le_sum fun y _ => each y).trans
    (sum_sqrt_mul_sqrt_le univ ρ.mass_nonneg fun _ => inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq ?_) zero_le_two
  rw [Law.sum_mass, sqrt_one, one_mul, sum_const, card_univ, nsmul_eq_mul, div_eq_mul_inv]

end

/-! ## The two functions of a table -/

variable {I Z : Type} [Fintype I] [Nonempty I] [Fintype Z] [Nonempty Z]

/-- What function number `b` outputs for a given entry. -/
def negateIf (b : F2) (e : I × F2) : I × F2 := (e.1, e.2 + b)

/-- The statistical distance between the outputs of the two functions. -/
def tableDistance (T : F2 × Z → I × F2) : ℝ := statDist (law fun r => negateIf 0 (T (0, r))) (law fun r => negateIf 1 (T (1, r)))

/-- Without sampling error, the distance would be the average of `|x j|`. -/
theorem statDist_entry {x : I → ℝ} (h : ∀ j, |x j| ≤ 1) :
    statDist ((entry x).map (negateIf 0)) ((entry x).map (negateIf 1)) = (law x).ex fun t => |t| := by
  refine (statDist_bind_pair (unif I) (fun j => (biasedBit (x j)).map (· + 0)) fun j => (biasedBit (x j)).map (· + 1)).trans
    ((unif I).ex_congr fun j => ?_)
  have difference (v : F2) :
      ((biasedBit (x j)).map (· + 0)).mass v - ((biasedBit (x j)).map (· + 1)).mass v = x j * bitSign v := by
    simp only [Law.mass_def, Law.pr_eq, Law.ex_map, ex_biasedBit (h j), zero_add, add_zero, show (1 + 1 : F2) = 0 from rfl]
    obtain rfl | rfl := (by decide : ∀ v : F2, v = 0 ∨ v = 1) v <;> simp <;> ring
  simp only [statDist_eq_half_sum, difference, abs_mul, abs_bitSign]
  simp

theorem ex_statDist_entry_le (x : I → ℝ) (b : F2) :
    ((table (F2 × Z) x).ex fun T => statDist (law fun r => negateIf b (T (b, r))) ((entry x).map (negateIf b))) ≤
      √(Fintype.card I * 2 / Fintype.card Z) / 2 := by
  have half : ((table (F2 × Z) x).map fun T r => T (b, r)) = (entry x).iid Z :=
    Law.pi_map_comp (fun _ => entry x) (e := fun r : Z => (b, r)) fun _ _ h => congrArg Prod.snd h
  have error := ex_statDist_empirical_le (entry x) Z
  rw [← half, Law.ex_map, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat] at error
  exact le_trans (Law.ex_mono _ fun T => statDist_map_le (law fun r => T (b, r)) (entry x) (negateIf b)) error

/-- **Lemma 7.6.** The two terms are the sampling errors of the entries and of the biases. -/
theorem ex_abs_tableDistance_sub_le {μ : Law ℝ} (bounded : ∀ x ∈ μ.support, |x| ≤ 1) :
    (((μ.iid I).bind (table (F2 × Z))).ex fun T => |tableDistance T - μ.ex abs|) ≤
      √(Fintype.card I * 2 / Fintype.card Z) + √(1 / Fintype.card I) := by
  have given (x : I → ℝ) (hx : x ∈ (μ.iid I).support) :
      ((table (F2 × Z) x).ex fun T => |tableDistance T - μ.ex abs|) ≤
      √(Fintype.card I * 2 / Fintype.card Z) + |(law x).ex abs - μ.ex abs| := by
    refine (Law.ex_mono _ fun T => abs_statDist_sub_le _ _ ((entry x).map (negateIf 0)) ((entry x).map (negateIf 1)) _).trans ?_
    rw [Law.ex_add, Law.ex_add, Law.ex_const, statDist_entry fun j => bounded _ (Law.mem_support_pi.1 hx j)]
    linarith [ex_statDist_entry_le (Z := Z) x 0, ex_statDist_entry_le (Z := Z) x 1]
  refine (Law.ex_mono_support _ given).trans ?_
  rw [Law.ex_add, Law.ex_const]
  exact add_le_add le_rfl ((ex_abs_empirical_sub_le μ I _).trans (sqrt_le_sqrt (div_le_div_of_nonneg_right
    (μ.ex_le_const_support fun x hx => pow_le_one₀ (abs_nonneg x) (bounded x hx)) (Nat.cast_nonneg _))))

end StatisticalDifference.LowerBound
