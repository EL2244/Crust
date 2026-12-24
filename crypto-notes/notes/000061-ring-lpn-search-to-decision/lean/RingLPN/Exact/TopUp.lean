import RingLPN.Exact.Weight
import Shared.Probability.Concentration.Binomial
import Shared.Probability.RandomSubsets

/-!
# Topping up an exact weight to an expected weight

Independent errors are a mixture of errors of exact weight. To reach them from the exact weight `v`, draw the weight `t` of
the mixture and add `t - v` random monomials. (The paper draws a Poisson number of monomials instead.)
-/

noncomputable section
namespace RingLPN.Exact
open Complexity Finset

variable {n : ℕ} [NeZero n]

/-- Given its weight, an error with independent coefficients is uniform. -/
theorem expectedWeight_eq_bind {u : ℝ} (h0 : 0 ≤ u / n) (h1 : u / n ≤ 1) :
    expectedWeight n u = (expectedWeight n u).bind fun y => exactWeight n y.weight := by
  refine ((expectedWeight n u).map_bind_cond R.weight).symm.trans ((expectedWeight n u).bind_congr_support fun y hy => ?_)
  have pos := Law.pr_fiber_pos R.weight hy
  have mass (x : R n) :
      (expectedWeight n u).mass x = (u / n) ^ x.weight * (1 - u / n) ^ (Fintype.card (ZMod n) - x.weight) := by
    obtain ⟨x, rfl⟩ := R.ofTable.surjective x
    exact (Law.mass_map_of_injective _ R.ofTable.injective x).trans (mass_bernoulli_eq_pow h0 h1 _)
  rw [exactWeight_eq y.weight_le]
  refine Law.eq_unifOn_of_mass_eq (μ := (expectedWeight n u).cond (·.weight = y.weight)) _
    (fun x hx => mem_filter.2 ⟨mem_univ x, ((Law.mem_support_cond pos).1 hx).2⟩) fun x hx x' hx' => ?_
  simp only [Law.mass_cond pos, mass, (mem_filter.1 hx).2, (mem_filter.1 hx').2]

variable (n) in
/-- What has to be added to an error of weight `v` to make it one of expected weight `u`. -/
def topUp (v u : ℕ) : Law (R n) := (expectedWeight n u).bind fun y => monomials n (y.weight - v)

/-- Topping up fails only if the weight that is drawn is far from its mean, or if two monomials collide. -/
theorem close_topUp {v u : ℕ} (pos : 0 < u) (room : 2 * v ≤ u) (le : 2 * u ≤ n) :
    Close ((2 * u) ^ 2 / n + 4 / u : ℝ) (exactWeight n v ⋆ topUp n v u) (expectedWeight n u) := by
  have hn := cast_pos (n := n)
  have hu : (0 : ℝ) < u := Nat.cast_pos.2 pos
  have h0 : (0 : ℝ) ≤ u / n := by positivity
  have h1 : (u / n : ℝ) ≤ 1 := (div_le_one hn).2 (Nat.cast_le.2 (by omega))
  have far : ((expectedWeight n u).pr fun y => (u / 2 : ℝ) ≤ |(y.weight - u : ℝ)|) ≤ 4 / u := by
    have chebyshev := Law.chebyshev (μ := binomial n (u / n)) (X := fun k : ℕ => (k : ℝ)) (half_pos hu)
    rw [ex_binomial_cast h0 h1, variance_binomial h0 h1, ← mul_assoc, mul_div_cancel₀ _ hn.ne'] at chebyshev
    refine (pr_bernoulli_hammingNorm (ι := ZMod n) h0 h1 fun k => (u / 2 : ℝ) ≤ |(k - u : ℝ)|).trans_le ?_
    rw [ZMod.card]
    calc _ ≤ u * 1 / (u / 2 : ℝ) ^ 2 := chebyshev.trans (by gcongr; linarith)
      _ = 4 / u := by field_simp; norm_num
  have near (y : R n) (h : ¬(u / 2 : ℝ) ≤ |(y.weight - u : ℝ)|) :
      Close ((2 * u) ^ 2 / n : ℝ) (exactWeight n v ⋆ monomials n (y.weight - v)) (exactWeight n y.weight) := by
    obtain ⟨above, below⟩ := abs_lt.1 (not_le.1 h)
    have low : u ≤ 2 * y.weight := by exact_mod_cast (by linarith : (u : ℝ) ≤ 2 * y.weight)
    have high : (y.weight : ℝ) ≤ 2 * u := by linarith
    have close := close_add_monomials (n := n) v (y.weight - v) (by have := y.weight_le; omega)
    rw [Nat.add_sub_cancel' (by omega)] at close
    exact close.mono (by gcongr)
  have close := (Close.bind_of_bad (expectedWeight n u) (by positivity) near).mono (add_le_add le_rfl far)
  rw [← expectedWeight_eq_bind h0 h1] at close
  simp only [conv_comm (exactWeight n v)] at close ⊢
  exact close

end RingLPN.Exact
