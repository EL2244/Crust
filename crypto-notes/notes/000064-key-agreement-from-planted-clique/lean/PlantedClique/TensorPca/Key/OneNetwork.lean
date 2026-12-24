import PlantedClique.TensorPca.Key.Bit
import PlantedClique.TensorPca.Precision.Run

/-!
# The key bit of one network

A key bit takes `(n / κ)²` runs. Their margin then has a standard deviation of about `n / κ`, and its mean should be of
the order of `n` standard deviations. Alice's test asks for `2 ⌊√n⌋` of them.

The paper takes only `n / κ²` runs. The bound on Eve leaves room for more, and they make the error negligible under a
milder condition on `n`.
-/

noncomputable section

namespace PlantedClique.Pca

variable {k n S : ℕ} {ε : ℝ}

/-- The number `n / κ`. -/
def marginScale (k n : ℕ) : ℕ := n ^ (4 * k * (k + 1) + 1)

/-- The key bit of one network, from runs in finite precision. -/
def networkBit (H : Network k) (n : ℕ) := testedBit (Rounded.run H n) (marginScale k n ^ 2) (n.sqrt * marginScale k n)

private theorem marginScale_eq (k n : ℕ) : (marginScale k n : ℝ) = n / kappa k n := by
  rw [marginScale, kappa, Nat.cast_pow, pow_succ', div_div_eq_mul_div, div_one]

private theorem hoeffdingBound_eq (k : ℕ) (pos : 0 < n) :
    hoeffdingBound (marginScale k n ^ 2) (n.sqrt * marginScale k n) = 2 * Real.exp (-(n.sqrt ^ 2 / 2)) := by
  have scale : (0 : ℝ) < marginScale k n := Nat.cast_pos.2 (pow_pos pos _)
  rw [hoeffdingBound, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_div_cancel_right₀ _ (pow_pos scale 2).ne']

/-- Whatever the network, the two keys differ with an exponentially small probability. -/
theorem networkBit_correct (H : Network k) (pos : 0 < n) :
    disagreement (networkBit H n) ≤ 2 * Real.exp (-(n.sqrt ^ 2 / 2)) :=
  (testedBit_correct _ _ _).trans_eq (hoeffdingBound_eq k pos)

/-- If the outputs correlate well enough for Alice's test, then Eve's correlation with the key is little more than the
number of runs times her correlation with one output. -/
theorem networkBit_hidden_of_run {H : Network k} (pos : 0 < n)
    (correlated : 3 / √n * kappa k n ≤ outputCorrelation (Rounded.run H n))
    (hidden : SignIsHidden S ε ((Rounded.run H n).map fun o => (o.1, o.2.1))) :
    SignIsHidden S ((n / kappa k n) ^ 2 * ε + 2 * Real.exp (-(n.sqrt ^ 2 / 2)))
      ((networkBit H n).map fun o => (o.1, o.2.2)) := by
  have strength : 0 < kappa k n := by rw [kappa]; positivity
  rw [← hoeffdingBound_eq k pos, ← marginScale_eq, ← Nat.cast_pow]
  refine testedBit_hidden ?_ hidden
  rw [Nat.cast_mul, Nat.cast_pow, marginScale_eq]
  calc 3 * (n.sqrt * (n / kappa k n)) ≤ 3 * (√n * (n / kappa k n)) := by gcongr; exact Real.nat_sqrt_le_real_sqrt
    _ = 3 * (n / √n * (n / kappa k n)) := by rw [Real.div_sqrt]
    _ = (n / kappa k n) ^ 2 * (3 / √n * kappa k n) := by field_simp
    _ ≤ (n / kappa k n) ^ 2 * outputCorrelation (Rounded.run H n) := by gcongr

end PlantedClique.Pca
