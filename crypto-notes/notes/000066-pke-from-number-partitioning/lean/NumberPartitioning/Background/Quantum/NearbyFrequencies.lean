import Shared.Probability.Fourier.CharacterSums
import Shared.Probability.Fourier.ComplexMean
import Shared.Probability.Basic

/-!
# A function on the residues modulo `q`, transformed modulo a much larger `Q`

At the multiple of `1 / Q` nearest to `y / q`, the transform has at least about half the size of the Fourier coefficient at
`y`. The two frequencies differ by a wave so slow that it hardly changes in `q` steps, and turns by at most half a circle in
all.
-/

noncomputable section
namespace NumberPartitioning
open Finset Real
open Complex (I)
open ZMod (stdAddChar)
open scoped FourierTransform

variable {q Q : ℕ} [NeZero q]

/-- A wave that turns by at most half a circle does not cancel itself. -/
theorem half_le_norm_sum_wave {θ : ℝ} (slow : Q * |θ| ≤ π) : Q / 2 ≤ ‖∑ n ∈ range Q, Complex.exp (I * θ) ^ n‖ := by
  rcases eq_or_ne θ 0 with rfl | ne
  · simp
  have angle : |Q * θ / 2| = Q * |θ| / 2 := by rw [abs_div, abs_mul, Nat.abs_cast, abs_two]
  refine le_of_mul_le_mul_right ?_ (abs_pos.2 ne)
  calc Q / 2 * |θ| = 2 * (2 / 4 * |Q * θ / 2|) := by rw [angle]; ring
    _ ≤ 2 * (2 / π * |Q * θ / 2|) := by gcongr; exact pi_le_four
    _ ≤ ‖Complex.exp (I * (Q * θ : ℝ)) - 1‖ := by
        rw [Complex.norm_exp_I_mul_ofReal_sub_one]
        simpa using mul_abs_le_abs_sin (x := Q * θ / 2) (by linarith)
    _ = ‖∑ n ∈ range Q, Complex.exp (I * θ) ^ n‖ * ‖Complex.exp (I * θ) - 1‖ := by
        rw [← norm_mul, geom_sum_mul, ← Complex.exp_nat_mul, mul_left_comm, Complex.ofReal_mul, Complex.ofReal_natCast]
    _ ≤ _ := by gcongr; exact norm_exp_I_mul_ofReal_sub_one_le

/-- Against a slow wave, a function of `n mod q` may be replaced by its mean, since shifting it changes the sum very
little. -/
theorem norm_mean_mul_sub_le {H : ZMod q → ℂ} (bounded : ∀ a, ‖H a‖ ≤ 1) {z : ℂ} (unit : ‖z‖ = 1) (slow : ‖z - 1‖ * Q ≤ 4) :
    ‖(unif (ZMod q)).cex H * ∑ n ∈ range Q, z ^ n - ∑ n ∈ range Q, H n * z ^ n‖ ≤ 6 * q := by
  obtain ⟨S, hS⟩ : ∃ S : ZMod q → ℂ, ∀ a, S a = ∑ n ∈ range Q, H (n + a) * z ^ n := ⟨_, fun _ => rfl⟩
  have term (a : ZMod q) (n : ℕ) : ‖H a * z ^ n‖ ≤ 1 := by simpa [unit] using bounded a
  have step (a : ZMod q) : ‖S (a + 1) - S a‖ ≤ 6 := by
    have shifted : S (a + 1) * z = ∑ n ∈ range Q, H ((n + 1 : ℕ) + a) * z ^ (n + 1) := by
      rw [hS, sum_mul]
      exact sum_congr rfl fun n _ => by rw [Nat.cast_succ, add_assoc, add_comm 1 a, pow_succ, mul_assoc]
    have ends := (sum_range_succ' (fun n : ℕ => H (n + a) * z ^ n) Q).symm.trans (sum_range_succ _ Q)
    rw [← shifted, ← hS] at ends
    have total : ‖S (a + 1)‖ ≤ Q := by simpa [hS] using norm_sum_le_of_le (range Q) fun (n : ℕ) _ => term (n + (a + 1)) n
    have drift : ‖(z - 1) * S (a + 1)‖ ≤ 4 := (norm_mul_le_of_le le_rfl total).trans slow
    rw [show S (a + 1) - S a = H (Q + a) * z ^ Q - H ((0 : ℕ) + a) * z ^ 0 - (z - 1) * S (a + 1) by linear_combination ends]
    exact (norm_sub_le_of_le (norm_sub_le_of_le (term _ _) (term _ _)) drift).trans (by norm_num)
  have steps (d : ℕ) : ‖S d - S 0‖ ≤ 6 * d := by
    induction d with
    | zero => simp
    | succ d ih => push_cast; linarith [step d, norm_sub_le_norm_sub_add_norm_sub (S (d + 1)) (S d) (S 0)]
  have invariant (c : ZMod q) : ((unif (ZMod q)).cex fun a => H (c + a)) = (unif (ZMod q)).cex H :=
    congrArg (·.cex H) (law_add_left c)
  calc _ = ‖(unif (ZMod q)).cex fun a => S a - S 0‖ := by
        rw [Law.cex_sub, Law.cex_const, Law.cex_congr _ hS]
        simp only [hS, Law.cex_sum, Law.cex_mul_const, invariant, add_zero, mul_sum]
    _ ≤ 6 * q := (Law.norm_cex_le _ _).trans <| Law.ex_le_const _ fun a => by
        have near := steps a.val
        have : (a.val : ℝ) < q := Nat.cast_lt.2 a.val_lt
        rw [ZMod.natCast_zmod_val] at near
        linarith

/-- The fraction `j / Q` nearest to `y / q` determines `y`. -/
theorem exists_nearest_fraction (large : 2 * q ≤ Q) (y : ZMod q) :
    ∃ j < Q, (j * q + q) / Q = y.val ∧ Q * |(j / Q - y.val / q : ℝ)| ≤ 1 / 2 := by
  have pos := NeZero.pos q
  have below := Nat.div_mul_le_self (y.val * Q + q / 2) q
  have above := Nat.lt_div_mul_add (a := y.val * Q + q / 2) pos
  have top : y.val * Q + Q ≤ Q * q := by rw [← Nat.succ_mul, mul_comm Q]; exact Nat.mul_le_mul_right Q y.val_lt
  generalize (y.val * Q + q / 2) / q = j at below above
  refine ⟨j, Nat.lt_of_mul_lt_mul_right (a := q) (by omega),
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega), ?_⟩
  have q_pos : (0 : ℝ) < q := Nat.cast_pos.2 pos
  have Q_pos : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have upper : (2 * (j * q) : ℝ) ≤ 2 * (y.val * Q) + q := by exact_mod_cast (by omega : 2 * (j * q) ≤ 2 * (y.val * Q) + q)
  have lower : (2 * (y.val * Q) : ℝ) ≤ 2 * (j * q) + q := by exact_mod_cast (by omega : 2 * (y.val * Q) ≤ 2 * (j * q) + q)
  rw [div_sub_div _ _ Q_pos.ne' q_pos.ne', abs_div, abs_of_pos (mul_pos Q_pos q_pos), ← mul_div_assoc,
    mul_div_mul_left _ _ Q_pos.ne', div_le_iff₀ q_pos, abs_le]
  constructor <;> linarith

/-- **Shor's rounding.** Each Fourier coefficient modulo `q` shows at a frequency `j` modulo `Q`, from which it can be
identified. -/
theorem exists_nearby_frequency {G : ZMod q → ℂ} (bounded : ∀ a, ‖G a‖ ≤ 1) (large : 2 * q ≤ Q) (y : ZMod q) :
    ∃ j < Q, (j * q + q) / Q = y.val ∧ ‖(unif (ZMod q)).cex fun a => G a * stdAddChar (y * a)‖ ^ 2 / 4 - 6 * q / Q ≤
      ‖(∑ n ∈ range Q, 𝐞 (n * j / Q) * G n) / Q‖ ^ 2 := by
  obtain ⟨j, lt, decodes, near⟩ := exists_nearest_fraction large y
  refine ⟨j, lt, decodes, ?_⟩
  have Q_pos : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * π * (j / Q - y.val / q) := ⟨_, rfl⟩
  have slow : Q * |θ| ≤ π := by
    rw [hθ, abs_mul, abs_of_pos two_pi_pos]
    linarith [mul_le_mul_of_nonneg_left near pi_pos.le]
  have split (n : ℕ) : 𝐞 (n * j / Q) * G n = G n * stdAddChar (y * (n : ZMod q)) * Complex.exp (I * θ) ^ n := by
    rw [show y * (n : ZMod q) = ((y.val * n : ℕ) : ℤ) by simp, ZMod.stdAddChar_coe, ← Complex.exp_nat_mul, mul_assoc (G n),
      ← Complex.exp_add, mul_comm, hθ, fourierChar_apply]
    generalize y.val = v
    exact congrArg (G n * Complex.exp ·) (by push_cast; ring)
  have unit (a : ZMod q) : ‖G a * stdAddChar (y * a)‖ ≤ 1 := by simpa using bounded a
  have error := norm_mean_mul_sub_le (Q := Q) unit (Complex.norm_exp_I_mul_ofReal θ) (by
    grw [norm_exp_I_mul_ofReal_sub_one_le, norm_eq_abs, mul_comm, slow, pi_le_four])
  have small := (Law.norm_cex_le (unif (ZMod q)) _).trans (Law.ex_le_const _ unit)
  simp only [split]
  generalize (unif (ZMod q)).cex _ = c at error small ⊢
  generalize ∑ n ∈ range Q, G n * stdAddChar (y * (n : ZMod q)) * _ = S at error ⊢
  have lengths : ‖c‖ / 2 ≤ ‖S / Q‖ + 6 * q / Q := by
    have main := mul_le_mul_of_nonneg_left (half_le_norm_sum_wave slow) (norm_nonneg c)
    have triangle := (norm_sub_norm_le _ _).trans error
    rw [norm_mul] at triangle
    rw [norm_div, Complex.norm_natCast, ← add_div, le_div_iff₀ Q_pos]
    linarith
  linarith [sq_nonneg (‖S / Q‖ - ‖c‖ / 2), mul_le_mul_of_nonneg_left lengths (norm_nonneg c),
    mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 6 * q / Q) small]

end NumberPartitioning
