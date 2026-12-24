import LpnToLwe.Errors.Deconvolution
import Shared.Probability.Gaussian.Modular

/-!
# Completing a rare error to a Gaussian

A small shift multiplies a Gaussian of width at least 1 by a large factor only far out in its tails. So the geometric
series that undoes a rare and small error is positive everywhere else.
-/

noncomputable section
namespace LpnToLwe
open Real Finset

variable {Q R : ℕ} [NeZero Q] {s β γ : ℝ} {χ : Law (ZMod Q)}

/-- A small multiple of a shifted Gaussian lies below the Gaussian, up to a remainder of order `γ ^ t`. This is
`y ≤ 1 + y ^ t` for the ratio `y` of the two, since a power of that ratio is again a shift. -/
theorem gaussianWeight_shift (hs : 1 ≤ s) (hγ : 0 ≤ γ) {t : ℕ} (ht : t ≠ 0) (u z : ℝ) :
    γ * gaussianWeight s (z - u) ≤ gaussianWeight s z + γ ^ t * exp ((t * u) ^ 2) * gaussianWeight s (z - t * u) := by
  let y := γ * exp ((2 * z * u - u ^ 2) / (2 * s ^ 2))
  have power : y ≤ 1 + y ^ t := by
    rcases le_total y 1 with h | h
    exacts [le_add_of_le_of_nonneg h (by positivity), le_add_of_nonneg_of_le zero_le_one (le_self_pow₀ h ht)]
  calc _ = y * gaussianWeight s z := by simp only [y, gaussianWeight, mul_assoc, ← exp_add]; congr 2; ring
    _ ≤ (1 + y ^ t) * gaussianWeight s z := mul_le_mul_of_nonneg_right power (exp_pos _).le
    _ = gaussianWeight s z +
        γ ^ t * exp (((t * u) ^ 2 - t * u ^ 2) / (2 * s ^ 2)) * gaussianWeight s (z - t * u) := by
      simp only [y, gaussianWeight, add_mul, one_mul, mul_pow γ, ← exp_nat_mul, mul_assoc, ← exp_add]
      congr 3; ring
    _ ≤ _ := by
      have : ((t * u) ^ 2 - t * u ^ 2) / (2 * s ^ 2) ≤ (t * u) ^ 2 :=
        (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans
          (div_le_self (sq_nonneg _) (by nlinarith))
      unfold gaussianWeight
      gcongr

/-- The same modulo `Q`. -/
theorem discreteGaussianMod_shift (hs : 1 ≤ s) (hγ : 0 ≤ γ) {t : ℕ} (ht : t ≠ 0) (u : ℕ) (x : ZMod Q) :
    γ * (discreteGaussianMod Q s).mass (x - u) ≤
      (discreteGaussianMod Q s).mass x + γ ^ t * exp ((t * u) ^ 2) * (discreteGaussianMod Q s).mass (x - t * u) := by
  let share (z : ℤ) := (if (z : ZMod Q) = x then 1 else 0) / ∑' k : ℤ, gaussianWeight s k
  have series (v : ℕ) :
      HasSum (fun z : ℤ => gaussianWeight s (z - v) * share z) ((discreteGaussianMod Q s).mass (x - v)) := by
    rw [Law.mass_def, Law.pr_eq, ← (Equiv.addRight (v : ℤ)).hasSum_iff]
    convert hasSum_discreteGaussianMod (NeZero.pos Q) (zero_lt_one.trans_le hs) _ using 2 with z
    simp only [share, discreteGaussianMass, Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_natCast,
      add_sub_cancel_right, eq_sub_iff_add_eq]
    ring
  have := hasSum_le (fun z => ?_) ((series u).mul_left γ)
    ((series 0).add ((series (t * u)).mul_left (γ ^ t * exp ((t * u) ^ 2))))
  · simpa using this
  have nonneg : 0 ≤ share z := div_nonneg (by split_ifs <;> simp) (tsum_nonneg fun _ => (exp_pos _).le)
  simp only [Nat.cast_zero, sub_zero, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right (gaussianWeight_shift hs hγ ht u z) nonneg]

/-- The `i`-th term of the series is a combination of shifts by at most `i R`, of total weight `(2 β) ^ i`. -/
theorem RareError.abs_term_le (h : RareError R β χ) (f : ZMod Q → ℝ) {B : ℝ} (i : ℕ) (x : ZMod Q)
    (bound : ∀ u ≤ i * R, |f (x - (u : ℕ))| ≤ B) : |(defect fun z => χ.map (z + ·))^[i] f x| ≤ (2 * β) ^ i * B := by
  induction i generalizing x with
  | zero => simpa using bound 0 (Nat.zero_le _)
  | succ i ih =>
    rw [Nat.succ_mul] at bound
    rw [Function.iterate_succ_apply']
    refine (h.abs_defect_le (move := (· + ·)) (B := 2 * ((2 * β) ^ i * B)) add_zero fun e he => ?_).trans_eq (by ring)
    have here := ih x fun u hu => bound u (by omega)
    have before := ih (x - e) fun u hu => by simpa [sub_sub] using bound (e.val + u) (by omega)
    simp only [← eq_sub_iff_add_eq, sum_ite_eq', mem_univ, ite_true]
    exact (abs_sub _ _).trans (by linarith)

/-- **Further noise makes a rare and small error Gaussian.** The distance is small if `R²` is well below
`log (1 / β)`. -/
theorem RareError.exists_gaussian (h : RareError R β χ) (hβ : 4 * β ≤ 1) (hs : 1 ≤ s) (t : ℕ) :
    ∃ more, Close (3 * (4 * β) ^ t * exp (2 * (t + 1) ^ 4 * R ^ 2)) (discreteGaussianMod Q s) (more + χ) := by
  have β0 := h.nonneg
  let D := discreteGaussianMod Q s
  let U := (t + 1) * R
  let E := exp ((((t + 1 : ℕ) : ℝ) * U) ^ 2)
  let tails (x : ZMod Q) := (4 * β) ^ (t + 1) * E * ∑ u ∈ range (U + 1), D.mass (x - (t + 1 : ℕ) * (u : ℕ))
  have tails0 (x) : 0 ≤ tails x := mul_nonneg (by positivity) (sum_nonneg fun _ _ => D.mass_nonneg _)
  have total : ∑ x, tails x = (4 * β) ^ (t + 1) * E * (U + 1) := by
    have shift (v : ZMod Q) : ∑ x, D.mass (x - v) = 1 := (Equiv.sum_comp (Equiv.subRight v) D.mass).trans D.sum_mass
    rw [← mul_sum, sum_comm]
    simp only [shift, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_succ]
  have below (x) (u : ℕ) (hu : u ≤ U) : 4 * β * D.mass (x - u) ≤ D.mass x + tails x := by
    refine (discreteGaussianMod_shift hs (by positivity) t.succ_ne_zero u x).trans (add_le_add le_rfl ?_)
    exact mul_le_mul (by unfold E; gcongr) (single_le_sum (f := fun u : ℕ => D.mass (x - (t + 1 : ℕ) * u))
      (fun _ _ => D.mass_nonneg _) (mem_range.2 (by omega))) (D.mass_nonneg _) (by positivity)
  refine (exists_bind_close (fun z => χ.map (z + ·)) D (θ := 2 * β) (t := t) tails0 total (by positivity) (by linarith)
    fun i hi x => ?_).imp fun more close => close.mono ?_
  · obtain ⟨u, hu, largest⟩ := exists_max_image (range (U + 1)) (fun u : ℕ => D.mass (x - u)) ⟨0, by simp⟩
    have : (i + 1) * R ≤ U := Nat.mul_le_mul_right R (by omega)
    calc _ ≤ (2 * β) ^ (i + 1) * D.mass (x - u) := h.abs_term_le D.mass _ x fun v hv =>
          (abs_of_nonneg (D.mass_nonneg _)).trans_le (largest v (mem_range.2 (by omega)))
      _ = (2 * β) ^ i * (4 * β * D.mass (x - u) / 2) := by ring
      _ ≤ _ := by gcongr; exact below x u (Nat.le_of_lt_succ (mem_range.1 hu))
  · have shifts : (U : ℝ) + 1 ≤ E := (add_one_le_exp _).trans <| exp_le_exp.2 <| by
      exact_mod_cast (Nat.le_mul_of_pos_left U t.succ_pos).trans (Nat.le_self_pow two_ne_zero _)
    have one : 1 ≤ E := one_le_exp (sq_nonneg _)
    calc _ = (2 * β) ^ t * (1 * 1) + 2 * ((4 * β) ^ t * (4 * β) * E * (U + 1)) := by ring
      _ ≤ (4 * β) ^ t * (E * E) + 2 * ((4 * β) ^ t * 1 * E * E) := by gcongr; norm_num
      _ = 3 * (4 * β) ^ t * (E * E) := by ring
      _ = _ := by rw [← exp_add]; congr 2; simp only [U]; push_cast; ring

end LpnToLwe
