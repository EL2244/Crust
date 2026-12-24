import Shared.Probability.Fourier.Noise
import Shared.Probability.Fourier.Tensorization
import Shared.Probability.Fourier.TwoPoint

/-! # Hypercontractivity on the cube -/

noncomputable section

open Finset

namespace Cube

variable {ι : Type*} {B : Type} [BitType B] [Finite B] [Nonempty B] {ρ p q : ℝ}

/-! ## One bit -/

/-- A uniform bit and a `ρ`-correlated copy. -/
def noisyPair (B : Type) [BitType B] [Finite B] [Nonempty B] (ρ : ℝ) : Law (B × B) :=
  (unif B).bind fun b => (noisyBit ρ b).map fun c => (b, c)

theorem ex_noisyPair (h : |ρ| ≤ 1) (b : B) (φ : B × B → ℝ) : (noisyPair B ρ).ex φ =
    (1 + ρ) / 4 * (φ (b, b) + φ (BitType.not b, BitType.not b)) +
      (1 - ρ) / 4 * (φ (b, BitType.not b) + φ (BitType.not b, b)) := by
  simp only [noisyPair, Law.ex_bind, Law.ex_map, ex_noisyBit h, BitType.ex_unif _ b, BitType.not_not]
  ring
private theorem ex_noisyPair_fst (h : |ρ| ≤ 1) (b : B) (F : B → ℝ) :
    ((noisyPair B ρ).ex fun ω => F ω.1) = (F b + F (BitType.not b)) / 2 := by
  simp only [ex_noisyPair h b]
  ring
private theorem ex_noisyPair_snd (h : |ρ| ≤ 1) (b : B) (F : B → ℝ) :
    ((noisyPair B ρ).ex fun ω => F ω.2) = (F b + F (BitType.not b)) / 2 := by
  simp only [ex_noisyPair h b]
  ring

private theorem le_of_sq_le {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y :=
  (Real.le_sqrt_of_sq_le h).trans_eq (Real.sqrt_sq hy)
private theorem cauchy_schwarz {r s m d n e M N : ℝ} (r0 : 0 ≤ r) (s0 : 0 ≤ s) (hρ : ρ ^ 2 ≤ r * s) (M0 : 0 ≤ M) (N0 : 0 ≤ N)
    (hM : m ^ 2 + r * d ^ 2 ≤ M ^ 2) (hN : n ^ 2 + s * e ^ 2 ≤ N ^ 2) : m * n + ρ * d * e ≤ M * N := by
  obtain ⟨x, x0, hx⟩ : ∃ x, 0 ≤ x ∧ x ^ 2 = r * d ^ 2 := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨y, y0, hy⟩ : ∃ y, 0 ≤ y ∧ y ^ 2 = s * e ^ 2 := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have cross : ρ * d * e ≤ x * y := le_of_sq_le
    (by rw [mul_pow x, hx, hy]; linarith [mul_le_mul_of_nonneg_right hρ (sq_nonneg (d * e))]) (mul_nonneg x0 y0)
  rw [← hx] at hM
  rw [← hy] at hN
  have : m * n + x * y ≤ M * N := le_of_sq_le
    (by linarith [mul_le_mul hM hN (by positivity) (sq_nonneg M), sq_nonneg (m * y - n * x)]) (mul_nonneg M0 N0)
  linarith
private theorem abs_le_one (p2 : p ≤ 2) (q1 : 1 ≤ q) (q2 : q ≤ 2) (hρ : ρ ^ 2 ≤ (p - 1) * (q - 1)) : |ρ| ≤ 1 :=
  (sq_le_one_iff_abs_le_one ρ).1 (hρ.trans (mul_le_one₀ (by linarith) (by linarith) (by linarith)))

theorem hypercontractive_noisyPair (p1 : 1 ≤ p) (p2 : p ≤ 2) (q1 : 1 ≤ q) (q2 : q ≤ 2) (hρ : ρ ^ 2 ≤ (p - 1) * (q - 1)) :
    (noisyPair B ρ).Hypercontractive Prod.fst Prod.snd p⁻¹ q⁻¹ := by
  intro F G hF hG
  obtain ⟨b⟩ := ‹Nonempty B›
  have h := abs_le_one p2 q1 q2 hρ
  have f := Real.two_point_inequality p1 p2 (Real.rpow_nonneg (hF b) p⁻¹) (Real.rpow_nonneg (hF (BitType.not b)) p⁻¹)
  have g := Real.two_point_inequality q1 q2 (Real.rpow_nonneg (hG b) q⁻¹) (Real.rpow_nonneg (hG (BitType.not b)) q⁻¹)
  simp only [← Real.rpow_mul (hF _), inv_mul_cancel₀ (one_pos.trans_le p1).ne', Real.rpow_one] at f
  simp only [← Real.rpow_mul (hG _), inv_mul_cancel₀ (one_pos.trans_le q1).ne', Real.rpow_one] at g
  rw [ex_noisyPair_fst h b, ex_noisyPair_snd h b]
  refine le_trans (le_of_eq ?_) (cauchy_schwarz (sub_nonneg.2 p1) (sub_nonneg.2 q1) hρ
    (Real.rpow_nonneg (div_nonneg (add_nonneg (hF _) (hF _)) two_pos.le) _)
    (Real.rpow_nonneg (div_nonneg (add_nonneg (hG _) (hG _)) two_pos.le) _) f g)
  simp only [ex_noisyPair h b]
  ring

theorem reverseHypercontractive_noisyPair (hρ : |ρ| ≤ 1 / 2) : (noisyPair B ρ).ReverseHypercontractive Prod.fst Prod.snd 2 2 := by
  intro F G _ _
  obtain ⟨b⟩ := ‹Nonempty B›
  have h : |ρ| ≤ 1 := by linarith
  obtain ⟨lo, hi⟩ := abs_le.1 hρ
  have split (u v : ℝ) : ∃ m d, u = m + d ∧ v = m - d := ⟨(u + v) / 2, (u - v) / 2, by ring, by ring⟩
  obtain ⟨m, d, f1, f2⟩ := split (F b) (F (BitType.not b))
  obtain ⟨n, e, g1, g2⟩ := split (G b) (G (BitType.not b))
  rw [ex_noisyPair_fst h b, ex_noisyPair_snd h b]
  simp only [ex_noisyPair h b, Real.rpow_two, f1, f2, g1, g2]
  linarith [sq_nonneg (d * e), mul_nonneg (sub_nonneg.2 lo) (sq_nonneg (m * e + n * d)),
    mul_nonneg (sub_nonneg.2 hi) (sq_nonneg (m * e - n * d))]

/-! ## The cube -/

variable [Fintype ι]

theorem ex_pi_noisyPair (ρ : ℝ) (φ : (ι → B × B) → ℝ) : (Law.pi fun _ : ι => noisyPair B ρ).ex φ =
    (unif (ι → B)).ex fun x => (noisy ρ x).ex fun y => φ fun i => (x i, y i) := by
  unfold noisyPair
  rw [Law.pi_bind (fun _ : ι => unif B) fun _ b => (noisyBit ρ b).map fun c => (b, c), unif_fun]
  exact Law.ex_congr (Law.pi _) fun x => congrArg (·.ex φ) (Law.pi_map (fun i => noisyBit ρ (x i)) fun i c => (x i, c))
theorem ex_ex_noisy (h : |ρ| ≤ 1) (f : (ι → B) → ℝ) :
    ((unif (ι → B)).ex fun x => (noisy ρ x).ex f) = (unif (ι → B)).ex f :=
  (Law.ex_congr _ fun x => (noiseOp_eq_ex h f x).symm).trans (ex_noiseOp ρ f)

/-- Two-function hypercontractivity: `⟨f, T_ρ g⟩ ≤ ‖f‖_p ‖g‖_q` when `ρ² ≤ (p - 1)(q - 1)`. -/
theorem ex_mul_noiseOp_le (p1 : 1 ≤ p) (p2 : p ≤ 2) (q1 : 1 ≤ q) (q2 : q ≤ 2) (hρ : ρ ^ 2 ≤ (p - 1) * (q - 1))
    (f g : (ι → B) → ℝ) : ((unif (ι → B)).ex fun x => f x * noiseOp ρ g x) ≤
      ((unif (ι → B)).ex fun x => |f x| ^ p) ^ p⁻¹ * ((unif (ι → B)).ex fun x => |g x| ^ q) ^ q⁻¹ := by
  have h := abs_le_one p2 q1 q2 hρ
  have main := Law.Hypercontractive.pi (fun _ : ι => hypercontractive_noisyPair (B := B) p1 p2 q1 q2 hρ)
    (fun x => |f x| ^ p) (fun x => |g x| ^ q) (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    fun _ => Real.rpow_nonneg (abs_nonneg _) _
  simp only [ex_pi_noisyPair, Law.ex_const, ex_ex_noisy h, ← Real.rpow_mul (abs_nonneg _),
    mul_inv_cancel₀ (one_pos.trans_le p1).ne', mul_inv_cancel₀ (one_pos.trans_le q1).ne', Real.rpow_one] at main
  refine le_trans (Law.ex_mono _ fun x => ?_) main
  rw [noiseOp_eq_ex h, ← Law.ex_const_mul]
  exact Law.ex_mono _ fun y => (le_abs_self _).trans_eq (abs_mul _ _)

/-- Borell's reverse inequality with both exponents `1/2`. For two sets it gives `Pr[x ∈ A, y ∈ B] ≥ Pr[A]² Pr[B]²`. -/
theorem reverse_hypercontractivity (hρ : |ρ| ≤ 1 / 2) {f g : (ι → B) → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    (unif (ι → B)).ex f ^ 2 * (unif (ι → B)).ex g ^ 2 ≤
      (unif (ι → B)).ex fun x => (noisy ρ x).ex fun y => f x ^ 2 * g y ^ 2 := by
  have main := Law.ReverseHypercontractive.pi (fun _ : ι => reverseHypercontractive_noisyPair (B := B) hρ) f g hf hg
  simpa only [ex_pi_noisyPair, Law.ex_const, ex_ex_noisy (by linarith : |ρ| ≤ 1), Real.rpow_two] using main

/-- The `(p, 2)` inequality, with `p = 1 + ρ`: the noise stability of `f` is at most `‖f‖_p²`. -/
theorem sum_pow_mul_coeff_sq_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : (ι → B) → ℝ) :
    ∑ S : Finset ι, ρ ^ S.card * coeff f S ^ 2 ≤ ((unif (ι → B)).ex fun x => |f x| ^ (1 + ρ)) ^ (2 / (1 + ρ)) := by
  have main := ex_mul_noiseOp_le (p := 1 + ρ) (q := 1 + ρ) (ρ := ρ) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) f f
  rw [div_eq_inv_mul, Real.rpow_mul (Law.ex_nonneg _ _ fun _ => Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_two]
  simpa only [ex_mul_noiseOp, sq] using main

/-- Small-set expansion. For the indicator of a set of density `α`, the left side is the probability that a uniform
point and its noisy copy both lie in the set. -/
theorem small_set_expansion (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {f : (ι → B) → ℝ} (bound : ∀ x, |f x| ≤ 1) {α : ℝ}
    (mean : ((unif (ι → B)).ex fun x => |f x|) ≤ α) : ∑ S : Finset ι, ρ ^ S.card * coeff f S ^ 2 ≤ α ^ (2 / (1 + ρ)) :=
  (sum_pow_mul_coeff_sq_le h0 h1 f).trans (Real.rpow_le_rpow (Law.ex_nonneg _ _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    ((Law.ex_mono _ fun x => Real.rpow_le_self_of_le_one (abs_nonneg _) (bound x) (by linarith)).trans mean)
    (by positivity))
theorem small_set_expansion_third {f : (ι → B) → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∑ S : Finset ι, (1 / 3) ^ S.card * coeff f S ^ 2 ≤ (unif (ι → B)).ex f ^ (3 / 2 : ℝ) :=
  (small_set_expansion (ρ := 1 / 3) (by norm_num) (by norm_num) (fun x => (abs_of_nonneg (h0 x)).trans_le (h1 x))
    (Law.ex_congr _ fun x => abs_of_nonneg (h0 x)).le).trans_eq (congrArg _ (by norm_num))

/-- The inequality of Bonami and Beckner, for `1 ≤ p ≤ 2 ≤ q`: `‖T_ρ f‖_q ≤ ‖f‖_p` when `ρ² (q - 1) ≤ p - 1`. -/
theorem hypercontractivity (p1 : 1 ≤ p) (p2 : p ≤ 2) (q2 : 2 ≤ q) (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (f : (ι → B) → ℝ) :
    ((unif (ι → B)).ex fun x => |noiseOp ρ f x| ^ q) ^ q⁻¹ ≤ ((unif (ι → B)).ex fun x => |f x| ^ p) ^ p⁻¹ := by
  have q0 : 0 < q := by linarith
  have q1 : 0 < q - 1 := by linarith
  have dual (y : ℝ) : ∃ z : ℝ, z * y = |y| ^ q ∧ |z| ^ (q / (q - 1)) = |y| ^ q := by
    have power : (|y| ^ (q - 1)) ^ (q / (q - 1)) = |y| ^ q := by
      rw [← Real.rpow_mul (abs_nonneg y), mul_div_cancel₀ _ q1.ne']
    have product : |y| ^ (q - 1) * |y| = |y| ^ q := by
      simpa using (Real.rpow_add_of_nonneg (abs_nonneg y) q1.le zero_le_one).symm
    have nonneg := abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) (q - 1))
    rcases abs_choice y with e | e
    · exact ⟨|y| ^ (q - 1), (congrArg _ e.symm).trans product, by rw [nonneg, power]⟩
    · exact ⟨-|y| ^ (q - 1), by rw [neg_mul_comm, ← e, product], by rw [abs_neg, nonneg, power]⟩
  choose z product power using dual
  have main := ex_mul_noiseOp_le (p := q / (q - 1)) (ρ := ρ) ((one_le_div q1).2 (by linarith))
    ((div_le_iff₀ q1).2 (by linarith)) p1 p2
    (((le_div_iff₀ q1).2 hρ).trans_eq (by rw [div_sub_one q1.ne']; ring)) (fun x => z (noiseOp ρ f x)) f
  simp only [product, power] at main
  rcases (Law.ex_nonneg (unif (ι → B)) _ fun x => Real.rpow_nonneg (abs_nonneg (noiseOp ρ f x)) q).eq_or_lt with zero | pos
  · rw [← zero, Real.zero_rpow (inv_ne_zero q0.ne')]
    exact Real.rpow_nonneg (Law.ex_nonneg _ _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ main) (Real.rpow_pos_of_pos pos _)
  rw [← Real.rpow_add pos, inv_div, ← one_div, ← add_div, sub_add_cancel, div_self q0.ne', Real.rpow_one]

end Cube
