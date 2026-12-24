import Majority.ParityLeaves.SpectralNorm
import Majority.ParityLeaves.Bernstein
import Shared.Algebra.Codes.Volume

/-!
# A jump at the middle forces an exponential spectral norm

Lemma 8.2. Consider the sums of φ over the layers of the cube. If φ jumps across the middle, then by Bernstein's
inequality this sequence correlates with a wave ζ^|x| for which ζ is far from 1 and from -1. Such a wave has
exponentially small correlation with every parity.
-/

namespace Majority.ParityLeaves
open Finset Approximation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {ζ : ℂ}

/-! ## A fast wave is far from every parity -/

/-- By the parallelogram law, 1 + ζ is shorter than 2 when 1 - ζ is not short. -/
theorem norm_one_add_sq_le (unit : ‖ζ‖ = 1) (fast : 1 / 25000 ≤ ‖ζ ^ 2 - 1‖) : ‖1 + ζ‖ ^ 2 ≤ 4 * (1 - 1 / 10 ^ 10) := by
  have parallelogram := parallelogram_law_with_norm ℝ 1 ζ
  have two : ‖1 + ζ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [unit]; norm_num)
  rw [show ζ ^ 2 - 1 = (1 + ζ) * (ζ - 1) by ring, norm_mul] at fast
  have far : 1 / 50000 ≤ ‖ζ - 1‖ := by linarith [mul_le_mul_of_nonneg_right two (norm_nonneg (ζ - 1))]
  rw [unit, norm_one, norm_sub_rev] at parallelogram
  linarith [pow_le_pow_left₀ (by norm_num) far 2]

theorem norm_sum_chi_mul_wave_le (card : Fintype.card ι = 2 * r) (unit : ‖ζ‖ = 1) (fast : 1 / 25000 ≤ ‖ζ ^ 2 - 1‖)
    (S : Finset ι) : ‖∑ x : ι → Bool, Cube.chi S x * ζ ^ ones x‖ ≤ (4 * (1 - 1 / 10 ^ 10)) ^ r := by
  have product : ∑ x : ι → Bool, Cube.chi S x * ζ ^ ones x =
      ∏ i, ∑ b : Bool, (if i ∈ S then (bitSign b : ℂ) else 1) * if b then ζ else 1 := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, ← prod_filter, prod_const, Cube.chi, Complex.ofReal_prod, ones_eq_card]
  refine le_of_sq_le_sq ?_ (pow_nonneg (by norm_num) r)
  rw [product, norm_prod, ← prod_pow, ← pow_mul, mul_comm r, ← card, ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
  by_cases h : i ∈ S
  · refine le_trans (by simp [h, add_comm]) (norm_one_add_sq_le (ζ := -ζ) (by rwa [norm_neg]) (by rwa [neg_sq]))
  · refine le_trans (by simp [h, add_comm]) (norm_one_add_sq_le unit fast)

theorem norm_sum_mul_wave_le (card : Fintype.card ι = 2 * r) (unit : ‖ζ‖ = 1) (fast : 1 / 25000 ≤ ‖ζ ^ 2 - 1‖)
    (φ : (ι → Bool) → ℝ) : ‖∑ x, φ x * ζ ^ ones x‖ ≤ spectralNorm φ * (4 * (1 - 1 / 10 ^ 10)) ^ r := by
  have expand : ∑ x, φ x * ζ ^ ones x = ∑ S, Cube.coeff φ S * ∑ x : ι → Bool, Cube.chi S x * ζ ^ ones x := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Cube.sum_coeff_mul_chi]
  rw [expand, spectralNorm, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_sum_chi_mul_wave_le card unit fast S) (abs_nonneg _)

/-! ## Sums over the layers -/

variable (ι) in
/-- The inputs with `k` ones. -/
def layer (k : ℕ) : Finset (ι → Bool) := {x | ones x = k}

theorem card_layer (k : ℕ) : #(layer ι k) = (Fintype.card ι).choose k := by
  simpa [layer] using Code.card_hammingNorm_eq (ι := ι) (A := Bool) k

/-- A function with values in [-1, 1] and small spectral norm has nearly the same sum on two layers at distance two. -/
theorem abs_layer_sub_layer_le (card : Fintype.card ι = 2 * r) {φ : (ι → Bool) → ℝ} (bounded : ∀ x, |φ x| ≤ 1) {k : ℕ}
    (hk : k ≤ 2 * r) : |∑ x ∈ layer ι (k + 2), φ x - ∑ x ∈ layer ι k, φ x| ≤
      (2 * r).choose r / 12 + 2 * (spectralNorm φ * (4 * (1 - 1 / 10 ^ 10)) ^ r) := by
  obtain ⟨N, large, multiple⟩ : ∃ N, 2 * r + 2 < N ∧ 1000 ^ 2 ∣ N := ⟨1000 ^ 2 * (r + 1), by omega, _, rfl⟩
  have : NeZero N := ⟨by omega⟩
  let g (j : ZMod N) : ℂ := ∑ x with (ones x - k : ZMod N) = j, φ x
  have g_eq (j : ZMod N) : g j = (∑ x ∈ layer ι (k + j : ZMod N).val, φ x : ℝ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    have : ones x ≤ 2 * r := card ▸ hammingNorm_le_card_fintype
    rw [sub_eq_iff_eq_add', ← (ZMod.val_injective N).eq_iff, ZMod.val_cast_of_lt (by omega)]
  have h := bernstein multiple (g := g) (ν := (2 * r).choose r) (δ := spectralNorm φ * (4 * (1 - 1 / 10 ^ 10)) ^ r)
    (mul_nonneg (spectralNorm_nonneg φ) (pow_nonneg (by norm_num) r)) (fun j => by
      rw [g_eq, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => bounded x).trans ?_)
      simpa [card_layer, card] using Nat.choose_le_middle _ (2 * r)) fun t fast => by
    have power (m : ℕ) : ZMod.stdAddChar (-(m * t) : ZMod N) = ZMod.stdAddChar (-t) ^ m := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_neg]
    have wave : ZMod.dft g t = ZMod.stdAddChar (k * t : ZMod N) * ∑ x, φ x * ZMod.stdAddChar (-t) ^ ones x := by
      rw [ZMod.dft_apply, mul_sum, ← sum_fiberwise univ fun x : ι → Bool => (ones x - k : ZMod N)]
      refine sum_congr rfl fun j _ => (mul_sum ..).trans (sum_congr rfl fun x hx => ?_)
      rw [← (mem_filter.1 hx).2, sub_mul, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, power]
      ring
    rw [wave, norm_mul, AddChar.norm_apply, one_mul]
    exact norm_sum_mul_wave_le card (AddChar.norm_apply _ _)
      (by rwa [← power, norm_wave_neg_sub_one, Nat.cast_ofNat, mul_comm]) φ
  rwa [g_eq, g_eq, add_zero, show (k + 2 : ZMod N) = (k + 2 : ℕ) by simp, ZMod.val_cast_of_lt (by omega),
    ZMod.val_cast_of_lt (by omega), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h

/-- If `f` jumps between two layers of equal size, then the means of an approximation on them differ by at least 1/3. -/
theorem le_abs_layer_sub_layer {f : BoolFn ι} {φ : (ι → Bool) → ℝ} {k : ℕ} (jump : JumpsAt f (k + 1)) (close : Approximates φ f)
    (equal : #(layer ι (k + 2)) = #(layer ι k)) :
    #(layer ι k) / 3 ≤ |∑ x ∈ layer ι (k + 2), φ x - ∑ x ∈ layer ι k, φ x| := by
  rcases Nat.eq_zero_or_pos #(layer ι k) with empty | pos
  · simp [empty]
  obtain ⟨x₀, hx₀⟩ := card_pos.1 pos
  obtain ⟨y₀, hy₀⟩ := card_pos.1 (equal ▸ pos)
  have differ {x y} (hx : x ∈ layer ι k) (hy : y ∈ layer ι (k + 2)) : f x ≠ f y :=
    jump x y (congrArg (· + 1) (mem_filter.1 hx).2) (mem_filter.1 hy).2
  have gap {A B : Finset (ι → Bool)} (hA : ∀ x ∈ A, f x = true) (hB : ∀ x ∈ B, f x = false) :
      #A * (2 / 3) - #B * (1 / 3) ≤ ∑ x ∈ A, φ x - ∑ x ∈ B, φ x := by
    simp only [← nsmul_eq_mul, ← sum_const]
    refine sub_le_sub (sum_le_sum fun x hx => ?_) (sum_le_sum fun x hx => ?_) <;> have h := abs_le.1 (close x).2.2
    · rw [ite_eq_left (hA x hx)] at h; linarith [h.1]
    · rw [ite_eq_right (by simp [hB x hx])] at h; linarith [h.2]
  have above (y) (hy : y ∈ layer ι (k + 2)) : f y = !f x₀ := Bool.eq_not_of_ne (differ hx₀ hy).symm
  have below (x) (hx : x ∈ layer ι k) : f x = f x₀ := by simpa [above y₀ hy₀] using differ hx hy₀
  generalize f x₀ = b at above below
  cases b
  · exact le_trans (by rw [equal]; linarith) ((gap above below).trans (le_abs_self _))
  · exact le_trans (by rw [equal]; linarith) ((gap below above).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _)))

/-- **Lemma 8.2.** Every approximation of a function that jumps at the middle has exponential spectral norm. -/
theorem one_le_spectralNorm_of_jump (card : Fintype.card ι = 2 * r) (hr : 1 ≤ r) {f : BoolFn ι} {φ : (ι → Bool) → ℝ}
    (jump : JumpsAt f r) (close : Approximates φ f) : 1 ≤ 24 * (2 * r + 1) * spectralNorm φ * (1 - 1 / 10 ^ 10) ^ r := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr
  have symm : (2 * r).choose (k + 2) = (2 * r).choose k := Nat.choose_symm_of_eq_add (by omega)
  have h := (le_abs_layer_sub_layer (hk ▸ jump) close (by rw [card_layer, card_layer, card, symm])).trans
    (abs_layer_sub_layer_le card (fun x => abs_le.2 ⟨by linarith [(close x).1], (close x).2.1⟩) (k := k) (by omega))
  have next : ((2 * r).choose r : ℝ) ≤ 2 * (2 * r).choose k := by
    have step := Nat.choose_succ_right_eq (2 * r) r
    rw [show 2 * r - r = r by omega, show (2 * r).choose (r + 1) = (2 * r).choose k by rw [← symm, hk]] at step
    exact_mod_cast Nat.le_of_mul_le_mul_right (by linarith [Nat.mul_le_mul_left ((2 * r).choose k) hr]) hr
  have middle : (4 : ℝ) ^ r ≤ (2 * r + 1) * (2 * r).choose r := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom r
  rw [card_layer, card, mul_pow] at h
  generalize (1 - 1 / 10 ^ 10 : ℝ) ^ r = θ at h ⊢
  have scaled := mul_le_mul_of_nonneg_left (show ((2 * r).choose r : ℝ) ≤ 24 * (spectralNorm φ * (4 ^ r * θ)) by linarith)
    (show (0 : ℝ) ≤ 2 * r + 1 by positivity)
  exact le_of_mul_le_mul_left (a := (4 : ℝ) ^ r) (by linarith) (by positivity)

end Majority.ParityLeaves
