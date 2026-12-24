import OneHardCode.Degree.Translations
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Entropy.Binary

/-!
# Lowering the degree of a table of matrices

This file chooses the degrees in the file `Translations`. For square matrices the degree falls to any fraction of the number of
variables (Lemma 10.3(b)). For tall matrices it still falls below one half of that number, as long as the table has more entries
than the ratio of rows to columns (Lemma 17.3). With `p` variables the identity factor has `3p` index bits, where the paper has
`2p`, and `p` need not be a multiple of its logarithm.
-/

noncomputable section
namespace OneHardCode
open Complexity Fintype Filter Matrix
open scoped Kronecker

/-- For every table `f` of matrices with at most `tall` times as many rows as columns, `f π ⊗ 1` is a polynomial of degree `k` in
`π`, whose coefficients are linear in the table, plus a matrix of relative rank at most `ρ`. -/
def Truncates (ι U : Type) [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U] (k : ℕ) (tall ρ : ℝ) : Prop :=
  ∃ T : (ι → F2) → (ι → F2) → Matrix U U F2, (∀ y u u', HasDegreeLE (fun π => T π y u u') k) ∧
    ∀ (m n : Type) [Fintype m] [Fintype n] (f : (ι → F2) → Matrix m n F2) (π), (card m : ℝ) ≤ tall * card n →
      ((f π ⊗ₖ (1 : Matrix U U F2) + ∑ y, f y ⊗ₖ T π y).rank : ℝ) ≤ ρ * card n * card U

/-- **Lemma 17.3.** The taller the matrices are, the less the degree can fall below half of the number `p` of variables. -/
theorem truncates {x δ θ : ℝ} (x0 : 0 ≤ x) (δ0 : 0 ≤ δ) (half : δ ≤ 1 / 2) (entropy : x + binaryEntropy δ < 1)
    (lower : 1 / 2 - δ < θ) (upper : θ ≤ 1 / 2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ p : ℕ in atTop, ∀ (ι U : Type) [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U],
      card ι = p → 2 ^ (3 * p) ∣ card U → Truncates ι U ⌊θ * p⌋₊ (2 ^ (x * p)) (2 ^ (-(γ * p))) := by
  obtain ⟨η, η0, slack⟩ : ∃ η : ℝ, 0 < η ∧ θ = 1 / 2 - δ + 4 * η := ⟨(θ - 1 / 2 + δ) / 4, by linarith, by ring⟩
  obtain ⟨γ, γ0, gap, gap'⟩ : ∃ γ : ℝ, 0 < γ ∧ x + binaryEntropy δ ≤ 1 - 2 * γ ∧ binaryEntropy (1 / 2 - η) ≤ 1 - 2 * γ := by
    have := max_lt entropy (binaryEntropy_lt_one (p := 1 / 2 - η) (by linarith) (by linarith) (by intro; linarith))
    exact ⟨(1 - max (x + binaryEntropy δ) (binaryEntropy (1 / 2 - η))) / 2, by linarith,
      (le_max_left _ (binaryEntropy (1 / 2 - η))).trans_eq (by ring), (le_max_right (x + binaryEntropy δ) _).trans_eq (by ring)⟩
  refine ⟨γ, γ0, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 7), (by growth : ∀ᶠ p : ℕ in atTop, 4 ≤ η * p),
    (by growth : ∀ᶠ p : ℕ in atTop, 6 * (p : ℝ) ^ 4 ≤ 2 ^ (γ * p))] with p large rounding queries ι U _ _ _ _ bits ⟨u, size⟩
  obtain ⟨code, ⟨t, points⟩, few⟩ := exists_smoothCode ι large bits.le
  have twice : 2 ^ p * (card code.Point * (2 * t * u)) = 2 * card U := by
    rw [size, show 3 * p = p + 2 * p by omega, pow_add, points]; ring
  -- An exponentially small fraction of the monomials stays small when it is counted once for each query.
  have rare {y : ℝ} (h : y ≤ 1 - 2 * γ) {S : ℝ} (le : S ≤ 2 ^ (p * y)) : 6 * card code.Query * S ≤ 2 ^ (-(γ * p)) * 2 ^ p := calc
    _ ≤ 6 * (card code.Query : ℝ) * 2 ^ (p * y) := by gcongr
    _ ≤ 2 ^ (γ * p) * 2 ^ (p * y) := by
      have : (card code.Query : ℝ) ≤ (p : ℝ) ^ 4 := by exact_mod_cast few
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left h (p.cast_nonneg (α := ℝ))])
  have floor {z : ℝ} (z0 : 0 ≤ z) (half : z ≤ 1 / 2) : ∃ a : ℕ, a ≤ p * z ∧ p * z < a + 1 ∧
      (card (Small ι a) : ℝ) ≤ 2 ^ (p * binaryEntropy z) := by
    subst bits
    exact ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _, card_small_le_entropy z0 half (Nat.floor_le (by positivity))⟩
  obtain ⟨a, a1, a2, countA⟩ := floor (z := 1 / 2 - η) (by linarith) (by linarith)
  obtain ⟨b, b1, b2, countB⟩ := floor δ0 half
  have rareA := rare gap' countA
  have rareB := rare gap (S := 2 ^ (x * p) * card (Small ι b))
    (by rw [mul_add, Real.rpow_add two_pos, mul_comm x]; gcongr)
  have halfp := mul_le_mul_of_nonneg_left half (p.cast_nonneg (α := ℝ))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show a + b ≤ p by exact_mod_cast (by linarith : (a + b : ℝ) ≤ p))
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le (show a + a ≤ p by exact_mod_cast (by linarith : (a + a : ℝ) ≤ p))
  have one : (2 : ℝ) ^ (-(γ * p)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (by positivity))
  have sixth : 6 * card code.Query * card (Small ι a) ≤ 2 ^ p := by
    exact_mod_cast rareA.trans (mul_le_of_le_one_left (by positivity) one)
  obtain ⟨T, degree, thin⟩ := exists_low_degree_indicator code U (e := 2 * t * u) (bits.trans hk).le (bits.trans hk').le
    (by rw [bits]; linarith [Nat.mul_le_mul_right (card code.Point * (2 * t * u)) sixth, Nat.zero_le (card U)])
  generalize card code.Point * (2 * t * u) = W at thin twice
  refine ⟨T, fun y u u' => HasDegreeLEIn.mono (degree y u u') (Nat.le_floor ?_), fun m n _ _ f π shape => ?_⟩
  · have hk : (p : ℝ) = a + b + k := by exact_mod_cast hk
    have hk' : (p : ℝ) = a + a + k' := by exact_mod_cast hk'
    rw [slack]; push_cast; linarith
  -- The column space is counted once for each row of `f`, which is why it has to be the smaller of the two.
  have rank := (Nat.cast_le (α := ℝ)).2 (thin π m n f)
  have unit (y) : f y ⊗ₖ (if π = y then 1 else 0 : Matrix U U F2) = if π = y then f y ⊗ₖ 1 else 0 := by split_ifs <;> simp
  simp only [kronecker_add, Finset.sum_add_distrib, unit, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at rank
  refine rank.trans ?_
  have twice : (card U : ℝ) = 2 ^ p * W / 2 := by rw [eq_div_iff two_ne_zero, mul_comm]; exact_mod_cast twice.symm
  have area : (0 : ℝ) ≤ card n * W := by positivity
  rw [twice]
  push_cast
  linarith [mul_le_mul_of_nonneg_left rareA area, mul_le_mul_of_nonneg_left rareB area,
    mul_le_mul_of_nonneg_right shape (show (0 : ℝ) ≤ card code.Query * (card (Small ι b) * W) by positivity)]

/-- **Square matrices:** any fraction `θ` of the full degree suffices. -/
theorem truncates_square {θ : ℝ} (pos : 0 < θ) (upper : θ ≤ 1 / 2) : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ p : ℕ in atTop,
    ∀ (ι U : Type) [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U],
      card ι = p → 2 ^ (3 * p) ∣ card U → Truncates ι U ⌊θ * p⌋₊ 1 (2 ^ (-(γ * p))) := by
  simpa only [zero_mul, Real.rpow_zero] using truncates (x := 0) (δ := 1 / 2 - θ / 2) le_rfl (by linarith) (by linarith)
    ((zero_add _).trans_lt (binaryEntropy_lt_one (by linarith) (by linarith) (by intro; linarith))) (by linarith) upper

/-- **Tall matrices:** less than half of the full degree suffices. -/
theorem truncates_tall {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) : ∃ θ γ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 < γ ∧ ∀ᶠ p : ℕ in atTop,
    ∃ T : Small (Fin p) ⌊θ * p⌋₊ → (Fin p → F2) → Matrix (Fin (2 ^ (3 * p))) (Fin (2 ^ (3 * p))) F2,
      ∀ (m b : Type) [Fintype m] [Fintype b] (f : (Fin p → F2) → Matrix m b F2) (v), (card m : ℝ) ≤ 2 ^ (x * p) * card b →
        ((f v ⊗ₖ 1 + ∑ J : Small (Fin p) ⌊θ * p⌋₊, (∏ i ∈ J.1, v i) • ∑ π, f π ⊗ₖ T J π).rank : ℝ) ≤
          2 ^ (-(γ * p)) * card b * 2 ^ (3 * p) := by
  obtain ⟨δ, δ0, half, entropy⟩ := exists_binaryEntropy_le (ε := (1 - x) / 2) (by linarith)
  obtain ⟨γ, γ0, h⟩ := truncates (θ := 1 / 2 - δ / 2) x0 δ0.le half (by linarith [entropy δ δ0.le le_rfl]) (by linarith) (by linarith)
  refine ⟨1 / 2 - δ / 2, γ, by linarith, by linarith, γ0, h.mono fun p h => ?_⟩
  obtain ⟨T, degree, low⟩ := h (Fin p) (Fin (2 ^ (3 * p))) (card_fin p) (by simp)
  choose c value using fun y u u' => exists_coefficients (degree y u u')
  refine ⟨fun J y => of fun u u' => c y u u' J, fun m b _ _ f v shape => ?_⟩
  have same : ∑ J : Small (Fin p) ⌊(1 / 2 - δ / 2) * p⌋₊, (∏ i ∈ J.1, v i) • ∑ π, f π ⊗ₖ of (fun u u' => c π u u' J) =
      ∑ y, f y ⊗ₖ T v y := by
    ext ⟨i, u⟩ ⟨j, u'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, kronecker_apply, of_apply, value, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  rw [same]
  exact (low m b f v shape).trans_eq (by simp)

end OneHardCode
