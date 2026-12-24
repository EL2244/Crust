import DelsarteLimit.Bias.Spreads
import DelsarteLimit.Codes.LowestFrequency

/-! # Distances become inner products (Theorem 13.1, Step 3)

A *rectangle* is a product `X × Y` of subsets of two spheres around a centre. On a rectangle the mass is constant, and
the distance is a constant minus twice an inner product. So either the distances are unbiased there, or by Lemma 12.1
the inner product is biased at the lowest frequency. In the second case the kernel of Step 4 bounds the whole mass of
the rectangle. -/

noncomputable section

open Finset

namespace DelsarteLimit

variable {p N : ℕ} [Fact p.Prime] {m : ZMod p} {ξ : Fin N → Bool} {X Y : Finset (Fin N → Bool)} {ρ a B W : ℝ}
  {G : Bool → Bool → ℝ} {f g : (Fin N → Bool) → ℂ}

/-- The word `x`, seen from the centre `ξ`, as a vector modulo `p`. -/
def asVector (p : ℕ) (ξ x : Fin N → Bool) (l : Fin N) : ZMod p := if centred ξ x l then 1 else 0

theorem asVector_injective (ξ : Fin N → Bool) : Function.Injective (asVector p ξ) := by
  refine fun x y e => funext fun l => ?_
  have := congrFun e l
  revert this
  unfold asVector centred
  cases x l <;> cases y l <;> cases ξ l <;> simp

/-- `d(x, y) = |u| + |v| - 2 ⟨u, v⟩`. -/
theorem hammingDist_eq_dotProduct (ξ x y : Fin N → Bool) :
    (hammingDist x y : ZMod p) = hammingDist x ξ + hammingDist y ξ - 2 * (asVector p ξ x ⬝ᵥ asVector p ξ y) := by
  simp only [hammingDist_eq_sum, Nat.cast_sum, dotProduct, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  unfold asVector centred
  cases x l <;> cases y l <;> cases ξ l <;> simp <;> ring

/-- The lowest frequency of the inner product is a product kernel. -/
theorem stdAddChar_dotProduct (ξ x y : Fin N → Bool) : ZMod.stdAddChar (asVector p ξ x ⬝ᵥ asVector p ξ y) =
    tensor (powerKernel (ZMod.stdAddChar (1 : ZMod p))) (centred ξ x) (centred ξ y) := by
  rw [dotProduct, AddChar.map_sum_eq_prod]
  refine prod_congr rfl fun l _ => ?_
  unfold asVector powerKernel
  cases centred ξ x l <;> cases centred ξ y l <;> simp

/-- The bias between two sets of words, seen as vectors. -/
theorem biasAtLeast_image : BiasAtLeast m (X.image (asVector p ξ)) (Y.image (asVector p ξ)) a ↔
    ∃ f g : (Fin N → Bool) → ℂ, (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      a ≤ ‖∑ x ∈ X, ∑ y ∈ Y, f x * g y * ZMod.stdAddChar (m * (asVector p ξ x ⬝ᵥ asVector p ξ y))‖ / (#X * #Y) := by
  have inj := asVector_injective (p := p) ξ
  obtain ⟨back, hback⟩ := inj.hasLeftInverse
  simp only [biasAtLeast_iff, sum_image inj.injOn, card_image_of_injective _ inj]
  exact ⟨fun ⟨f, g, hf, hg, h⟩ => ⟨_, _, fun _ => hf _, fun _ => hg _, h⟩, fun ⟨f, g, hf, hg, h⟩ =>
    ⟨fun v => f (back v), fun v => g (back v), fun _ => hf _, fun _ => hg _, by simpa only [hback _] using h⟩⟩

/-- The contribution of the triple `(x, y, ξ)` to the bias of the distances at frequency `m`. -/
def biasTerm (ρ : ℝ) (m : ZMod p) (f g : (Fin N → Bool) → ℂ) (ξ x y : Fin N → Bool) : ℂ :=
  f x * g y * ((noiseMass ρ ξ x * noiseMass ρ ξ y : ℝ) * ZMod.stdAddChar (m * hammingDist x y : ZMod p))

theorem norm_biasTerm_le (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (x y : Fin N → Bool) :
    ‖biasTerm ρ m f g ξ x y‖ ≤ noiseMass ρ ξ x * noiseMass ρ ξ y := by
  have pos := mul_pos (noiseMass_pos hρ ξ x) (noiseMass_pos hρ ξ y)
  rw [biasTerm, norm_mul, norm_mul, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_of_nonneg pos.le]
  exact mul_le_of_le_one_left pos.le (mul_le_one₀ (hf x) (norm_nonneg _) (hg y))

/-- On a rectangle, a bias of the distances at frequency `m` is a bias of the inner product at frequency `-2 m`. -/
theorem norm_sum_biasTerm_eq {i j : ℕ} (hX : ∀ x ∈ X, hammingDist x ξ = i) (hY : ∀ y ∈ Y, hammingDist y ξ = j)
    (W_pos : 0 < W) (hW : ∀ x ∈ X, ∀ y ∈ Y, noiseMass ρ ξ x * noiseMass ρ ξ y = W) :
    ‖∑ x ∈ X, ∑ y ∈ Y, biasTerm ρ m f g ξ x y‖ =
      W * ‖∑ x ∈ X, ∑ y ∈ Y, f x * g y * ZMod.stdAddChar (-2 * m * (asVector p ξ x ⬝ᵥ asVector p ξ y))‖ := by
  have factor : ∑ x ∈ X, ∑ y ∈ Y, biasTerm ρ m f g ξ x y = W * ZMod.stdAddChar (m * (i + j) : ZMod p) *
      ∑ x ∈ X, ∑ y ∈ Y, f x * g y * ZMod.stdAddChar (-2 * m * (asVector p ξ x ⬝ᵥ asVector p ξ y)) := by
    simp only [mul_sum]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have : m * hammingDist x y = m * (i + j) + -2 * m * (asVector p ξ x ⬝ᵥ asVector p ξ y) := by
      rw [hammingDist_eq_dotProduct ξ, hX x hx, hY y hy]
      ring
    rw [biasTerm, hW x hx y hy, this, AddChar.map_add_eq_mul]
    ring
  rw [factor, norm_mul, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_of_nonneg W_pos.le]

/-- If a rectangle has bias `1 / B` at the lowest frequency, then its mass is at most `B` times the average of the sums
of the kernel over `X × X` and `Y × Y`. -/
theorem BiasAtLeast.mass_le (h : BiasAtLeast 1 (X.image (asVector p ξ)) (Y.image (asVector p ξ)) B⁻¹)
    (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (hB : 0 < B) (hG : Majorizes G (powerKernel (ZMod.stdAddChar (1 : ZMod p))))
    (pos : (0 : ℝ) < #X * #Y) (W_pos : 0 < W) (hW : ∀ x ∈ X, ∀ y ∈ Y, noiseMass ρ ξ x * noiseMass ρ ξ y = W) :
    2 * (W * (#X * #Y)) ≤ B * (∑ x ∈ X, ∑ y ∈ X, kernelTerm ρ G ξ x y + ∑ x ∈ Y, ∑ y ∈ Y, kernelTerm ρ G ξ x y) := by
  obtain ⟨f, g, hf, hg, biased⟩ := biasAtLeast_image.1 h
  rw [le_div_iff₀ pos, inv_mul_le_iff₀ hB] at biased
  simp only [one_mul, stdAddChar_dotProduct] at biased
  generalize powerKernel (ZMod.stdAddChar (1 : ZMod p)) = K at hG biased
  have cauchy_schwarz :=
    (((hG.tensor N).comp (centred ξ)).scale fun x => (noiseMass_pos hρ ξ x).le).norm_sum_le X Y hf hg
  have constant :
      ∑ x ∈ X, ∑ y ∈ Y, f x * g y * ((noiseMass ρ ξ x * noiseMass ρ ξ y : ℝ) * tensor K (centred ξ x) (centred ξ y)) =
        W * ∑ x ∈ X, ∑ y ∈ Y, f x * g y * tensor K (centred ξ x) (centred ξ y) := by
    simp only [mul_sum]
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [hW x hx y hy]; ring
  rw [constant, norm_mul, Complex.norm_of_nonneg W_pos.le] at cauchy_schwarz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cauchy_schwarz hB.le)
  linarith [mul_le_mul_of_nonneg_left biased W_pos.le]

/-! From here on, Lemma 12.1 turns a bias `a` at frequency `-2 m` into a bias `1 / B` at the lowest frequency. -/

variable (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (ha : 0 ≤ a) (hB : 0 < B)
  (spreads : ∀ S T : Finset (Fin N → ZMod p), BiasAtLeast (-2 * m) S T a → BiasAtLeast 1 S T B⁻¹)
  (hG : Majorizes G (powerKernel (ZMod.stdAddChar (1 : ZMod p)))) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)

include hρ ha hB spreads hG hf hg

/-- A rectangle inside `U × U` contributes at most `a` times the mass of `U × U` plus `B` times its kernel sum. -/
theorem norm_sum_rectangle_le {U : Finset (Fin N → Bool)} {i j : ℕ} (hXU : X ⊆ U) (hYU : Y ⊆ U)
    (hX : ∀ x ∈ X, hammingDist x ξ = i) (hY : ∀ y ∈ Y, hammingDist y ξ = j) :
    ‖∑ x ∈ X, ∑ y ∈ Y, biasTerm ρ m f g ξ x y‖ ≤
      ∑ x ∈ U, ∑ y ∈ U, (a * kernelTerm ρ 1 ξ x y + B * kernelTerm ρ G ξ x y) := by
  have enlarge {G : Bool → Bool → ℝ} (hG : ∀ u v, 0 ≤ G u v) {X Y} (hX : X ⊆ U) (hY : Y ⊆ U) :
      ∑ x ∈ X, ∑ y ∈ Y, kernelTerm ρ G ξ x y ≤ ∑ x ∈ U, ∑ y ∈ U, kernelTerm ρ G ξ x y :=
    (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hY fun _ _ _ => kernelTerm_nonneg hρ hG _ _).trans
      (sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => sum_nonneg fun _ _ => kernelTerm_nonneg hρ hG _ _)
  have nonneg {G : Bool → Bool → ℝ} (hG : ∀ u v, 0 ≤ G u v) : 0 ≤ ∑ x ∈ U, ∑ y ∈ U, kernelTerm ρ G ξ x y :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => kernelTerm_nonneg hρ hG _ _
  have one (u v : Bool) : 0 ≤ (1 : Bool → Bool → ℝ) u v := zero_le_one
  simp only [sum_add_distrib, ← mul_sum]
  -- Every pair of the rectangle has the same mass `W`.
  have ρ_pos := hρ.1
  have ρ_lt : 0 < 1 - ρ := by linarith [hρ.2]
  obtain ⟨W, W_pos, hW⟩ : ∃ W > 0, ∀ x ∈ X, ∀ y ∈ Y, noiseMass ρ ξ x * noiseMass ρ ξ y = W :=
    ⟨ρ ^ i * (1 - ρ) ^ (N - i) * (ρ ^ j * (1 - ρ) ^ (N - j)), by positivity,
      fun x hx y hy => by rw [noiseMass_eq, noiseMass_eq, hX x hx, hY y hy]⟩
  have mass : ∑ x ∈ X, ∑ y ∈ Y, noiseMass ρ ξ x * noiseMass ρ ξ y = W * (#X * #Y) := by
    rw [sum_congr rfl fun x hx => sum_congr rfl (hW x hx)]
    simp only [sum_const, nsmul_eq_mul]
    ring
  obtain small | large := le_or_gt
    ‖∑ x ∈ X, ∑ y ∈ Y, f x * g y * ZMod.stdAddChar (-2 * m * (asVector p ξ x ⬝ᵥ asVector p ξ y))‖ (a * (#X * #Y))
  · -- If the bias is at most `a`, the first summand is enough.
    have part := enlarge one hXU hYU
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => kernelTerm_one x y, mass] at part
    rw [norm_sum_biasTerm_eq hX hY W_pos hW]
    linarith [mul_le_mul_of_nonneg_left small W_pos.le, mul_le_mul_of_nonneg_left part ha,
      mul_nonneg hB.le (nonneg hG.nonneg)]
  · -- Otherwise it spreads to the lowest frequency, and the second summand exceeds the whole mass.
    have X_ne : X.Nonempty := nonempty_iff_ne_empty.2 fun e => by simp [e] at large
    have Y_ne : Y.Nonempty := nonempty_iff_ne_empty.2 fun e => by simp [e] at large
    have pos : (0 : ℝ) < #X * #Y := by exact_mod_cast Nat.mul_pos X_ne.card_pos Y_ne.card_pos
    have lowest := spreads _ _ (biasAtLeast_image.2 ⟨f, g, hf, hg, (le_div_iff₀ pos).2 large.le⟩)
    have squares := add_le_add (enlarge hG.nonneg hXU hXU) (enlarge hG.nonneg hYU hYU)
    have whole : ‖∑ x ∈ X, ∑ y ∈ Y, biasTerm ρ m f g ξ x y‖ ≤ W * (#X * #Y) :=
      mass ▸ norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun y _ => norm_biasTerm_le hρ hf hg x y
    linarith [lowest.mass_le hρ hB hG pos W_pos hW, mul_le_mul_of_nonneg_left squares hB.le, mul_nonneg ha (nonneg one)]

/-- Inequality (13.4) for one centre, with the bias at the lowest frequency replaced by a positive kernel. The square
`U × U` splits into `(N + 1)²` rectangles. -/
theorem norm_sum_biasTerm_le (U : Finset (Fin N → Bool)) : ‖∑ x ∈ U, ∑ y ∈ U, biasTerm ρ m f g ξ x y‖ ≤
    ∑ x ∈ U, ∑ y ∈ U, (N + 1) ^ 2 * (a * kernelTerm ρ 1 ξ x y + B * kernelTerm ρ G ξ x y) := by
  have spheres {F : (Fin N → Bool) → ℂ} {C : ℝ} (h : ∀ i, ‖∑ x ∈ U with hammingDist x ξ = i, F x‖ ≤ C) :
      ‖∑ x ∈ U, F x‖ ≤ (N + 1) * C := by
    rw [← sum_fiberwise_of_maps_to fun x _ => mem_range_succ_iff.2 (hammingDist_le_length x ξ)]
    exact (norm_sum_le_of_le _ fun i _ => h i).trans (by simp)
  simp only [← mul_sum]
  rw [sq, mul_assoc]
  refine spheres fun i => ?_
  rw [sum_comm]
  refine spheres fun j => ?_
  rw [sum_comm]
  exact norm_sum_rectangle_le hρ ha hB spreads hG hf hg (filter_subset _ _) (filter_subset _ _)
    (fun _ h => (mem_filter.1 h).2) fun _ h => (mem_filter.1 h).2

end DelsarteLimit
