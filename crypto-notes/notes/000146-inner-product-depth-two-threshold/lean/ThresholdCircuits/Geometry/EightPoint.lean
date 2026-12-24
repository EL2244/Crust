import Mathlib

/-!
# The eight-point inequality

This is what the crossing identity says about a metric that no reduction can decrease. Two segments `ac` and `bd` are
redrawn twice, once through `o, o'` and once through `w, w'`, and what they save is bounded in terms of `|oo'|` and
`|ww'|`. The inequality survives pull-backs, scaling, limits and `ℓ₂`-sums.
-/

namespace ThresholdCircuits.Geometry

open Filter Topology Finset

variable {X Y ι : Type} {ρ : X → X → ℝ}

/-- The function `ρ` is a pseudometric. This is a property and not a structure on `X`, because duality produces bare
functions, many on the same space. Symmetry follows from this form of the triangle inequality. -/
structure IsPseudometric (ρ : X → X → ℝ) : Prop where
  self : ∀ x, ρ x x = 0
  le_add : ∀ x y z, ρ x y ≤ ρ z x + ρ z y

namespace IsPseudometric

theorem symm (h : IsPseudometric ρ) (x y : X) : ρ x y = ρ y x := by
  linarith [h.le_add x y y, h.le_add y x x, h.self x, h.self y]

theorem nonneg (h : IsPseudometric ρ) (x y : X) : 0 ≤ ρ x y := by linarith [h.le_add y y x, h.self y]

theorem triangle (h : IsPseudometric ρ) (x y z : X) : ρ x z ≤ ρ x y + ρ y z := h.symm y x ▸ h.le_add x z y

theorem abs_sub_le (h : IsPseudometric ρ) (z x y : X) : |ρ z y - ρ z x| ≤ ρ x y :=
  abs_le.2 ⟨by linarith [h.triangle z y x, h.symm x y], by linarith [h.triangle z x y]⟩

theorem congr (h : IsPseudometric ρ) {x y : X} (zero : ρ x y = 0) (z : X) : ρ z x = ρ z y := by
  linarith [h.triangle z y x, h.symm x y, h.triangle z x y]

end IsPseudometric

/-- What the segment `ac` saves in two drawings, if the steps from `o` to `o'` and from `w` to `w'` are free. -/
def saving (ρ : X → X → ℝ) (a c o o' w w' : X) : ℝ := 2 * ρ a c - (ρ a o + ρ c o' + ρ a w + ρ c w')

/-- A pseudometric that satisfies the eight-point inequality. -/
structure IsEightPoint (ρ : X → X → ℝ) : Prop extends IsPseudometric ρ where
  eight : ∀ (a b c d o o' w w' : X) (p q : ℝ), 0 ≤ p → 0 ≤ q →
    p * saving ρ a c o o' w w' + q * saving ρ b d o o' w' w ≤ p ^ 2 + q ^ 2 + (ρ o o' ^ 2 + ρ w w' ^ 2) / 2

namespace IsEightPoint

theorem comp (h : IsEightPoint ρ) (f : Y → X) : IsEightPoint fun x y => ρ (f x) (f y) :=
  ⟨⟨fun _ => h.self _, fun _ _ _ => h.le_add ..⟩, fun _ _ _ _ _ _ _ _ => h.eight _ _ _ _ _ _ _ _⟩

theorem const_mul (h : IsEightPoint ρ) {t : ℝ} (pos : 0 < t) : IsEightPoint fun x y => t * ρ x y where
  self x := by rw [h.self, mul_zero]
  le_add x y z := mul_add t _ _ ▸ mul_le_mul_of_nonneg_left (h.le_add x y z) pos.le
  eight a b c d o o' w w' p q hp hq := by
    obtain ⟨p, p0, rfl⟩ : ∃ p', 0 ≤ p' ∧ t * p' = p := ⟨p / t, div_nonneg hp pos.le, mul_div_cancel₀ _ pos.ne'⟩
    obtain ⟨q, q0, rfl⟩ : ∃ q', 0 ≤ q' ∧ t * q' = q := ⟨q / t, div_nonneg hq pos.le, mul_div_cancel₀ _ pos.ne'⟩
    have := mul_le_mul_of_nonneg_left (h.eight a b c d o o' w w' p q p0 q0) (sq_nonneg t)
    simp only [saving] at this ⊢
    linarith

theorem of_tendsto {l : Filter ι} [l.NeBot] {f : ι → X → X → ℝ} (h : ∀ᶠ i in l, IsEightPoint (f i))
    (lim : ∀ x y, Tendsto (f · x y) l (𝓝 (ρ x y))) : IsEightPoint ρ := by
  have saves (a c o o' w w' : X) : Tendsto (fun i => saving (f i) a c o o' w w') l (𝓝 (saving ρ a c o o' w w')) :=
    ((lim a c).const_mul 2).sub ((((lim a o).add (lim c o')).add (lim a w)).add (lim c w'))
  exact ⟨⟨fun x => tendsto_nhds_unique (lim x x) (tendsto_const_nhds.congr' (h.mono fun i hi => (hi.self x).symm)),
    fun x y z => le_of_tendsto_of_tendsto (lim x y) ((lim z x).add (lim z y)) (h.mono fun i hi => hi.le_add x y z)⟩,
    fun a b c d o o' w w' p q hp hq =>
      le_of_tendsto_of_tendsto (((saves a c o o' w w').const_mul p).add ((saves b d o o' w' w).const_mul q))
        (((((lim o o').pow 2).add ((lim w w').pow 2)).div_const 2).const_add _)
        (h.mono fun i hi => hi.eight a b c d o o' w w' p q hp hq)⟩

/-- In an `ℓ₂`-sum, each summand gets a share of `p` in proportion to its length of `ac`. -/
theorem sqrt_sum {f : ι → X → X → ℝ} (s : Finset ι) (h : ∀ i, IsEightPoint (f i)) :
    IsEightPoint fun x y => √(∑ i ∈ s, f i x y ^ 2) := by
  generalize hρ : (fun x y => √(∑ i ∈ s, f i x y ^ 2)) = ρ
  have nonneg (x y : X) : 0 ≤ ρ x y := hρ ▸ Real.sqrt_nonneg _
  have square (x y : X) : ρ x y ^ 2 = ∑ i ∈ s, f i x y ^ 2 := hρ ▸ Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have cauchy (x y u v : X) : ∑ i ∈ s, f i x y * f i u v ≤ ρ x y * ρ u v := hρ ▸ Real.sum_mul_le_sqrt_mul_sqrt ..
  have shares (a c o o' w w' : X) {p : ℝ} (hp : 0 ≤ p) : ∃ P : ι → ℝ, (∀ i, 0 ≤ P i) ∧
      p * saving ρ a c o o' w w' - p ^ 2 ≤ ∑ i ∈ s, (P i * saving (f i) a c o o' w w' - P i ^ 2) := by
    rcases (nonneg a c).eq_or_lt with zero | pos
    · have : saving ρ a c o o' w w' ≤ 0 := by
        rw [saving]
        linarith [nonneg a o, nonneg c o', nonneg a w, nonneg c w']
      exact ⟨fun _ => 0, fun _ => le_rfl, by simpa using (mul_nonpos_of_nonneg_of_nonpos hp this).trans (sq_nonneg p)⟩
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ t * ρ a c = p := ⟨p / ρ a c, div_nonneg hp pos.le, div_mul_cancel₀ _ pos.ne'⟩
    refine ⟨fun i => t * f i a c, fun i => mul_nonneg ht ((h i).nonneg a c), ?_⟩
    have expand (i : ι) : t * f i a c * saving (f i) a c o o' w w' - (t * f i a c) ^ 2 = (2 * t - t ^ 2) * f i a c ^ 2 -
        t * (f i a c * f i a o + f i a c * f i c o' + f i a c * f i a w + f i a c * f i c w') := by
      rw [saving]
      ring
    simp only [expand, sum_sub_distrib]
    rw [← mul_sum, ← mul_sum, ← square, sum_add_distrib, sum_add_distrib, sum_add_distrib, saving]
    linarith [mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (cauchy a c a o) (cauchy a c c o')) (cauchy a c a w)) (cauchy a c c w')) ht]
  refine ⟨⟨fun x => by simp [← hρ, (h _).self], fun x y z => ?_⟩, fun a b c d o o' w w' p q hp hq => ?_⟩
  · have := sum_le_sum (s := s) fun i _ => pow_le_pow_left₀ ((h i).nonneg x y) ((h i).le_add x y z) 2
    simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum, ← square] at this
    exact le_of_sq_le_sq (by linarith [cauchy z x z y]) (add_nonneg (nonneg z x) (nonneg z y))
  · obtain ⟨P, hP, leP⟩ := shares a c o o' w w' hp
    obtain ⟨Q, hQ, leQ⟩ := shares b d o o' w' w hq
    have := sum_le_sum (s := s) fun i _ => (h i).eight a b c d o o' w w' (P i) (Q i) (hP i) (hQ i)
    simp only [sum_add_distrib, ← sum_div, ← square] at this
    rw [sum_sub_distrib] at leP leQ
    linarith

end IsEightPoint

end ThresholdCircuits.Geometry
