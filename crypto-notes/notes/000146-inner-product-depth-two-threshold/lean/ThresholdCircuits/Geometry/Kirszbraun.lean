import ThresholdCircuits.Geometry.EightPoint

/-!
# Kirszbraun's extension theorem, approximately

Suppose that some points of a Euclidean space have been placed in a space of nonpositive curvature, with no distance
longer than before. To place one more, start anywhere, and take a small step towards a point that is too far away, again
and again. The Euclidean average of the directions of these steps tends to zero, and with it the largest error.
-/

namespace ThresholdCircuits.Geometry

open Finset RealInnerProductSpace

variable {E : Type}

/-- The members of `𝒦` are the distances between the images of the points under the allowed placements. A point outside
`P` can be moved towards another, and then the CN inequality holds. -/
structure Movable (P : Finset E) (𝒦 : Set (E → E → ℝ)) : Prop where
  metric : ∀ d ∈ 𝒦, IsPseudometric d
  move : ∀ d ∈ 𝒦, ∀ F ⊇ P, ∀ x ∉ F, ∀ z ∈ F, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d' ∈ 𝒦, (∀ p ∈ F, ∀ q ∈ F, d' p q = d p q) ∧
    ∀ q ∈ F, d' q x ^ 2 ≤ (1 - t) * d q x ^ 2 + t * d q z ^ 2 - t * (1 - t) * d x z ^ 2

variable [NormedAddCommGroup E]

/-- On `F`, the squared distances exceed the Euclidean ones by at most `δ`. -/
def ShortOn (F : Finset E) (δ : ℝ) (d : E → E → ℝ) : Prop := ∀ p ∈ F, ∀ q ∈ F, d p q ^ 2 ≤ dist p q ^ 2 + δ

variable [InnerProductSpace ℝ E] {P F : Finset E} {𝒦 : Set (E → E → ℝ)} {d₀ : E → E → ℝ} {δ : ℝ}

/-- One more point can be placed, at twice the error. -/
theorem Movable.place (movable : Movable P 𝒦) (sub : P ⊆ F) {x : E} (new : x ∉ F) (δ0 : 0 < δ) (mem : d₀ ∈ 𝒦)
    (short : ShortOn F δ d₀) : ∃ d ∈ 𝒦, ShortOn F δ d ∧ ∀ q ∈ F, d q x ^ 2 ≤ dist q x ^ 2 + 2 * δ := by
  simp only [dist_eq_norm]
  by_contra! far
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt δ0 (∑ q ∈ F, ‖q - x‖ ^ 2 + δ)
  have total : 0 ≤ ∑ q ∈ F, ‖q - x‖ ^ 2 := by positivity
  have t1 : 0 ≤ 1 - t := sub_nonneg.2 (le_of_mul_le_mul_left (by linarith [mul_nonneg total t0.le]) δ0)
  have slow (z) (hz : z ∈ F) : t * (t * ‖z - x‖ ^ 2) ≤ t * ((1 - t) * δ) := by
    have := single_le_sum (f := fun q => ‖q - x‖ ^ 2) (fun _ _ => sq_nonneg _) hz
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left this t0.le]) t0.le
  -- The vector `v` is the running average of the directions.
  let Reached (c : ℝ) : Prop := ∃ d ∈ 𝒦, ShortOn F δ d ∧ ∃ v : E, ‖v‖ ^ 2 ≤ c ∧
    ∀ q ∈ F, d q x ^ 2 ≤ ‖q - x‖ ^ 2 - 2 * ⟪v, q - x⟫ + c + δ
  have step (c : ℝ) : Reached c → t ^ 2 * δ < c * (1 + t) ∧ Reached (c * (1 - t)) := by
    rintro ⟨d, mem, short, v, norm, near⟩
    obtain ⟨z, hz, long⟩ := far d mem short
    have against : 2 * ⟪v, z - x⟫ < c - δ := by linarith [near z hz]
    have square (s : ℝ) :
        ‖s • v + t • (z - x)‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 + 2 * (t * (s * ⟪v, z - x⟫)) + t ^ 2 * ‖z - x‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_smul_left]
      simp [norm_smul, mul_pow]
    obtain ⟨d', mem', same, curved⟩ := movable.move d mem F sub x new z hz t ⟨t0.le, sub_nonneg.1 t1⟩
    refine ⟨?_, d', mem', fun p hp q hq => same p hp q hq ▸ short p hp q hq, (1 - t) • v + t • (z - x), ?_,
      fun q hq => (curved q hq).trans ?_⟩
    · linarith [mul_lt_mul_of_pos_left against t0, slow z hz, (sq_nonneg _).trans_eq (square 1)]
    · linarith [square (1 - t), mul_le_mul_of_nonneg_left norm (sq_nonneg (1 - t)), slow z hz,
        mul_le_mul_of_nonneg_left against.le (mul_nonneg t0.le t1)]
    · have side := short q hq z hz
      rw [dist_eq_norm', ← sub_sub_sub_cancel_right z q x, norm_sub_sq_real] at side
      rw [(movable.metric d mem).symm x z, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left (near q hq) t1, mul_le_mul_of_nonneg_left side t0.le,
        mul_le_mul_of_nonneg_left long.le (mul_nonneg t0.le t1), slow z hz, mul_nonneg (mul_nonneg t0.le t1) δ0.le]
  have reached (n : ℕ) : Reached ((∑ q ∈ F, d₀ q x ^ 2) * (1 - t) ^ n) := by
    induction n with
    | zero =>
      refine ⟨d₀, mem, short, 0, by simpa using sum_nonneg fun q _ => sq_nonneg (d₀ q x), fun q hq => ?_⟩
      rw [inner_zero_left]
      linarith [single_le_sum (f := fun q => d₀ q x ^ 2) (fun _ _ => sq_nonneg _) hq, sq_nonneg ‖q - x‖]
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact (step _ ih).2
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt (mul_pos (pow_pos t0 2) δ0) ((∑ q ∈ F, d₀ q x ^ 2) * (1 + t))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one η0 (sub_lt_self 1 t0)
  linarith [(step _ (reached n)).1, mul_le_mul_of_nonneg_left hn.le
    (mul_nonneg (sum_nonneg (s := F) fun q _ => sq_nonneg (d₀ q x)) (add_pos one_pos t0).le)]

/-- **Kirszbraun's theorem,** for finitely many new points and with an arbitrarily small error. -/
theorem Movable.extend [DecidableEq E] (movable : Movable P 𝒦) (mem : d₀ ∈ 𝒦) (short : ShortOn P 0 d₀)
    (F : Finset E) (δ0 : 0 < δ) : ∃ d ∈ 𝒦, ShortOn (P ∪ F) δ d := by
  induction F using Finset.induction_on generalizing δ with
  | empty => exact ⟨d₀, mem, fun p hp q hq => by linarith [short p (by simpa using hp) q (by simpa using hq)]⟩
  | insert x F _ ih =>
    rw [union_insert]
    by_cases new : x ∈ P ∪ F
    · rw [insert_eq_of_mem new]
      exact ih δ0
    obtain ⟨d₁, mem₁, short₁⟩ := ih (half_pos δ0)
    obtain ⟨d, mem, short, near⟩ := movable.place subset_union_left new (half_pos δ0) mem₁ short₁
    refine ⟨d, mem, fun p hp q hq => ?_⟩
    rcases mem_insert.1 hp with ep | hp <;> rcases mem_insert.1 hq with eq | hq
    · rw [ep, eq, (movable.metric d mem).self, dist_self]
      linarith
    · rw [ep, (movable.metric d mem).symm, dist_comm]
      linarith [near q hq]
    · rw [eq]
      linarith [near p hp]
    · linarith [short p hp q hq]

end ThresholdCircuits.Geometry
