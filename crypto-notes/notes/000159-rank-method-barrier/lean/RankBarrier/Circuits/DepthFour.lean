import RankBarrier.Circuits.OneProduct

/-!
# Products of forms of low degree

Start with one factor of degree `d`, and halve any factor of degree above `b` until none is left. Each halving multiplies
the rank ratio by `2n + 6`, and fewer than `2d/b` factors result.
-/

namespace RankBarrier

open MvPolynomial
open scoped Pointwise

/-- The number of factors at the end. -/
def factorCount (d b : ℕ) : ℕ :=
  if b < d ∧ 2 ≤ d then factorCount (d / 2) b + factorCount (d - d / 2) b else 1

/-- The products of forms of the resulting degrees. -/
def productCone (n d b : ℕ) (F : Type) [Field F] : Set (MvPolynomial (Fin n) F) :=
  if b < d ∧ 2 ≤ d then productCone n (d / 2) b F * productCone n (d - d / 2) b F else forms n d F

variable {F : Type} [Field F] {n d b : ℕ}

theorem factorCount_pos : 0 < factorCount d b := by fun_induction factorCount d b <;> omega

/-- Every factor has degree at least `b/2`, and not all of them have exactly that degree. -/
theorem factorCount_mul_lt (hb : 1 ≤ b) (hd : b ≤ d) : factorCount d b * b < 2 * d := by
  suffices (b ≤ 2 * d → factorCount d b * b ≤ 2 * d) ∧ (b < 2 * d → factorCount d b * b < 2 * d) by omega
  clear hd
  fun_induction factorCount d b
  · rw [add_mul]
    omega
  · omega

theorem isCone_productCone : IsCone F (productCone n d b F) := by
  fun_induction productCone n d b F with
  | case1 _ _ ih => exact ih.image2 (LinearMap.mul F _) _
  | case2 d => exact isCone_submodule (homogeneousSubmodule (Fin n) F d)

theorem productCone_subset : productCone n d b F ⊆ forms n d F := by
  fun_induction productCone n d b F with
  | case1 d _ ih ih' =>
    rintro _ ⟨g, hg, h, hh, rfl⟩
    rw [← Nat.add_sub_cancel' (d.div_le_self 2)]
    exact IsHomogeneous.mul (ih hg) (ih' hh)
  | case2 => exact subset_rfl

theorem productCone_subset_pow (hb : 1 ≤ b) :
    productCone n d b F ⊆ {g | ∃ e ≤ b, IsHomogeneous g e} ^ factorCount d b := by
  fun_induction productCone n d b F with
  | case1 d large ih ih' =>
    rw [factorCount, ite_eq_left large, pow_add]
    exact Set.mul_subset_mul ih ih'
  | case2 d small =>
    rw [factorCount, ite_eq_right small, pow_one]
    exact fun f hf => ⟨d, by omega, hf⟩

/-- The products of `k` factors have rank ratio at most `(2n + 6)^(k - 1)`. -/
theorem rankRatio_productCone [Infinite F] :
    RankRatioLE F (productCone n d b F) (forms n d F) ((2 * n + 6) ^ (factorCount d b - 1)) := by
  fun_induction productCone n d b F with
  | case1 d large ih ih' =>
    have count : factorCount d b - 1 = (factorCount (d / 2) b - 1) + (factorCount (d - d / 2) b - 1) + 1 := by
      have := @factorCount_pos (d / 2) b
      have := @factorCount_pos (d - d / 2) b
      rw [factorCount, ite_eq_left large]
      omega
    rw [count, pow_succ, pow_add]
    exact (ih.image2 ih' (by positivity) (LinearMap.mul F _)).trans (rankRatio_form_products F n large.2) (by positivity)
  | case2 d small =>
    rw [factorCount, ite_eq_right small, Nat.sub_self, pow_zero]
    exact .of_subset subset_rfl

end RankBarrier
