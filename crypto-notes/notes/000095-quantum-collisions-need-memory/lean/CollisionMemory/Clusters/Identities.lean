import CollisionMemory.Clusters.Exponents
import CollisionMemory.Analysis.GramOrder

/-!
# The algebra of the exponents

Away from zero, each exponent is a combination of the quantities for a single cluster, `miss`, `miss₂` and `miss₃`. The
identities of Section 6.3 are checked there, and extend to all settings by continuity.
-/

noncomputable section
namespace CollisionMemory
open Finset Filter ComplexConjugate
variable {X : Type} [DecidableEq X] {β θ α : ℂ}

/-! ## One cluster -/

/-- For real `α`, the probability that one cluster misses `A`. -/
def miss (α : ℂ) (A : Finset X) : ℂ := Complex.exp (α ^ 2 * -A.card)

/-- The pairing, for one cluster, of missing `A'` at the setting `β` with missing `A` at the setting `α`. -/
def miss₂ (β α : ℂ) (A' A : Finset X) : ℂ := Complex.exp (β ^ 2 * -A'.card + α ^ 2 * -A.card + β * α * (A' ∩ A).card)

/-- Between these two, the matrix element of missing `U` at the setting `θ`. -/
def miss₃ (β θ α : ℂ) (A' U A : Finset X) : ℂ :=
  Complex.exp (β ^ 2 * -A'.card + θ ^ 2 * -U.card + α ^ 2 * -A.card + β * θ * (A' ∩ U).card + θ * α * (U ∩ A).card +
    β * α * ((A' ∩ A).card - (A' ∩ U ∩ A).card))

theorem mixedSlope_eq (hβ : β ≠ 0) (hα : α ≠ 0) (P' P Q : ℂ) : mixedSlope β P' α P Q =
    (Complex.exp (β * P' + α * P + β * α * Q) - Complex.exp (β * P') - Complex.exp (α * P) + 1) / (β * α) := by
  simp only [mixedSlope, expSlope, ite_eq_right hβ, ite_eq_right hα, ite_eq_right (mul_ne_zero hβ hα), Complex.exp_add]
  generalize Complex.exp (β * α * Q) = x, Complex.exp (β * P') = y, Complex.exp (α * P) = z
  field_simp
  ring

omit [DecidableEq X] in
theorem meanExponent_eq (hα : α ≠ 0) (A : Finset X) : meanExponent α A = (miss α A - 1) / α ^ 2 :=
  ite_eq_right (pow_ne_zero 2 hα)

theorem link_eq (hβ : β ≠ 0) (hα : α ≠ 0) (A' A : Finset X) :
    link β α A' A = (miss₂ β α A' A - miss β A' - miss α A + 1) / (β * α) := by
  have square (z n : ℂ) : z * -(z * n) = z ^ 2 * -n := by ring
  rw [link, mixedSlope_eq hβ hα, square, square]
  rfl

theorem tripleExponent_eq (hβ : β ≠ 0) (hα : α ≠ 0) (A' U A : Finset X) : tripleExponent β θ α A' U A =
    meanExponent β A' + meanExponent θ U + meanExponent α A + link β θ A' U + link θ α U A +
      (miss₃ β θ α A' U A - miss₂ β θ A' U - miss₂ θ α U A + miss θ U) / (β * α) := by
  rw [tripleExponent, mixedSlope_eq hβ hα, ← mul_div_assoc, mul_add, mul_sub (Complex.exp _), mul_sub (Complex.exp _),
    mul_one]
  simp only [← Complex.exp_add, miss, miss₂, miss₃]
  ring_nf

theorem miss₂_self (θ : ℂ) (U A : Finset X) : miss₂ θ θ U A = miss θ (U ∪ A) := by
  have count : ((U ∪ A).card + (U ∩ A).card : ℂ) = U.card + A.card := by exact_mod_cast card_union_add_card_inter U A
  exact congrArg Complex.exp (by linear_combination θ ^ 2 * count)

theorem miss₃_self (β θ : ℂ) (A' U A : Finset X) : miss₃ β θ θ A' U A = miss₂ β θ A' (U ∪ A) := by
  have count (U A : Finset X) : ((U ∪ A).card + (U ∩ A).card : ℂ) = U.card + A.card := by
    exact_mod_cast card_union_add_card_inter U A
  have inside := count (A' ∩ U) (A' ∩ A)
  rw [← inter_union_distrib_left, ← inter_inter_distrib_left, ← inter_assoc] at inside
  exact congrArg Complex.exp (by linear_combination θ ^ 2 * count U A - β * θ * inside)

omit [DecidableEq X] in
theorem conj_miss (α : ℂ) (A : Finset X) : conj (miss α A) = miss (conj α) A := by
  simp [miss, ← Complex.exp_conj]

/-- For real `θ` the matrix elements of one cluster are inner products. A triple `p` is a setting, a set `U` and a set `A`. -/
theorem isGram_miss₃ [Fintype X] (θ : ℝ) :
    IsGram fun p q : ℂ × Finset X × Finset X => miss₃ (conj p.1) θ q.1 p.2.2 (p.2.1 ∪ q.2.1) q.2.2 := by
  refine IsLogGram.exp ⟨fun p => θ ^ 2 * -p.2.1.card + p.1 ^ 2 * -p.2.2.card + θ * p.1 * (p.2.1 ∩ p.2.2).card, ?_⟩
  refine (IsGram.sum univ fun (j : X) _ => IsGram.rankOne fun p : ℂ × Finset X × Finset X =>
    if j ∈ p.2.1 then (θ : ℂ) else if j ∈ p.2.2 then p.1 else 0).congr ?_
  rintro ⟨β, U', A'⟩ ⟨α, U, A⟩
  have count (A : Finset X) : (A.card : ℂ) = ∑ j, if j ∈ A then 1 else 0 := by simp
  simp only [map_add, map_mul, map_neg, map_pow, map_natCast, Complex.conj_ofReal]
  simp only [count, ← sum_neg_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h₁ : j ∈ U' <;> by_cases h₂ : j ∈ U <;> by_cases h₃ : j ∈ A' <;> by_cases h₄ : j ∈ A <;>
    simp only [mem_inter, mem_union, h₁, h₂, h₃, h₄, or_true, or_false, and_true, and_false, ite_true, ite_false,
      Complex.conj_ofReal, map_zero] <;> ring

/-! ## All settings -/

@[fun_prop]
theorem contDiff_tripleExponent {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {n : WithTop ℕ∞} {β θ α : Z → ℂ}
    (hβ : ContDiff ℂ n β) (hθ : ContDiff ℂ n θ) (hα : ContDiff ℂ n α) (A' U A : Finset X) :
    ContDiff ℂ n fun z => tripleExponent (β z) (θ z) (α z) A' U A := by
  simp only [tripleExponent, meanExponent, link, mixedSlope]
  fun_prop

/-- Nonzero settings that tend to `α`. -/
def near (α : ℂ) (n : ℕ) : ℂ := if α = 0 then ((1 / 2 : ℝ) ^ n : ℝ) else α

theorem near_ne_zero (α : ℂ) (n : ℕ) : near α n ≠ 0 := by
  unfold near
  split_ifs with h
  exacts [Complex.ofReal_ne_zero.2 (by positivity), h]

theorem near_conj (α : ℂ) (n : ℕ) : near (conj α) n = conj (near α n) := by
  by_cases h : α = 0
  · simp only [near, h, map_zero, ite_true, Complex.conj_ofReal]
  · simp [near, h]

theorem tendsto_tripleExponent (β θ α : ℂ) (A' U A : Finset X) :
    Tendsto (fun n => tripleExponent (near β n) (near θ n) (near α n) A' U A) atTop
      (nhds (tripleExponent β θ α A' U A)) := by
  have lim (α : ℂ) : Tendsto (fun n => near α n) atTop (nhds α) := by
    by_cases h : α = 0
    · simp only [near, h, ite_true]
      exact (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    · simp only [near, ite_eq_right h]
      exact tendsto_const_nhds
  have smooth : ContDiff ℂ 0 fun z : ℂ × ℂ × ℂ => tripleExponent z.1 z.2.1 z.2.2 A' U A := by fun_prop
  simpa only [Function.comp_def] using
    (smooth.continuous.tendsto (β, θ, α)).comp ((lim β).prodMk_nhds ((lim θ).prodMk_nhds (lim α)))

theorem tripleExponent_empty (β θ α : ℂ) (A' A : Finset X) : tripleExponent β θ α A' ∅ A = pairExponent β α A' A := by
  simp [tripleExponent, pairExponent, meanExponent, link, mixedSlope]

theorem pairExponent_empty (β α : ℂ) : pairExponent β α (∅ : Finset X) ∅ = 0 := by
  simp [pairExponent, meanExponent, link, mixedSlope]

theorem tripleExponent_self (β θ : ℂ) (A' U A : Finset X) :
    tripleExponent β θ θ A' U A = pairExponent β θ A' (U ∪ A) := by
  have away {β θ : ℂ} (hβ : β ≠ 0) (hθ : θ ≠ 0) :
      tripleExponent β θ θ A' U A = tripleExponent β θ θ A' ∅ (U ∪ A) := by
    rw [tripleExponent_empty, pairExponent, tripleExponent_eq hβ hθ]
    simp only [meanExponent_eq hθ, link_eq hβ hθ, link_eq hθ hθ, miss₃_self, miss₂_self]
    ring
  rw [← tripleExponent_empty β θ θ]
  exact tendsto_nhds_unique
    ((tendsto_tripleExponent β θ θ A' U A).congr fun n => away (near_ne_zero β n) (near_ne_zero θ n))
    (tendsto_tripleExponent β θ θ A' ∅ (U ∪ A))

/-- For real `θ` the exponent is that of the inner product of two Poisson products. -/
theorem isLogGram_tripleExponent [Fintype X] {θ : ℝ} (hθ : (θ : ℂ) ≠ 0) :
    IsLogGram fun p q : {α : ℂ // α ≠ 0} × Finset X × Finset X =>
      tripleExponent (conj p.1.1) θ q.1.1 p.2.2 (p.2.1 ∪ q.2.1) q.2.2 := by
  refine ⟨fun p => (miss p.1.1 p.2.2 - 1) * (1 / p.1.1 ^ 2 - 1 / (p.1.1 * θ)) - (1 / (2 * θ ^ 2) : ℝ), ?_⟩
  refine ((isGram_miss₃ θ).combination
    (fun (p : {α : ℂ // α ≠ 0} × Finset X × Finset X) (b : Bool) => if b then 1 / p.1.1 else 1 / θ - 1 / p.1.1)
    fun p b => (if b then p.1.1 else 0, p.2)).congr ?_
  rintro ⟨⟨β, hβ⟩, U', A'⟩ ⟨⟨α, hα⟩, U, A⟩
  have hβ' : conj β ≠ 0 := by simpa using hβ
  have none : miss₃ 0 θ 0 A' (U' ∪ U) A = miss θ (U' ∪ U) := congrArg Complex.exp (by ring)
  have left : miss₃ (conj β) θ 0 A' (U' ∪ U) A = miss₂ (conj β) θ A' (U' ∪ U) := congrArg Complex.exp (by ring)
  have right : miss₃ 0 θ α A' (U' ∪ U) A = miss₂ θ α (U' ∪ U) A := congrArg Complex.exp (by ring)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, map_zero, none, left, right, map_sub, map_mul,
    map_div₀, map_one, map_pow, Complex.conj_ofReal, conj_miss, tripleExponent_eq hβ' hα, meanExponent_eq hβ',
    meanExponent_eq hθ, meanExponent_eq hα, link_eq hβ' hθ, link_eq hθ hα]
  push_cast
  ring

end CollisionMemory
