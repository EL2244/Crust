import CollisionMemory.Clusters.Exponents
import CollisionMemory.Analysis.Gram

/-!
# The Poisson product of two characters (equation 6.2)

The product of `χ₁[β]` and `χ₂[α]` at the setting `θ` is `exp(γ) e(x)`. Here `x` is a combination of four exponential
vectors, which are the values of one formula at the corners `(0, 0)`, `(β, 0)`, `(0, α)` and `(β, α)`. So the inner product
of two such products is an exponential, and its exponent `Φ` is a combination of sixteen values of one function
`exp (quadratic + higher)`. This file writes out the part of `Φ` that comes from the clusters with one value.
-/

noncomputable section
namespace CollisionMemory.Surroundings
open Finset Complex ComplexConjugate
variable {X : Type} [DecidableEq X]

/-- The combination of corners that gives `b_β + b_α`. -/
def firstDifferences (β α : ℂ) (F : ℂ → ℂ → ℂ) : ℂ := β⁻¹ * (F β 0 - F 0 0) + α⁻¹ * (F 0 α - F 0 0)

/-- The combination that gives `v_{βα}`. -/
def mixedDifference (β α : ℂ) (F : ℂ → ℂ → ℂ) : ℂ := β⁻¹ * α⁻¹ * (F β α - F β 0 - F 0 α + F 0 0)

/-- The combination that gives `x`. -/
def vectorPart (θ β α : ℂ) (F : ℂ → ℂ → ℂ) : ℂ := firstDifferences β α F + θ * mixedDifference β α F

/-- The combination that gives `γ`. -/
def scalarPart (β α : ℂ) (F : ℂ → ℂ → ℂ) : ℂ :=
  β⁻¹ * β⁻¹ * (F β 0 - F 0 0) + α⁻¹ * α⁻¹ * (F 0 α - F 0 0) + mixedDifference β α F

/-- The combination that gives `Φ = γ + γ' + (x', x)`. -/
def combine (θ θ' β α β' α' : ℂ) (m : ℂ → ℂ → ℂ → ℂ → ℂ) : ℂ :=
  scalarPart β α (fun x₁ x₂ => m x₁ x₂ 0 0) + scalarPart β' α' (m 0 0) +
    vectorPart θ β α fun x₁ x₂ => vectorPart θ' β' α' (m x₁ x₂)

/-- The terms of degree two that involve only one of the two products. -/
def own (A₁ A₂ : Finset X) (x₁ x₂ : ℂ) : ℂ := x₁ * x₂ * (A₁ ∩ A₂).card - x₁ * x₁ * A₁.card - x₂ * x₂ * A₂.card

/-- All the terms of degree two. -/
def quadratic (A₁ A₂ A₃ A₄ : Finset X) (x₁ x₂ x₃ x₄ : ℂ) : ℂ :=
  own A₁ A₂ x₁ x₂ + own A₃ A₄ x₃ x₄ + x₁ * x₃ * (A₁ ∩ A₃).card + x₁ * x₄ * (A₁ ∩ A₄).card +
    x₂ * x₃ * (A₂ ∩ A₃).card + x₂ * x₄ * (A₂ ∩ A₄).card

/-- The terms of degree three and four. -/
def higher (θ θ' : ℂ) (A₁ A₂ A₃ A₄ : Finset X) (x₁ x₂ x₃ x₄ : ℂ) : ℂ :=
  x₁ * x₂ / θ * (x₃ * x₄ / θ') * (A₁ ∩ A₂ ∩ (A₃ ∩ A₄)).card -
    x₁ * x₂ / θ * x₃ * (A₁ ∩ A₂ ∩ A₃).card - x₁ * x₂ / θ * x₄ * (A₁ ∩ A₂ ∩ A₄).card -
    x₃ * x₄ / θ' * x₁ * (A₃ ∩ A₄ ∩ A₁).card - x₃ * x₄ / θ' * x₂ * (A₃ ∩ A₄ ∩ A₂).card

/-- The exponent of the pairing of `χ₁[β] *_θ χ₂[α]` with `χ₃[β'] *_θ' χ₄[α']`, for nonzero settings. -/
def productExponent (θ θ' β α β' α' : ℂ) (A₁ A₂ A₃ A₄ : Finset X) : ℂ :=
  combine θ θ' β α β' α' fun x₁ x₂ x₃ x₄ =>
    exp (quadratic A₁ A₂ A₃ A₄ x₁ x₂ x₃ x₄ + higher θ θ' A₁ A₂ A₃ A₄ x₁ x₂ x₃ x₄)

/-- The indicator of a set of positions. -/
def indicator (A : Finset X) (j : X) : ℂ := if j ∈ A then 1 else 0

theorem conj_indicator (A : Finset X) (j : X) : conj (indicator A j) = indicator A j := by
  unfold indicator; split_ifs <;> simp

theorem indicator_inter (A A' : Finset X) (j : X) : indicator (A ∩ A') j = indicator A j * indicator A' j := by
  by_cases h : j ∈ A <;> simp [indicator, h]

theorem card_eq_sum_indicator [Fintype X] (A : Finset X) : (A.card : ℂ) = ∑ j, indicator A j := by
  simp [indicator]

/-- The argument of the exponential vector at the corner `(x₁, x₂)`. -/
def amplitude (θ : ℂ) (A₁ A₂ : Finset X) (x₁ x₂ : ℂ) (j : X) : ℂ :=
  x₁ * x₂ / θ * (indicator A₁ j * indicator A₂ j) - x₁ * indicator A₁ j - x₂ * indicator A₂ j

theorem quadratic_add_higher [Fintype X] (θ θ' : ℂ) (A₁ A₂ A₃ A₄ : Finset X) (x₁ x₂ x₃ x₄ : ℂ) :
    quadratic A₁ A₂ A₃ A₄ x₁ x₂ x₃ x₄ + higher θ θ' A₁ A₂ A₃ A₄ x₁ x₂ x₃ x₄ =
      own A₃ A₄ x₃ x₄ + own A₁ A₂ x₁ x₂ + ∑ j, amplitude θ' A₃ A₄ x₃ x₄ j * amplitude θ A₁ A₂ x₁ x₂ j := by
  simp only [quadratic, higher, own, card_eq_sum_indicator, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [amplitude, indicator_inter]
  ring

/-- The exponent has the form `conj γ' + γ + ⟨x', x⟩`. -/
theorem productExponent_eq [Fintype X] (θ : ℂ) :
    ∃ (γ : (ℂ × ℂ) × Finset X × Finset X → ℂ) (K : _ → _ → ℂ), IsGram K ∧ ∀ p q,
      productExponent θ (conj θ) q.1.1 q.1.2 (conj p.1.1) (conj p.1.2) q.2.1 q.2.2 p.2.1 p.2.2 =
        conj (γ p) + γ q + K p q := by
  have corners := (IsGram.rankOne fun q : (ℂ × ℂ) × Finset X × Finset X => exp (own q.2.1 q.2.2 q.1.1 q.1.2)).mul
    (IsGram.sum univ fun j _ =>
      IsGram.rankOne fun q : (ℂ × ℂ) × Finset X × Finset X => amplitude θ q.2.1 q.2.2 q.1.1 q.1.2 j).exp
  refine ⟨fun q => scalarPart q.1.1 q.1.2 fun x₁ x₂ => exp (own q.2.1 q.2.2 x₁ x₂), _,
    corners.combination (κ := Bool × Bool)
      (fun q k => (if k.2 then 0 else if k.1 then q.1.1⁻¹ else -q.1.1⁻¹) +
        (if k.1 then 0 else if k.2 then q.1.2⁻¹ else -q.1.2⁻¹) + (if k.1 = k.2 then θ else -θ) * (q.1.1⁻¹ * q.1.2⁻¹))
      fun q k => ((if k.1 then q.1.1 else 0, if k.2 then q.1.2 else 0), q.2), ?_⟩
  rintro ⟨⟨β', α'⟩, A₃, A₄⟩ ⟨⟨β, α⟩, A₁, A₂⟩
  have corner (x₁ x₂ x₃ x₄ : ℂ) : conj (exp (own A₃ A₄ x₃ x₄)) * exp (own A₁ A₂ x₁ x₂) *
      exp (∑ j, conj (amplitude θ A₃ A₄ x₃ x₄ j) * amplitude θ A₁ A₂ x₁ x₂ j) =
      exp (quadratic A₁ A₂ A₃ A₄ x₁ x₂ (conj x₃) (conj x₄) + higher θ (conj θ) A₁ A₂ A₃ A₄ x₁ x₂ (conj x₃) (conj x₄)) := by
    rw [quadratic_add_higher, exp_add, exp_add, ← exp_conj]
    simp only [own, amplitude, map_sub, map_mul, map_div₀, map_natCast, conj_indicator]
  simp only [corner, productExponent, combine]
  refine congrArg₂ (· + ·) ((add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)) ?_
  · simp [scalarPart, mixedDifference, quadratic, higher, own, ← exp_conj]
  · simp [quadratic, higher, own]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, vectorPart, firstDifferences, mixedDifference, ite_true,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, map_zero, map_add, map_mul, map_neg, map_inv₀]
    ring

/-- **Multiplication commutes:** `(χ''[θ], χ'[β] *_θ χ[α]) = (χ'[β], χ''[θ] χ[α])`. We write `χ''[θ]` as its product with the
trivial character. -/
theorem productExponent_empty {θ β α : ℂ} (θ' : ℂ) (hθ : θ ≠ 0) (hβ : β ≠ 0) (hα : α ≠ 0) (A' A U : Finset X) :
    productExponent θ θ' β α θ 1 A' A U ∅ = tripleExponent β θ α A' U A := by
  obtain ⟨m, hm⟩ : ∃ m : ℂ → ℂ → ℂ → ℂ, ∀ x y z e, e = x * y * (A' ∩ A).card + x * z * (A' ∩ U).card +
      y * z * (U ∩ A).card - x * x * A'.card - y * y * A.card - z * z * U.card - x * y * (z / θ) * (A' ∩ U ∩ A).card →
      exp e = m x y z := ⟨_, fun _ _ _ _ h => congrArg exp h⟩
  have corner (x y z w : ℂ) : exp (quadratic A' A U ∅ x y z w + higher θ θ' A' A U ∅ x y z w) = m x y z := by
    refine hm _ _ _ _ ?_
    simp only [quadratic, higher, own, inter_empty, empty_inter, card_empty, Nat.cast_zero]
    rw [inter_right_comm A' A U, inter_comm A U]
    ring
  have slope {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (c P' P Q : ℂ) : exp c * mixedSlope x P' y P Q =
      x⁻¹ * y⁻¹ * (exp (c + x * P' + y * P + x * y * Q) - exp (c + x * P') - exp (c + y * P) + exp c) := by
    simp only [mixedSlope, expSlope, ite_eq_right hx, ite_eq_right hy, ite_eq_right (mul_ne_zero hx hy), exp_add]
    field_simp
    ring
  have mean {x : ℂ} (hx : x ≠ 0) (B : Finset X) : meanExponent x B = x⁻¹ * x⁻¹ * (exp (x ^ 2 * -B.card) - exp 0) := by
    rw [meanExponent, expSlope, ite_eq_right (pow_ne_zero 2 hx), exp_zero]
    field_simp
  have left : link β θ A' U = β⁻¹ * θ⁻¹ * (m β 0 θ - m β 0 0 - m 0 0 θ + m 0 0 0) := by
    rw [← one_mul (link _ _ _ _), ← exp_zero, link, slope hβ hθ, hm β 0 θ, hm β 0 0, hm 0 0 θ, hm 0 0 0] <;> ring
  have right : link θ α U A = θ⁻¹ * α⁻¹ * (m 0 α θ - m 0 0 θ - m 0 α 0 + m 0 0 0) := by
    rw [← one_mul (link _ _ _ _), ← exp_zero, link, slope hθ hα, hm 0 α θ, hm 0 0 θ, hm 0 α 0, hm 0 0 0] <;> ring
  simp only [productExponent, corner]
  rw [tripleExponent, left, right, slope hβ hα, mean hβ, mean hθ, mean hα, hm 0 0 0 0, hm β 0 0, hm 0 0 θ, hm 0 α 0,
    hm β α θ, hm β 0 θ, hm 0 α θ]
  · simp only [combine, scalarPart, vectorPart, firstDifferences, mixedDifference]
    have cancel := mul_inv_cancel₀ hθ
    linear_combination (β⁻¹ * α⁻¹ *
      (m β α θ - m β 0 θ - m 0 α θ + m 0 0 θ - (m β α 0 - m β 0 0 - m 0 α 0 + m 0 0 0))) * cancel
  all_goals (try rw [div_self hθ]); ring

end CollisionMemory.Surroundings
