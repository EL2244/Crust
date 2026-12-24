import CollisionMemory.Surroundings.Exponent
import CollisionMemory.Surroundings.Multipliers

/-!
# Tiny settings are as good as the setting zero

These are Steps 3 and 4 of Lemma 6.10. When the four settings have a tiny modulus `ε`, the exponent `Φ` differs from its
limit `Φ₀` by a small multiplier. The paper gets this from Schwarz's lemma. We expand the exponential to second order
instead: the first terms give `Φ₀` exactly, and the rest has a spare factor `ε`.
-/

noncomputable section
namespace CollisionMemory.Surroundings
open Finset
variable {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q]

/-- The three ways to split four characters into two pairs, each pair sharing a position. This is the paper's `(ζ', ζ)`. -/
def pairings (A₁ A₂ A₃ A₄ : Finset X) : ℂ :=
  (A₁ ∩ A₂).card * (A₃ ∩ A₄).card + (A₁ ∩ A₃).card * (A₂ ∩ A₄).card + (A₁ ∩ A₄).card * (A₂ ∩ A₃).card

variable {θ θ' β α β' α' : ℂ}

/-- The terms of first order give the exponent of the mean of the four characters, by inclusion and exclusion. -/
theorem combine_linear (hθ : θ ≠ 0) (hθ' : θ' ≠ 0) (hβ : β ≠ 0) (hα : α ≠ 0) (hβ' : β' ≠ 0) (hα' : α' ≠ 0)
    (A₁ A₂ A₃ A₄ : Finset X) :
    (combine θ θ' β α β' α' fun x₁ x₂ x₃ x₄ => quadratic A₁ A₂ A₃ A₄ x₁ x₂ x₃ x₄ + higher θ θ' A₁ A₂ A₃ A₄ x₁ x₂ x₃ x₄) =
      -((A₁ ∪ A₂ ∪ A₃ ∪ A₄).card : ℂ) := by
  have union : -((A₁ ∪ A₂ ∪ A₃ ∪ A₄).card : ℂ) = quadratic A₁ A₂ A₃ A₄ 1 1 1 1 + higher 1 1 A₁ A₂ A₃ A₄ 1 1 1 1 := by
    simp only [quadratic, higher, own, card_eq_sum_indicator, one_mul, div_one, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have (A A' : Finset X) : indicator (A ∪ A') j = indicator A j + indicator A' j - indicator A j * indicator A' j := by
      by_cases h : j ∈ A <;> simp [indicator, h]
    simp only [this, indicator_inter]
    ring
  have vector {t x y : ℂ} (ht : t ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (F : ℂ → ℂ → ℂ) (c p q r s u v : ℂ)
      (hF : ∀ a b, F a b = c + a * p + b * q + a * b / t * r + a * b * s - a * a * u - b * b * v) :
      vectorPart t x y F = p + q + r + t * s - x * u - y * v := by
    simp only [vectorPart, firstDifferences, mixedDifference, hF]
    field_simp
    ring
  have scalar {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (A A' : Finset X) (F : ℂ → ℂ → ℂ) (hF : ∀ a b, F a b = own A A' a b) :
      scalarPart x y F = own A A' 1 1 := by
    simp only [scalarPart, mixedDifference, hF, own]
    field_simp
    ring
  have inner (x₁ x₂ : ℂ) := vector hθ' hβ' hα'
    (fun x₃ x₄ => quadratic A₁ A₂ A₃ A₄ x₁ x₂ x₃ x₄ + higher θ θ' A₁ A₂ A₃ A₄ x₁ x₂ x₃ x₄) (own A₁ A₂ x₁ x₂)
    (x₁ * (A₁ ∩ A₃).card + x₂ * (A₂ ∩ A₃).card - x₁ * x₂ / θ * (A₁ ∩ A₂ ∩ A₃).card)
    (x₁ * (A₁ ∩ A₄).card + x₂ * (A₂ ∩ A₄).card - x₁ * x₂ / θ * (A₁ ∩ A₂ ∩ A₄).card)
    (x₁ * x₂ / θ * (A₁ ∩ A₂ ∩ (A₃ ∩ A₄)).card - x₁ * (A₃ ∩ A₄ ∩ A₁).card - x₂ * (A₃ ∩ A₄ ∩ A₂).card)
    (A₃ ∩ A₄).card A₃.card A₄.card fun a b => by simp only [quadratic, higher, own]; ring
  rw [combine, scalar hβ hα A₁ A₂, scalar hβ' hα' A₃ A₄, union,
    vector hθ hβ hα _ (θ' * (A₃ ∩ A₄).card - β' * A₃.card - α' * A₄.card)
      ((A₁ ∩ A₃).card + (A₁ ∩ A₄).card - (A₃ ∩ A₄ ∩ A₁).card) ((A₂ ∩ A₃).card + (A₂ ∩ A₄).card - (A₃ ∩ A₄ ∩ A₂).card)
      ((A₁ ∩ A₂ ∩ (A₃ ∩ A₄)).card - (A₁ ∩ A₂ ∩ A₃).card - (A₁ ∩ A₂ ∩ A₄).card) 0 0 0 fun a b => by rw [inner]; ring]
  all_goals (intros; simp only [quadratic, higher, own]; ring)

/-- The terms of second order give the pairings. -/
theorem mixedDifference_square (hβ : β ≠ 0) (hα : α ≠ 0) (hβ' : β' ≠ 0) (hα' : α' ≠ 0) (A₁ A₂ A₃ A₄ : Finset X) :
    (mixedDifference β α fun x₁ x₂ => mixedDifference β' α' fun x₃ x₄ => quadratic A₁ A₂ A₃ A₄ x₁ x₂ x₃ x₄ ^ 2 / 2) =
      pairings A₁ A₂ A₃ A₄ := by
  calc _ = β * β⁻¹ * (α * α⁻¹) * (β' * β'⁻¹) * (α' * α'⁻¹) * pairings A₁ A₂ A₃ A₄ := by
        simp only [mixedDifference, quadratic, own, pairings]
        ring
    _ = _ := by simp [hβ, hα, hβ', hα']

variable {tests : Set (Q → ℂ)} {ε ρ c b K : ℝ}

/-- Each combination of corners loses a power of `ε`. -/
theorem multiplier_corners (pos : 0 < ε) (hβ : ‖β‖ = ε) (hα : ‖α‖ = ε) {F : Q → ℂ → ℂ → ℂ}
    (h : ∀ x y, ‖x‖ ≤ ε → ‖y‖ ≤ ε → Multiplier tests (fun a => F a x y) c) :
    Multiplier tests (fun a => firstDifferences β α (F a)) (4 * ε⁻¹ * c) ∧
    Multiplier tests (fun a => mixedDifference β α (F a)) (4 * ε⁻¹ * ε⁻¹ * c) ∧
    Multiplier tests (fun a => scalarPart β α (F a)) (8 * ε⁻¹ * ε⁻¹ * c) := by
  have zero : ‖(0 : ℂ)‖ ≤ ε := by simpa using pos.le
  have one {x : ℂ} (hx : ‖x‖ = ε) : ‖x⁻¹‖ ≤ ε⁻¹ := by rw [norm_inv, hx]
  have two {x y : ℂ} (hx : ‖x‖ = ε) (hy : ‖y‖ = ε) : ‖x⁻¹ * y⁻¹‖ ≤ ε⁻¹ * ε⁻¹ := by rw [norm_mul, norm_inv, norm_inv, hx, hy]
  have left := (h β 0 hβ.le zero).sub (h 0 0 zero zero)
  have right := (h 0 α zero hα.le).sub (h 0 0 zero zero)
  have mixed := ((((h β α hβ.le hα.le).sub (h β 0 hβ.le zero)).sub (h 0 α zero hα.le)).add
    (h 0 0 zero zero)).const_mul (two hβ hα)
  exact ⟨((left.const_mul (one hβ)).add (right.const_mul (one hα))).mono (le_of_eq (by ring)),
    mixed.mono (le_of_eq (by ring)),
    (((left.const_mul (two hβ hβ)).add (right.const_mul (two hα hα))).add mixed).mono (le_of_eq (by ring))⟩

/-- For each position, the indicator that it lies in `A` is a multiplier of norm at most `b`. -/
def Indicators (tests : Set (Q → ℂ)) (A : Q → Finset X) (b : ℝ) : Prop :=
  ∀ j, Multiplier tests (fun a => indicator (A a) j) b

variable {A₁ A₂ A₃ A₄ : Q → Finset X}

theorem Indicators.inter (h₁ : Indicators tests A₁ b) (h₂ : Indicators tests A₂ c) :
    Indicators tests (fun a => A₁ a ∩ A₂ a) (b * c) :=
  fun j => ((h₁ j).mul (h₂ j)).congr fun _ => (indicator_inter _ _ _).symm

/-- The terms of degree two have order `ε²`, and the others have order `ε³/|θ|`. -/
theorem multiplier_terms (h₁ : Indicators tests A₁ b) (h₂ : Indicators tests A₂ b) (h₃ : Indicators tests A₃ b)
    (h₄ : Indicators tests A₄ b) (hb : 1 ≤ b) (hK : Fintype.card X * b ^ 4 ≤ K) (pos : 0 < ε) (ε_le : ε ≤ ρ)
    (hθ : ‖θ‖ = ρ) (hθ' : ‖θ'‖ = ρ) {x₁ x₂ x₃ x₄ : ℂ} (n₁ : ‖x₁‖ ≤ ε) (n₂ : ‖x₂‖ ≤ ε) (n₃ : ‖x₃‖ ≤ ε) (n₄ : ‖x₄‖ ≤ ε) :
    Multiplier tests (fun a => quadratic (A₁ a) (A₂ a) (A₃ a) (A₄ a) x₁ x₂ x₃ x₄) (10 * (ε * ε * K)) ∧
    Multiplier tests (fun a => higher θ θ' (A₁ a) (A₂ a) (A₃ a) (A₄ a) x₁ x₂ x₃ x₄) (5 * (ε * ε / ρ * ε * K)) := by
  have term {A : Q → Finset X} {c r : ℝ} {x y : ℂ} (h : Indicators tests A c) (le : c ≤ b ^ 4) (hx : ‖x‖ ≤ r)
      (hy : ‖y‖ ≤ ε) : Multiplier tests (fun a => x * y * (A a).card) (r * ε * K) := by
    refine Multiplier.const_mul (Multiplier.mono ?_ hK) (norm_mul_le_of_le hx hy)
    simpa only [← card_eq_sum_indicator, sum_const, card_univ, nsmul_eq_mul] using
      Multiplier.sum univ fun j => (h j).mono le
  have power (n : ℕ) (le : n ≤ 4) {c : ℝ} (eq : c = b ^ n) : c ≤ b ^ 4 := eq.le.trans (pow_le_pow_right₀ hb le)
  have b₁ : b ≤ b ^ 4 := power 1 (by decide) (by ring)
  have b₂ : b * b ≤ b ^ 4 := power 2 (by decide) (by ring)
  have b₃ : b * b * b ≤ b ^ 4 := power 3 (by decide) (by ring)
  have b₄ : b * b * (b * b) ≤ b ^ 4 := power 4 le_rfl (by ring)
  have ρ_pos := pos.trans_le ε_le
  have n₁₂ : ‖x₁ * x₂ / θ‖ ≤ ε * ε / ρ := by rw [norm_div, norm_mul, hθ]; gcongr
  have n₃₄ : ‖x₃ * x₄ / θ'‖ ≤ ε * ε / ρ := by rw [norm_div, norm_mul, hθ']; gcongr
  have ratio : ε * ε / ρ ≤ ε := (div_le_iff₀ ρ_pos).2 (mul_le_mul_of_nonneg_left ε_le pos.le)
  constructor
  · have own₁₂ := ((term (h₁.inter h₂) b₂ n₁ n₂).sub (term h₁ b₁ n₁ n₁)).sub (term h₂ b₁ n₂ n₂)
    have own₃₄ := ((term (h₃.inter h₄) b₂ n₃ n₄).sub (term h₃ b₁ n₃ n₃)).sub (term h₄ b₁ n₄ n₄)
    exact (((((own₁₂.add own₃₄).add (term (h₁.inter h₃) b₂ n₁ n₃)).add (term (h₁.inter h₄) b₂ n₁ n₄)).add
      (term (h₂.inter h₃) b₂ n₂ n₃)).add (term (h₂.inter h₄) b₂ n₂ n₄)).mono (le_of_eq (by ring))
  · exact (((((term ((h₁.inter h₂).inter (h₃.inter h₄)) b₄ n₁₂ (n₃₄.trans ratio)).sub
      (term ((h₁.inter h₂).inter h₃) b₃ n₁₂ n₃)).sub (term ((h₁.inter h₂).inter h₄) b₃ n₁₂ n₄)).sub
      (term ((h₃.inter h₄).inter h₁) b₃ n₃₄ n₁)).sub (term ((h₃.inter h₄).inter h₂) b₃ n₃₄ n₂)).mono (le_of_eq (by ring))

/-- The rest of the exponential series contributes at most 1. -/
theorem multiplier_rest {q r : Q → ℂ → ℂ → ℂ → ℂ → ℂ} (pos : 0 < ε) (ε_le : ε ≤ ρ) (ρ_le : ρ ≤ 1) (K_nonneg : 0 ≤ K)
    (K_le : K ≤ K ^ 2) (tiny : ε * K ^ 2 ≤ 1 / 20000) (hθ : ‖θ‖ = ρ) (hθ' : ‖θ'‖ = ρ) (hβ : ‖β‖ = ε) (hα : ‖α‖ = ε)
    (hβ' : ‖β'‖ = ε) (hα' : ‖α'‖ = ε)
    (terms : ∀ {x₁ x₂ x₃ x₄ : ℂ}, ‖x₁‖ ≤ ε → ‖x₂‖ ≤ ε → ‖x₃‖ ≤ ε → ‖x₄‖ ≤ ε →
      Multiplier tests (fun a => q a x₁ x₂ x₃ x₄) (10 * (ε * ε * K)) ∧
      Multiplier tests (fun a => r a x₁ x₂ x₃ x₄) (5 * (ε * ε / ρ * ε * K))) :
    Multiplier tests (fun a =>
      (combine θ θ' β α β' α' fun x₁ x₂ x₃ x₄ => Complex.exp (q a x₁ x₂ x₃ x₄ + r a x₁ x₂ x₃ x₄)) -
        ((combine θ θ' β α β' α' fun x₁ x₂ x₃ x₄ => q a x₁ x₂ x₃ x₄ + r a x₁ x₂ x₃ x₄) +
          θ * θ' * mixedDifference β α fun x₁ x₂ => mixedDifference β' α' fun x₃ x₄ => q a x₁ x₂ x₃ x₄ ^ 2 / 2)) 1 := by
  have ρ_pos := pos.trans_le ε_le
  have ε_one := ε_le.trans ρ_le
  have ratio : ε * ε / ρ * ε * K ≤ ε * ε * K := by
    have : ε * ε / ρ ≤ ε := (div_le_iff₀ ρ_pos).2 (mul_le_mul_of_nonneg_left ε_le pos.le)
    gcongr
  have unit : ε * ε * K ≤ 1 * ε * K ^ 2 := by gcongr
  obtain ⟨R, hR⟩ : ∃ R : Q → ℂ → ℂ → ℂ → ℂ → ℂ, ∀ a x₁ x₂ x₃ x₄, Complex.exp (q a x₁ x₂ x₃ x₄ + r a x₁ x₂ x₃ x₄) =
      R a x₁ x₂ x₃ x₄ + (1 + (q a x₁ x₂ x₃ x₄ + r a x₁ x₂ x₃ x₄)) := ⟨_, fun _ _ _ _ _ => (sub_add_cancel _ _).symm⟩
  have rests (x₁ x₂ : ℂ) (n₁ : ‖x₁‖ ≤ ε) (n₂ : ‖x₂‖ ≤ ε) (x₃ x₄ : ℂ) (n₃ : ‖x₃‖ ≤ ε) (n₄ : ‖x₄‖ ≤ ε) :
      Multiplier tests (fun a => R a x₁ x₂ x₃ x₄) ((15 * (ε * ε * K)) ^ 2) ∧
      Multiplier tests (fun a => R a x₁ x₂ x₃ x₄ - q a x₁ x₂ x₃ x₄ ^ 2 / 2)
        ((15 * (ε * ε * K)) ^ 3 + 5 * (ε * ε / ρ * ε * K) * (15 * (ε * ε * K))) := by
    obtain ⟨hq, hr⟩ := terms n₁ n₂ n₃ n₄
    have whole := (hq.add hr).mono (c' := 15 * (ε * ε * K)) (by linarith)
    have half := (hq.add (hr.const_mul (z := 2⁻¹) (c' := 1) (by norm_num))).mono (c' := 15 * (ε * ε * K)) (by linarith)
    exact ⟨(whole.exp_sub_linear (by linarith)).congr fun a => by rw [hR]; ring,
      ((whole.exp_sub_quadratic (by linarith)).add (hr.mul half)).congr fun a => by rw [hR]; ring⟩
  have second x₁ x₂ n₁ n₂ := multiplier_corners pos hβ' hα' fun x₃ x₄ n₃ n₄ => (rests x₁ x₂ n₁ n₂ x₃ x₄ n₃ n₄).1
  have third x₁ x₂ n₁ n₂ := multiplier_corners pos hβ' hα' fun x₃ x₄ n₃ n₄ => (rests x₁ x₂ n₁ n₂ x₃ x₄ n₃ n₄).2
  have zero : ‖(0 : ℂ)‖ ≤ ε := by simpa using pos.le
  have scalars := (multiplier_corners pos hβ hα fun x₁ x₂ n₁ n₂ => (rests x₁ x₂ n₁ n₂ 0 0 zero zero).1).2.2.add
    (second 0 0 zero zero).2.2
  have first := (multiplier_corners pos hβ hα fun x₁ x₂ n₁ n₂ =>
    (second x₁ x₂ n₁ n₂).1.add ((second x₁ x₂ n₁ n₂).2.1.const_mul hθ'.le)).1
  have mixed := (multiplier_corners pos hβ hα fun x₁ x₂ n₁ n₂ =>
    (second x₁ x₂ n₁ n₂).1.add ((third x₁ x₂ n₁ n₂).2.1.const_mul hθ'.le)).2.1.const_mul hθ.le
  refine (((scalars.add first).add mixed).congr fun a => ?_).mono ?_
  · simp only [hR, combine, scalarPart, vectorPart, firstDifferences, mixedDifference]
    ring
  · calc _ = (7200 * ε + 8400 * ρ + 54000 * ρ ^ 2 * (ε * K)) * (ε * K ^ 2) := by field_simp; ring
      _ ≤ (7200 * 1 + 8400 * 1 + 54000 * 1 ^ 2 * (1 / 20000)) * (1 / 20000) := by
        have : ε * K ≤ 1 / 20000 := (mul_le_mul_of_nonneg_left K_le pos.le).trans tiny
        gcongr
      _ ≤ 1 := by norm_num

/-- **`Φ - Φ₀` is a multiplier of norm at most 1.** -/
theorem multiplier_productExponent (h₁ : Indicators tests A₁ b) (h₂ : Indicators tests A₂ b) (h₃ : Indicators tests A₃ b)
    (h₄ : Indicators tests A₄ b) (hb : 1 ≤ b) {K : ℕ} (hK : Fintype.card X * b ^ 4 ≤ K) (pos : 0 < ε) (ε_le : ε ≤ ρ)
    (ρ_le : ρ ≤ 1) (tiny : ε * K ^ 2 ≤ 1 / 20000) (hθ : ‖θ‖ = ρ) (hθ' : ‖θ'‖ = ρ) (hβ : ‖β‖ = ε) (hα : ‖α‖ = ε)
    (hβ' : ‖β'‖ = ε) (hα' : ‖α'‖ = ε) :
    Multiplier tests (fun a => productExponent θ θ' β α β' α' (A₁ a) (A₂ a) (A₃ a) (A₄ a) -
      (-((A₁ a ∪ A₂ a ∪ A₃ a ∪ A₄ a).card : ℂ) + θ * θ' * pairings (A₁ a) (A₂ a) (A₃ a) (A₄ a))) 1 := by
  have ne {x : ℂ} (hx : ε ≤ ‖x‖) : x ≠ 0 := norm_pos_iff.1 (pos.trans_le hx)
  refine (multiplier_rest (q := fun a => quadratic (A₁ a) (A₂ a) (A₃ a) (A₄ a))
    (r := fun a => higher θ θ' (A₁ a) (A₂ a) (A₃ a) (A₄ a)) pos ε_le ρ_le (Nat.cast_nonneg K)
    (by exact_mod_cast Nat.le_self_pow (by decide) K) tiny hθ hθ' hβ hα hβ' hα'
    (multiplier_terms h₁ h₂ h₃ h₄ hb hK pos ε_le hθ hθ')).congr fun a => ?_
  rw [combine_linear (ne (hθ ▸ ε_le)) (ne (hθ' ▸ ε_le)) (ne hβ.ge) (ne hα.ge) (ne hβ'.ge) (ne hα'.ge),
    mixedDifference_square (ne hβ.ge) (ne hα.ge) (ne hβ'.ge) (ne hα'.ge), productExponent]

end CollisionMemory.Surroundings
