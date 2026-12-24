import Theorems.Curve.Order

/-! A 4-isogeny from the Edwards curve with the parameter `d` to the one with `(d - 1) / d`. It depends on a point only
through `u = x y` and `z = y² - x²`, which satisfy `z² = (1 + d u²)² - 4 u²`. -/
namespace Standards.Edwards
variable {F : Type} [Field F] {d d' α x y u z u₁ z₁ u₂ z₂ : F}

def isogenyOf (d α : F) : F × F → F × F
  | (x, y) => (α * x * y / (1 - d * x ^ 2 * y ^ 2), (1 + d * x ^ 2 * y ^ 2) / (y ^ 2 - x ^ 2))

private def onQuartic (d α u z : F) : F × F := (α * u / (1 - d * u ^ 2), (1 + d * u ^ 2) / z)

private theorem isogeny_eq : isogenyOf d α (x, y) = onQuartic d α (x * y) (y ^ 2 - x ^ 2) := by
  simp only [isogenyOf, onQuartic, mul_pow, mul_assoc]

private theorem quartic (e : OnCurve ⟨1, d⟩ (x, y)) :
    (y ^ 2 - x ^ 2) ^ 2 = (1 + d * (x * y) ^ 2) ^ 2 - 4 * (x * y) ^ 2 := by
  rw [OnCurve] at e; linear_combination (x ^ 2 + y ^ 2 + 1 + d * x ^ 2 * y ^ 2) * e

private theorem add_onQuartic (hα : α ^ 2 = -4 * d) (k : d' * α ^ 2 = 4 * (1 - d)) {D U Z : F}
    (w₁ : z₁ ^ 2 = (1 + d * u₁ ^ 2) ^ 2 - 4 * u₁ ^ 2) (w₂ : z₂ ^ 2 = (1 + d * u₂ ^ 2) ^ 2 - 4 * u₂ ^ 2)
    (hD : D = 1 - (d * u₁ * u₂) ^ 2) (hU : U = u₁ * z₂ + u₂ * z₁)
    (hZ : Z = (z₁ * z₂ - 4 * u₁ * u₂) * (1 + (d * u₁ * u₂) ^ 2) + 2 * (d * u₁ * u₂) * (1 + d * u₁ ^ 2) * (1 + d * u₂ ^ 2))
    (n : D ≠ 0) (n₁ : 1 - d * u₁ ^ 2 ≠ 0 ∧ z₁ ≠ 0) (n₂ : 1 - d * u₂ ^ 2 ≠ 0 ∧ z₂ ≠ 0)
    (n₃ : 1 - d * (U / D) ^ 2 ≠ 0 ∧ Z / D ^ 2 ≠ 0)
    (n' : let (P, Q) := (onQuartic d α u₁ z₁, onQuartic d α u₂ z₂)
      1 + d' * P.1 * Q.1 * P.2 * Q.2 ≠ 0 ∧ 1 - d' * P.1 * Q.1 * P.2 * Q.2 ≠ 0) :
    onQuartic d α (U / D) (Z / D ^ 2) = add ⟨1, d'⟩ (onQuartic d α u₁ z₁) (onQuartic d α u₂ z₂) := by
  simp only [onQuartic, add, Prod.mk.injEq] at n' ⊢
  rw [div_eq_div_iff n₃.1 n'.1, div_eq_div_iff n₃.2 n'.2]
  obtain ⟨_, _⟩ := n₁; obtain ⟨_, _⟩ := n₂
  generalize m₁ : 1 - d * u₁ ^ 2 = M₁, m₂ : 1 - d * u₂ ^ 2 = M₂ at *
  have e : d' * (α * u₁ / M₁) * (α * u₂ / M₂) = 4 * (1 - d) * u₁ * u₂ / (M₁ * M₂) := by rw [← k]; field_simp
  have e' : 1 * (α * u₁ / M₁) * (α * u₂ / M₂) = -4 * d * u₁ * u₂ / (M₁ * M₂) := by rw [← hα]; field_simp
  rw [e, e']
  clear n' n₃ e e' k hα
  constructor <;> field_simp <;> subst D U Z M₁ M₂ <;> clear * - w₁ w₂ <;> grind

variable [h : Complete ⟨1, d⟩] (hd : ¬IsSquare (1 - d)) (hα : α ^ 2 = -4 * d) (hd' : d' * d = d - 1)

include hd in
theorem isogenyOf_den_ne (e : OnCurve ⟨1, d⟩ (x, y)) : 1 - d * x ^ 2 * y ^ 2 ≠ 0 ∧ y ^ 2 - x ^ 2 ≠ 0 := by
  refine ⟨by convert (den_ne e e).2 using 1; ring, fun z => hd ⟨1 - d * x ^ 2, ?_⟩⟩
  rw [OnCurve, sub_eq_zero.1 z] at e
  linear_combination d * e

include hd hα hd' in
theorem onCurve_isogenyOf {P : F × F} (e : OnCurve ⟨1, d⟩ P) : OnCurve ⟨1, d'⟩ (isogenyOf d α P) := by
  obtain ⟨x, y⟩ := P
  obtain ⟨n, _⟩ := isogenyOf_den_ne hd e
  have w := quartic e
  rw [mul_assoc, ← mul_pow] at n
  simp only [isogeny_eq, OnCurve, onQuartic]
  generalize x * y = u, y ^ 2 - x ^ 2 = z at *
  generalize m : 1 - d * u ^ 2 = M at *
  field_simp; subst m; clear e hd h
  grind

private theorem quartic_add {x₁ y₁ x₂ y₂ : F} (e₁ : OnCurve ⟨1, d⟩ (x₁, y₁)) (e₂ : OnCurve ⟨1, d⟩ (x₂, y₂))
    (e : add ⟨1, d⟩ (x₁, y₁) (x₂, y₂) = (x, y)) {D : F} (hD : D = 1 - (d * (x₁ * y₁) * (x₂ * y₂)) ^ 2) : D ≠ 0 ∧
    x * y = (x₁ * y₁ * (y₂ ^ 2 - x₂ ^ 2) + x₂ * y₂ * (y₁ ^ 2 - x₁ ^ 2)) / D ∧
    y ^ 2 - x ^ 2 = (((y₁ ^ 2 - x₁ ^ 2) * (y₂ ^ 2 - x₂ ^ 2) - 4 * (x₁ * y₁) * (x₂ * y₂)) * (1 + (d * (x₁ * y₁) * (x₂ * y₂)) ^ 2) +
      2 * (d * (x₁ * y₁) * (x₂ * y₂)) * (1 + d * (x₁ * y₁) ^ 2) * (1 + d * (x₂ * y₂) ^ 2)) / D ^ 2 := by
  obtain ⟨n, n'⟩ := den_ne e₁ e₂
  cases e
  simp only [OnCurve, mul_pow x₁, mul_pow x₂, ← mul_assoc d _ (_ ^ 2), one_mul] at *
  rw [← e₁, ← e₂, show d * (x₁ * y₁) * (x₂ * y₂) = d * x₁ * x₂ * y₁ * y₂ by ring] at *
  generalize d * x₁ * x₂ * y₁ * y₂ = t at *
  obtain rfl : D = (1 + t) * (1 - t) := by rw [hD]; ring
  refine ⟨mul_ne_zero n n', ?_, ?_⟩ <;> field_simp <;> ring

/-- The isogeny is a homomorphism of groups. -/
noncomputable def isogenyHom [DecidableEq F] [Complete ⟨1, d'⟩] : Point ⟨1, d⟩ →+ Point ⟨1, d'⟩ :=
  .mk' (fun P => ⟨isogenyOf d α P.1, onCurve_isogenyOf hd hα hd' P.2⟩) fun ⟨(x₁, y₁), e₁⟩ ⟨(x₂, y₂), e₂⟩ => Subtype.ext <| by
    have e₃ := onCurve_add e₁ e₂
    have n' := den_ne (onCurve_isogenyOf hd hα hd' e₁) (onCurve_isogenyOf hd hα hd' e₂)
    change isogenyOf d α (add ⟨1, d⟩ (x₁, y₁) (x₂, y₂)) = add ⟨1, d'⟩ (isogenyOf d α (x₁, y₁)) (isogenyOf d α (x₂, y₂))
    generalize hP : add ⟨1, d⟩ (x₁, y₁) (x₂, y₂) = P at e₃ ⊢
    obtain ⟨n, hu, hz⟩ := quartic_add e₁ e₂ hP rfl
    have n₁ := isogenyOf_den_ne hd e₁; have n₂ := isogenyOf_den_ne hd e₂; have n₃ := isogenyOf_den_ne hd e₃
    rw [mul_assoc, ← mul_pow] at n₁ n₂ n₃
    rw [isogeny_eq, isogeny_eq, isogeny_eq, hu, hz]
    exact add_onQuartic hα (by linear_combination d' * hα - 4 * hd') (quartic e₁) (quartic e₂) rfl rfl rfl n n₁ n₂
      (hu ▸ hz ▸ n₃) (by simp only [← isogeny_eq]; exact n')

end Standards.Edwards
