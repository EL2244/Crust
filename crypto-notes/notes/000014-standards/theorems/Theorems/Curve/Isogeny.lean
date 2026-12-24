import Theorems.Curve.Order

/-! A 4-isogeny between the Edwards curves with `a = 1` and the parameters `d` and `(d - 1) / d`, and its dual. -/
namespace Standards.Edwards
variable {F : Type} [Field F]

section
variable {d x₁ y₁ x₂ y₂ e h T A B f₁ f₂ g₁ g₂ k₁ k₂ : F} (h₁ : x₁ ^ 2 + y₁ ^ 2 = 1 + d * x₁ ^ 2 * y₁ ^ 2)
  (h₂ : x₂ ^ 2 + y₂ ^ 2 = 1 + d * x₂ ^ 2 * y₂ ^ 2)
  (H : e = x₁ * y₂ + x₂ * y₁ ∧ h = y₁ * y₂ - x₁ * x₂ ∧ A = 1 - d * T ∧ B = 1 + d * T ∧ T = x₁ * x₂ * y₁ * y₂ ∧
    f₁ = 2 - g₁ ∧ f₂ = 2 - g₂ ∧ g₁ = x₁ ^ 2 + y₁ ^ 2 ∧ g₂ = x₂ ^ 2 + y₂ ^ 2 ∧ k₁ = y₁ ^ 2 - x₁ ^ 2 ∧ k₂ = y₂ ^ 2 - x₂ ^ 2)
include h₁ h₂ H

/-- Three relations on `d T`. With a variable in its place the identities below have lower degrees. -/
private theorem relations : d * T * (x₁ * y₁) = (g₁ - 1) * (x₂ * y₂) ∧ d * T * (x₂ * y₂) = (g₂ - 1) * (x₁ * y₁) ∧
    (d * T) ^ 2 = (g₁ - 1) * (g₂ - 1) := by
  obtain ⟨-, -, -, -, rfl, -, -, rfl, rfl, -⟩ := H
  refine ⟨?_, ?_, ?_⟩ <;> grind

private theorem identity₁ :
    e * h * A * B * (f₁ * f₂ * k₁ * k₂ - 4 * (d * T - T) * g₁ * g₂) =
      (x₁ * y₁ * g₂ * f₂ * k₁ + x₂ * y₂ * g₁ * f₁ * k₂) * (2 * A ^ 2 * B ^ 2 - e ^ 2 * A ^ 2 - h ^ 2 * B ^ 2) := by
  obtain ⟨r₁, r₂, r₃⟩ := relations h₁ h₂ H
  generalize d * T = τ at *
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H
  clear h₁ h₂; grind (ringSteps := 1000000)

private theorem identity₂ :
    (e ^ 2 * A ^ 2 + h ^ 2 * B ^ 2) * (f₁ * f₂ * k₁ * k₂ + 4 * (d * T - T) * g₁ * g₂) =
      (g₁ * g₂ * f₁ * f₂ + 4 * (d * T) * k₁ * k₂) * (h ^ 2 * B ^ 2 - e ^ 2 * A ^ 2) := by
  obtain ⟨r₁, r₂, r₃⟩ := relations h₁ h₂ H
  generalize d * T = τ at *
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H
  clear h₁ h₂; grind (ringSteps := 1000000)

private theorem identity₃ :
    e * h * A * B * (k₁ * k₂ * g₁ * g₂ - 4 * T * f₁ * f₂) =
      (x₁ * y₁ * f₂ * k₂ * g₁ + x₂ * y₂ * f₁ * k₁ * g₂) * (h ^ 2 * B ^ 2 - e ^ 2 * A ^ 2) := by
  obtain ⟨r₁, r₂, r₃⟩ := relations h₁ h₂ H
  generalize d * T = τ at *
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H
  clear h₁ h₂; grind (ringSteps := 1000000)

private theorem identity₄ :
    (2 * A ^ 2 * B ^ 2 - e ^ 2 * A ^ 2 - h ^ 2 * B ^ 2) * (k₁ * k₂ * g₁ * g₂ + 4 * T * f₁ * f₂) =
      (f₁ * f₂ * k₁ * k₂ - 4 * (d * T - T) * g₁ * g₂) * (e ^ 2 * A ^ 2 + h ^ 2 * B ^ 2) := by
  obtain ⟨r₁, r₂, r₃⟩ := relations h₁ h₂ H
  generalize d * T = τ at *
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H
  clear h₁ h₂; grind (ringSteps := 1000000)

end

variable [DecidableEq F] {E E' : Edwards F} [E.Complete] [E'.Complete] {α : F}

omit [DecidableEq F] in
theorem isogeny_den_ne (ha : E.a = 1) (hd : ¬IsSquare (1 - E.d)) {x y : F} (h : E.OnCurve (x, y)) :
    x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2 ∧ 2 - (x ^ 2 + y ^ 2) ≠ 0 ∧ x ^ 2 + y ^ 2 ≠ 0 ∧ y ^ 2 - x ^ 2 ≠ 0 := by
  obtain ⟨g, f⟩ := den_ne h h
  rw [OnCurve, ha, one_mul] at h
  exact ⟨h, fun e => f (by linear_combination e + h), fun e => g (by linear_combination e - h), fun e => hd ⟨E.d * x ^ 2 - 1, by
    linear_combination E.d * h - E.d * (1 - E.d * x ^ 2) * e⟩⟩

/-- The isogeny, and the dual one back. -/
def isogeny (α : F) (dual : Bool) : F × F → F × F
  | (x, y) => if dual then (α * x * y / (y ^ 2 - x ^ 2), (2 - (x ^ 2 + y ^ 2)) / (x ^ 2 + y ^ 2))
    else (α * x * y / (2 - (x ^ 2 + y ^ 2)), (x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2))

theorem exists_isogeny (dual : Bool) (ha : E.a = 1) (ha' : E'.a = 1) (hd : ¬IsSquare (1 - E.d))
    (hα : α ^ 2 = if dual then 4 * (E.d - 1) else -4 * E.d)
    (hd' : E'.d * α ^ 2 = if dual then -4 else -4 * (E.d - 1)) :
    ∃ θ : E.Point →+ E'.Point, ∀ P, (θ P).1 = isogeny α dual P.1 := by
  have on {P} (h : E.OnCurve P) : E'.OnCurve (isogeny α dual P) := by
    obtain ⟨x, y⟩ := P
    obtain ⟨c, hf, hg, hk⟩ := isogeny_den_ne ha hd h
    cases dual <;> simp only [isogeny, OnCurve, ha', ite_true, ite_false, Bool.false_eq_true] at hα hd' ⊢ <;>
      generalize ef : 2 - (x ^ 2 + y ^ 2) = f at * <;> generalize ek : y ^ 2 - x ^ 2 = k at * <;>
      generalize eg : x ^ 2 + y ^ 2 = g at hg ⊢ <;> field_simp <;> subst f g k <;> clear * - c hα hd' <;> grind
  refine ⟨.mk' (fun P => ⟨_, on P.2⟩) ?_, fun _ => rfl⟩
  rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩
  obtain ⟨c₁, f₁, g₁, k₁⟩ := isogeny_den_ne ha hd h₁
  obtain ⟨c₂, f₂, g₂, k₂⟩ := isogeny_den_ne ha hd h₂
  obtain ⟨-, f, g, k⟩ := isogeny_den_ne ha hd (onCurve_add h₁ h₂)
  obtain ⟨G, F⟩ := den_ne h₁ h₂
  obtain ⟨G', F'⟩ := den_ne (E := E') (x₁ := (isogeny α dual (x₁, y₁)).1) (y₁ := (isogeny α dual (x₁, y₁)).2)
    (x₂ := (isogeny α dual (x₂, y₂)).1) (y₂ := (isogeny α dual (x₂, y₂)).2) (on h₁) (on h₂)
  have i₁ := identity₁ c₁ c₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i₂ := identity₂ c₁ c₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i₃ := identity₃ c₁ c₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i₄ := identity₄ c₁ c₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Subtype.ext (show isogeny α dual (E.add (x₁, y₁) (x₂, y₂)) =
    E'.add (isogeny α dual (x₁, y₁)) (isogeny α dual (x₂, y₂)) from ?_)
  cases dual <;>
    simp only [isogeny, add, ha, ha', one_mul, ite_true, ite_false, Bool.false_eq_true, Prod.mk.injEq,
      show E.d * x₁ * x₂ * y₁ * y₂ = E.d * (x₁ * x₂ * y₁ * y₂) by ring] at hα hd' f g k G F G' F' ⊢ <;>
    rw [div_eq_div_iff (by assumption) G', div_eq_div_iff (by assumption) F'] <;> clear G' F' f g k c₁ c₂ on h₁ h₂ <;>
    generalize x₁ * y₂ + x₂ * y₁ = e, y₁ * y₂ - x₁ * x₂ = h, x₁ ^ 2 + y₁ ^ 2 = γ₁, x₂ ^ 2 + y₂ ^ 2 = γ₂,
      y₁ ^ 2 - x₁ ^ 2 = κ₁, y₂ ^ 2 - x₂ ^ 2 = κ₂ at * <;>
    generalize 2 - γ₁ = φ₁, 2 - γ₂ = φ₂, 1 - E.d * (x₁ * x₂ * y₁ * y₂) = A, 1 + E.d * (x₁ * x₂ * y₁ * y₂) = B at * <;>
    constructor <;> field_simp
  · linear_combination α * i₁ + α * e * h * A * B * (x₁ * x₂ * y₁ * y₂) * γ₁ * γ₂ * hd'
  · linear_combination i₂ - (x₁ * x₂ * y₁ * y₂) * ((e ^ 2 * A ^ 2 + h ^ 2 * B ^ 2) * γ₁ * γ₂ * hd' -
      (h ^ 2 * B ^ 2 - e ^ 2 * A ^ 2) * κ₁ * κ₂ * hα)
  · linear_combination α * i₃ + α * e * h * A * B * (x₁ * x₂ * y₁ * y₂) * φ₁ * φ₂ * hd'
  · linear_combination i₄ - (x₁ * x₂ * y₁ * y₂) * ((2 * A ^ 2 * B ^ 2 - e ^ 2 * A ^ 2 - h ^ 2 * B ^ 2) * φ₁ * φ₂ * hd' -
      (e ^ 2 * A ^ 2 + h ^ 2 * B ^ 2) * γ₁ * γ₂ * hα)

end Standards.Edwards
