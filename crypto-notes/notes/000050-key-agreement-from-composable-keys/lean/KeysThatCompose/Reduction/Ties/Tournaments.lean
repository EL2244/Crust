import KeysThatCompose.Background.Groups

/-! # Tournaments on the letters -/

noncomputable section
namespace KeysThatCompose
open Complexity Finset

/-- A table of games between the letters. `Γ x y` says that `x` beats `y`. -/
abbrev Games (n : ℕ) : Type := Fin n → Fin n → Bool

variable {n : ℕ}

/-- Of any two letters, exactly one beats the other. -/
structure IsTournament (Γ : Games n) : Prop where
  irrefl : ∀ x, Γ x x = false
  decisive : ∀ x y, x ≠ y → Γ y x = !Γ x y

/-- The same games, with each letter `x` renamed to `g x`. -/
def relabel (g : Key n) (Γ : Games n) : Games n := fun x y => Γ (g⁻¹ x) (g⁻¹ y)

@[simp] theorem relabel_apply (g : Key n) (Γ : Games n) (x y : Fin n) : relabel g Γ (g x) (g y) = Γ x y := by
  simp [relabel]

theorem relabel_relabel (g h : Key n) (Γ : Games n) : relabel h (relabel g Γ) = relabel (h * g) Γ := rfl

/-- The number of letters in `A` that `x` beats. -/
def wins (Γ : Games n) (A : Finset (Fin n)) (x : Fin n) : ℕ := #{y ∈ A | Γ x y}

end KeysThatCompose
