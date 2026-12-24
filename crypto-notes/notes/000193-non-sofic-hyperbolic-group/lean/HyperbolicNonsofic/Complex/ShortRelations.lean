import HyperbolicNonsofic.Complex.Subgroups

/-!
# Short walks around a vertex do not close up

The algebra behind Lemma 3.3. A ring of `2m` triangles around a vertex gives a relation
`u i t₁ * u k s₁ * ⋯ * u i tₘ * u k sₘ = 1`. The extra coordinates of this product are the rows of a Vandermonde system
in the unknowns `bar sₗ`, and the systems are small enough to solve by hand.
-/

namespace HyperbolicNonsofic

variable {t₁ t₂ t₃ s₁ s₂ s₃ : K}

/-- A walk around a rectangle changes the coordinate `z i` by the enclosed area. -/
theorem no_square_relation {i : Fin 3} (h : u i t₁ * u (i + 1) s₁ * u i t₂ * u (i + 1) s₂ = 1) : t₁ = 0 ∨ s₁ = 0 := by
  have x : t₁ + t₂ = 0 := by
    have := congrArg (·.x i) h
    fin_cases i <;> simpa using this
  have z : t₁ * bar s₁ + (t₁ + t₂) * bar s₂ = 0 := by
    have := congrArg (·.z i.castSucc) h
    fin_cases i <;> simpa [μ_apply, corner, power] using this
  simpa [x] using z

/-- At the first corner, the second extra coordinate opens the rings of six as well. -/
theorem no_hexagon_relation (h : u 0 t₁ * u 1 s₁ * u 0 t₂ * u 1 s₂ * u 0 t₃ * u 1 s₃ = 1) :
    t₂ = 0 ∨ t₃ = 0 ∨ s₂ = 0 := by
  have x : t₁ + t₂ + t₃ = 0 := by simpa using congrArg (·.x 0) h
  have z : t₁ * bar s₁ + (t₁ + t₂) * bar s₂ = 0 := by simpa [μ_apply, corner, power, x] using congrArg (·.z 0) h
  have z' : t₁ ^ 2 * bar s₁ + (t₁ + t₂) ^ 2 * bar s₂ = 0 := by
    simpa [μ_apply, corner, power, x] using congrArg (·.z 3) h
  have : t₂ * (t₃ * bar s₂) = 0 := by linear_combination t₂ * bar s₂ * x + t₁ * z - z'
  simpa using this

end HyperbolicNonsofic
