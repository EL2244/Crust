import ConcreteGap.Statements
import ConcreteGap.Cut.Bisection

/-!
# The three bounds on the bisection width

Each of three random cuts gives one bound, and a narrowest bisection meets them all.
-/

namespace ConcreteGap
open Finset

/-- The theorem on bisections follows from the cuts of depths 8, 14 and 16. -/
theorem explicitBisections_of_cuts (first : RandomCuts 0.13 2.48e7) (second : RandomCuts 0.1242 5.61e13)
    (third : RandomCuts 0.123 1.04e18) : ExplicitBisections := by
  intro N M G cubic
  have bound₁ := first.exists_small_bisection (b := 2500) (by norm_num) (by norm_num) (by norm_num) cubic
  have bound₂ := second.exists_small_bisection (b := 3.8e6) (by norm_num) (by norm_num) (by norm_num) cubic
  have bound₃ := third.exists_small_bisection (b := 5.1e8) (by norm_num) (by norm_num) (by norm_num) cubic
  obtain ⟨W, half, narrowest⟩ := exists_min_image {W : Finset (Fin N) | 2 * #W = N} (fun W => #(G.cut W))
    (bound₁.imp fun W h => by simpa using h.1)
  have meets {b : ℝ} : (∃ W' : Finset (Fin N), 2 * #W' = N ∧ #(G.cut W') ≤ b) → #(G.cut W) ≤ b :=
    fun ⟨W', half', small⟩ => (Nat.cast_le.2 (narrowest W' (by simpa using half'))).trans small
  exact ⟨W, by simpa using half, le_min (meets bound₁) (le_min (meets bound₂) (meets bound₃))⟩

end ConcreteGap
