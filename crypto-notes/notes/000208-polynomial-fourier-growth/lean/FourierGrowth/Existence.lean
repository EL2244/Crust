import FourierGrowth.Existence.BaseCase
import FourierGrowth.Existence.Step
import FourierGrowth.Modules.Adjunction
/-!
# Existence of stability conditions (Section 4)

The proof is by induction on the number of variables. With no variables, all objects can be listed and given phases by
hand (`Existence/BaseCase.lean`). In the inductive step, an object is tentatively given the phases that it has when its
new variable is forgotten (`Existence/Induced.lean`). These provisional cuts are corrected by looking at the arrows
(`Existence/Tilting.lean`), and the corrected cuts form a slicing (`Existence/ExactCuts.lean`) that fits the old one
exactly (`Existence/Step.lean`).
-/
namespace FourierGrowth
open Arrows

/-- Stability conditions on all the categories Dₙ, with the properties in Theorem 4.3. Section 5 uses nothing else
about them. -/
structure StabilityConditions (σ : Parameters) where
  /-- The reasonable stability condition (Z, 𝒫ₙ). -/
  P : ∀ n, Stability (Z : 𝒟 σ.K n → ℂ)
  twists : ∀ n, (P n).Twist
  /-- (a) The ring A₀ has phase 0, -/
  point : (P 0).semistable 0 (𝒟.of (GradedModule.isFinite_line (a := 0)))
  /-- and with no variables, |r_E| ≤ m(E). -/
  base : ∀ E x, |r E x| ≤ (P 0).mass E
  /-- (b)–(d) Negating a variable preserves phases, forgetting it moves them by at most ϑ/2, and adding it lowers them
  by exactly ϑ/2. -/
  compatible : ∀ n, (newVariable σ n).Compatible (P n) (P (n + 1))

namespace StabilityConditions
variable {σ : Parameters} (𝒮 : StabilityConditions σ) {n : ℕ} {φ : ℝ}

/-- (Twist) holds with equality. -/
theorem twist_iff (k : ℤ) {E : 𝒟 σ.K n} :
    (𝒮.P n).semistable (φ + k * σ.ϑ) ((twist k).obj E) ↔ (𝒮.P n).semistable φ E :=
  (𝒮.P n).turn_iff (.of_isTriangulated _) (𝒮.twists n k)

/-- So does (b). -/
theorem negate_iff {E : 𝒟 σ.K (n + 1)} :
    (𝒮.P (n + 1)).semistable φ (𝒟.negate.obj E) ↔ (𝒮.P (n + 1)).semistable φ E := by
  simpa only [add_zero] using (𝒮.P (n + 1)).turn_iff (φ := φ) (α := 0) (E := E) (σ := 𝒟.negate) (.of_isTriangulated _)
    fun h => by rw [add_zero]; exact (𝒮.compatible n).negate h

end StabilityConditions

/-- **Theorem 4.3.** -/
theorem stability_conditions_exist (σ : Parameters) : Nonempty (StabilityConditions σ) := by
  choose next twists compatible using fun n (P : {P : Stability (Z : 𝒟 σ.K n → ℂ) // P.Twist}) =>
    (newVariable σ n).exists_stability ⟨σ.pos, σ.small⟩ P.2
  let P : ∀ n, {P : Stability (Z : 𝒟 σ.K n → ℂ) // P.Twist} :=
    Nat.rec ⟨baseStability σ, baseStability_twist⟩ fun n P => ⟨next n P, twists n P⟩
  exact ⟨{
    P n := (P n).1
    twists n := (P n).2
    point := baseStability_line
    base := abs_r_le_mass
    compatible n := compatible n (P n) }⟩

end FourierGrowth
