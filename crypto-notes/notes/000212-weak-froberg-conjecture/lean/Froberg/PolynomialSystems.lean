import Froberg.MainTheorems
import Froberg.CharacteristicTwo
import Froberg.PolynomialSystems.Regularity
import Froberg.PolynomialSystems.Homogenization
/-!
# What the bound says about solving equations (Section 4)

Equations that are not homogeneous give forms in two ways. The lower bound for their parts of highest degree bounds
the degree of regularity, and the lower bound for their homogenizations bounds the rank of the XL matrix.
-/
namespace Froberg
open MvPolynomial
universe u

/-- **Corollary 4.1.** Apply Theorem 1.1 to the parts of highest degree. -/
theorem regularity_bound : RegularityBound.{u} := fun F _ n m g hg =>
  le_iInf₂ fun _ => firstNonpositive_le_of_vanishes (froberg_bound F n m _ _ hg fun i => topPart_isHomogeneous (g i))

/-- **Corollary 4.1, second part.** Apply Theorem 1.3 to the parts of highest degree, taken in Rₙ. -/
theorem boolean_regularity_bound : BooleanRegularityBound := fun n m g enough quadratic =>
  have bound := boolean_bound (ZMod 2) n m 2 (fun i => ModSquares.mk _ n (topPart (g i))) one_le_two enough
    fun i => ⟨_, (quadratic i ▸ topPart_isHomogeneous (g i) :), rfl⟩
  le_iInf₂ fun _ vanishes => firstNonpositive_le_of_vanishes bound (vanishes_modSquares vanishes)

/-- **Corollary 4.3.** Apply Theorem 1.1 to the homogenized equations, in n + 1 variables. -/
theorem xl_bound : XLBound.{u} := fun F _ n m g D hg =>
  (froberg_bound F (n + 1) m _ _ hg (fun i => homogenize_isHomogeneous (g i)) D).trans (hilbertSeries_homogenize_le g)

/-- The parts of highest degree of the xⱼ² - 1 leave Rₙ, which ends in degree n. -/
theorem easy_system : EasySystem.{u} := fun F _ n => by
  have top (j : Fin n) : topPart (X j ^ 2 - 1 : Poly F n) = X j ^ 2 :=
    topPart_X_sq_sub j (totalDegree_one.trans_le zero_le_one)
  simp only [degreeOfRegularity, top, squares_generate_iff]
  exact le_antisymm (iInf₂_le (α := ℕ∞) (n + 1) n.lt_succ_self) (le_iInf₂ fun e he => by exact_mod_cast he)

end Froberg
