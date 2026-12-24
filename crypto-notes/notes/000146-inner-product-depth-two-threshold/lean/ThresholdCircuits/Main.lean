import ThresholdCircuits.Identity
import ThresholdCircuits.Geometry.Main
import ThresholdCircuits.Linear.Gadget
import ThresholdCircuits.Explicit.ShortensPlane
import ThresholdCircuits.Tower.Existence
import ThresholdCircuits.Regions.Main
import ThresholdCircuits.Shrink.Base
import ThresholdCircuits.Shrink.Recursion
import ThresholdCircuits.Simulation.Contradiction
import ThresholdCircuits.ExactSums
import ThresholdCircuits.Polynomial.Main
import ThresholdCircuits.LowerBounds.Certificate
import ThresholdCircuits.LowerBounds.ExplicitRigidity
import ThresholdCircuits.LowerBounds.Rigidity
import ThresholdCircuits.LowerBounds.Communication
import ThresholdCircuits.LowerBounds.Circuits

/-!
# The proofs, put together

A crossing cannot be shortened, or else crossings could be undone and a program could compute its own value plus one
half. This gives a polynomial that tells the Walsh–Hadamard matrix from the matrices that save wire. All the lower
bounds follow from the polynomial.
-/

namespace ThresholdCircuits

/-! ## A crossing cannot be shortened -/

theorem crossing_theorem : CrossingTheorem := by
  by_contra counterexample
  -- A grid of copies of the counterexample shortens a load in the plane. Then all obstructions are trees, and by
  -- duality two wires can be uncrossed, at a precision linear in their width.
  have gadgets : UncrossingGadgetsExist := uncrossingGadgets_of_counterexample crossing_identity counterexample
  -- A second grid, of these gadgets, shortens a load explicitly and at polynomial precision. So once more there is
  -- every reduction that no tree forbids.
  have short : (explicit crossing_identity).ShortensPlane := gadgets.shortensPlane crossing_identity
  -- Rerouting along a tower of graphs divides a network into regions with few wires between them.
  obtain ⟨colours, divides⟩ := short.reroutes.dividesIntoRegions
  obtain ⟨𝒯, many⟩ := Tower.exists_tower colours
  have regions : 𝒯.DividesIntoRegions := divides 𝒯 many
  -- Uncrossing shrinks the formulas of constant degree. By recursion on regions, larger formulas shrink too.
  have base : ConstantFormulasShrink := short.uncrosses.constantFormulasShrink uncrossingMakesThin 𝒯
  have shrink : FormulasShrink := regions.formulasShrink base
  -- Now a program has the time to compute its own value plus one half.
  exact regions.not_formulasShrink shrink

theorem crossing_cannot_be_shortened : CrossingCannotBeShortened := crossing_theorem.exact_sums

/-! ## The polynomial -/

theorem polynomial_exists : PolynomialExists := crossing_theorem.polynomialExists

theorem certificate : Certificate := LowerBounds.certificate polynomial_exists

/-! ## Rigidity -/

theorem explicit_rigidity : ExplicitRigidity := LowerBounds.explicitRigidity certificate

theorem rigidity : Rigidity := LowerBounds.rigidity explicit_rigidity

/-! ## Communication -/

theorem preprocessing_does_not_help : PreprocessingDoesNotHelp := LowerBounds.preprocessingDoesNotHelp explicit_rigidity

theorem hierarchy_is_constant_depth : HierarchyIsConstantDepth := LowerBounds.hierarchyIsConstantDepth

theorem communication_classes_differ : CommunicationClassesDiffer :=
  LowerBounds.communicationClassesDiffer preprocessing_does_not_help

/-! ## Threshold circuits -/

theorem probabilistic_sign_rank : ProbabilisticSignRank := LowerBounds.probabilisticSignRank polynomial_exists

theorem circuit_tradeoff : CircuitTradeoff := LowerBounds.circuitTradeoff polynomial_exists

theorem inner_product_is_hard : InnerProductIsHard := LowerBounds.innerProductIsHard circuit_tradeoff

end ThresholdCircuits
