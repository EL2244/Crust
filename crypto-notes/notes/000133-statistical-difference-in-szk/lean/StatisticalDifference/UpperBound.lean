import StatisticalDifference.Statements
import StatisticalDifference.UpperBound.Logarithmic
import Shared.Cryptography.ZeroKnowledge.Completeness

/-!
# The cost of a small gap (Section 6)

The proof for constant thresholds is made explicit. In place of Weierstrass's theorem, a convex polynomial of degree
`O(R + 1)` separates the thresholds (`Polynomial`). In place of a limit, interpolation writes it as a combination of mutual
informations, with weights that are exponential in the degree (`Interpolation`). These are rounded (`Rounding`) and computed
(`Computing`, `Fast`). From there on the reduction is the same as before.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

/-- Find the combination, and then go on in polynomial time. -/
private theorem polyTimeIn_cost {X : Type} [Coded X] {c : Thresholds → Combination} {f : Combination × X → CircuitPair}
    (hc : PolyTimeIn Thresholds.cost c) (hf : PolyTime f) :
    PolyTimeIn (fun x : Thresholds × X => x.1.cost) fun x => f (c x.1, x.2) :=
  (hc.keep (x := fun x : Thresholds × X => x.1) (by polytime)).map (g := fun p => f (p.2.2, p.1.2)) (by polytime)

/-- **Theorem 5.1.** -/
theorem reduction : Reduction := by
  obtain ⟨c, fast, -, separates⟩ := exists_fast_combination
  obtain ⟨f, hf, value⟩ := exists_circuits_of_combination
  exact ⟨fun x => f (c x.1, x.2), polyTimeIn_cost fast hf, fun t C => value (c t) C ▸ separates t _ C.output⟩

/-- **Corollary 5.2.** -/
theorem polarization : Polarization := by
  obtain ⟨c, fast, -, separates⟩ := exists_fast_combination
  obtain ⟨f, hf, value⟩ := exists_circuits_of_combination
  obtain ⟨g, hg, yes, no⟩ := entropyDifference_polarizable
  exact ⟨_, polyTimeIn_cost (f := fun p : Combination × CircuitPair × ℕ => g (f (p.1, p.2.1), p.2.2)) fast (by polytime),
    fun t C k => ⟨fun far => yes _ (((separates t _ C.output).1 far).trans (value _ C).ge) k,
      fun near => no _ ((value _ C).le.trans ((separates t _ C.output).2 near)) k⟩⟩

theorem EfficientlySeparated.inSZK {α β : ℕ → ℝ} (h : EfficientlySeparated α β) (gap : ∀ n, β n < α n) :
    (statisticalDifferenceByLength α β gap).InSZK := by
  obtain ⟨c, hc, separates⟩ := h
  obtain ⟨f, hf, value⟩ := exists_circuits_of_combination
  exact entropyDifference_complete.2 ⟨fun x => f (c (codeLength x.1 + x.2), x.1), by polytime,
    fun x far => ((separates _ _ x.1.output).1 far).trans (value _ x.1).ge,
    fun x near => (value _ x.1).le.trans ((separates _ _ x.1.output).2 near)⟩

/-- **Corollary 5.3.** -/
theorem shrinking_gap : ShrinkingGap := fun _ computable gap small =>
  (efficientlySeparated_of_logarithmic computable gap small).inSZK _

theorem logarithmic_gap : LogarithmicGap := fun _ computable wide => (efficientlySeparated_of_wide computable wide).inSZK _

theorem near_one_half : NearOneHalf := fun _ gap wide => (efficientlySeparated_near_half gap wide).inSZK gap

end StatisticalDifference
