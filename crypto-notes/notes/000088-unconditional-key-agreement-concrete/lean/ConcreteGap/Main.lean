import ConcreteGap.Statements
import ConcreteGap.Cut
import ConcreteGap.Parameters.Ranges.From43
import ConcreteGap.Parameters.Ranges.From50
import ConcreteGap.Parameters.Ranges.From87
import ConcreteGap.Parameters.Ranges.From140
import ConcreteGap.HardFunction
import ConcreteGap.Bisections
import ConcreteGap.Sanity

/-!
# The theorems

1. Every cubic graph has a narrow random cut with small fluctuations (`Cut.lean`). A rule that looks deeper into the graph
   gives a narrower cut, which fluctuates more and so helps only at larger sizes.
2. Such a cut divides a small circuit into halves that have to take turns (`Halves.lean`).
3. Halves that take turns cannot follow a chain of look-ups to its end (`Protocol/Security.lean`, `HardFunction.lean`).
4. The parties get there with one pass each (`Circuit/Stage.lean`).

`Parameters/Gap.lean` joins these steps. What is left is arithmetic, which is checked for one range of sizes at a time.
-/

noncomputable section
namespace ConcreteGap
open Complexity

/-! ## The protocol -/

/-- The parameters at all sizes from `2⁸⁷` on. -/
def parametersFrom87 : ℕ → Parameters := from87.andThen <| from94.andThen parametersFrom140

/-- The parameters at all sizes from `2⁵⁰` on. -/
def parametersFrom50 : ℕ → Parameters := from50.andThen <| from52.andThen <| from65.andThen parametersFrom87

/-- **The protocol of size `n`** is that of `Protocol/Defs.lean`, with these parameters. -/
def parameters : ℕ → Parameters := from43.andThen <| after43.andThen <| from44.andThen parametersFrom50

theorem gap_from87 : GapOn parametersFrom87 1.25 (2 ^ 87 ≤ ·) :=
  .append (from87.passes.gapOn code26_isGood randomCuts_depth16) <|
  .append (from94.passes.gapOn code26_isGood randomCuts_depth16) <| gap_from140 randomCuts_depth16

theorem gap_from50 : GapOn parametersFrom50 1.156 (2 ^ 50 ≤ ·) :=
  .append (from50.passes.gapOn code10_isGood randomCuts_depth9) <|
  .append (from52.passes.gapOn code10_isGood randomCuts_depth9) <|
  .append (from65.passes.gapOn code10_isGood randomCuts_depth9) <| gap_from87.mono (by norm_num)

theorem gap_from43 : GapOn parameters 1.07 (2 ^ 43 ≤ ·) :=
  .append (from43.passes.gapOn code8_isGood randomCuts_depth8) <|
  .append (after43.passes.gapOn code8_isGood randomCuts_depth8) <|
  .append (from44.passes.gapOn code8_isGood randomCuts_depth8) <| gap_from50.mono (by norm_num)

/-- From the size `2⁴³` on, the circuit `P n` has size at most `n` and implements the protocol. -/
def IsImplementation (P : ℕ → Protocol 128) : Prop := ∀ n ≥ 2 ^ 43, (P n).size ≤ n ∧ (parameters n).ImplementedBy (P n)

/-- **The protocol can be run,** by circuits that are printed in polynomial time. -/
theorem exists_implementation : ∃ P, PolyTime P ∧ IsImplementation P :=
  gap_from43.built.imp fun _ ⟨printed, implements⟩ => ⟨printed.polyTime, implements⟩

/-- **Every implementation has the three gaps.** -/
theorem IsImplementation.hasGaps {P : ℕ → Protocol 128} (implements : IsImplementation P) :
    HasGap P 1.07 (2 ^ 43) ∧ HasGap P 1.156 (2 ^ 50) ∧ HasGap P 1.25 (2 ^ 87) := by
  have gap {p ρ n₀} (h : GapOn p ρ (n₀ ≤ ·)) (later : 2 ^ 43 ≤ n₀) (same : ∀ n ≥ n₀, parameters n = p n) : HasGap P ρ n₀ :=
    fun n hn =>
      have ⟨small, right⟩ := implements n (later.trans hn)
      ⟨small, right.keysAgree, h.secure n hn _ (same n hn ▸ right)⟩
  have at50 (n) (hn : 2 ^ 50 ≤ n) : parameters n = parametersFrom50 n := by
    rw [parameters, Range.andThen_of_le, Range.andThen_of_le, Range.andThen_of_le] <;> exact le_trans (by decide) hn
  have at87 (n) (hn : 2 ^ 87 ≤ n) : parameters n = parametersFrom87 n := by
    rw [at50, parametersFrom50, Range.andThen_of_le, Range.andThen_of_le, Range.andThen_of_le] <;> exact le_trans (by decide) hn
  exact ⟨gap gap_from43 le_rfl fun _ _ => rfl, gap gap_from50 (by decide) at50, gap gap_from87 (by decide) at87⟩

/-- At the first size there are 19 stages and the string has 253 GB. For each of its bits the parties have just over 4.34 coins
and gates, and the eavesdropper needs about 4.65. -/
theorem at_first_size :
    let p := parameters (2 ^ 43)
    p.K = 19 ∧ p.q / (8 * 10 ^ 9) = 253 ∧ 100 * 2 ^ 43 / p.q = 434 ∧ 1070 * 2 ^ 43 / p.q = 4646 := by
  decide +kernel

/-! ## The statements -/

theorem keyAgreementWithGap : KeyAgreementWithGap :=
  exists_implementation.imp fun _ ⟨printed, implements⟩ => ⟨printed, implements.hasGaps⟩

theorem circuitLowerBound : CircuitLowerBound :=
  ⟨HardFunction.polyTime_hardFunction, HardFunction.hard_from_two_pow_65 randomCuts_depth14,
    HardFunction.hard_from_two_pow_44 randomCuts_depth8⟩

/-- The other two cuts give two more bounds. -/
theorem more_lower_bounds : HardOnAverage hardFunction 4.83 (2 ^ 48) ∧ HardOnAverage hardFunction 5.06 (2 ^ 85) :=
  ⟨HardFunction.hard_from_two_pow_48 randomCuts_depth9, HardFunction.hard_from_two_pow_85 randomCuts_depth16⟩

theorem explicitBisections : ExplicitBisections :=
  explicitBisections_of_cuts randomCuts_depth8 randomCuts_depth14 randomCuts_depth16

end ConcreteGap
