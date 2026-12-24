import ThreeXors.Paper.Statements
import ThreeXors.Paper.Translation.Assumptions
import ThreeXors.Paper.Translation.Conclusions
import ThreeXors.Paper.Translation.GateLists
import ThreeXors.InFull

/-! # Proofs of the classical theorems

The mathematics is in `ThreeXors.InFull` and the files beneath it, which work with plain strings of bits and with sizes that are
powers of two. Here its three theorems are translated into the terms of the statements, and specialized to the main theorem. -/

namespace ThreeXors.Paper
open Complexity Cryptography

theorem theorems_in_full : TheoremsInFull where
  fromOneWayness k P m balanced stretch :=
    have proved := InFull.from_one_wayness k P _ ((Bridges.isBalanced_iff P).2 balanced) stretch.at_powers_of_two
    (proved.at_levels HardToInvert.on_strings).imp (polynomial_conclusions ∘ ·) (subexponential_conclusions ∘ ·)
  fromLocalGenerators k d hd := by
    obtain ⟨e, he, proved⟩ := InFull.from_local_generators k d hd
    refine ⟨1 / e, by positivity, (InFull.BothGive.at_levels proved (fun c => ?_) hintProblem_on_strings).imp
      (polynomial_conclusions ∘ ·) (subexponential_conclusions ∘ ·)⟩
    refine (exists_short_index circuits_isNatural k d c).imp fun c' short _ h => (short h).imp fun N h u large => ?_
    obtain ⟨p, -, F, circuit, secure⟩ := h u large
    exact ⟨p, F, circuit, fun j allowed => isPseudorandom_of_circuits (secure j allowed)⟩
  fromPseudorandomness k d hd := by
    obtain ⟨e, he, proved⟩ := InFull.from_pseudorandomness k d hd
    refine ⟨1 / e, by positivity, fun P => ((proved P).at_levels fun h => ?_).imp
      (polynomial_conclusions ∘ ·) (subexponential_conclusions ∘ ·)⟩
    exact (Attackers.GoldreichIsPseudorandom.on_strings h circuits_isNatural).imp fun N secure u large j allowed =>
      isPseudorandom_of_circuits (secure u large j allowed)

/-- Flipping the first bit flips the predicate. -/
theorem triSumAnd_balanced : IsBalanced triSumAnd := by
  have flips (x : Str 5) : triSumAnd (Pi.single 0 1 + x) = 1 ↔ ¬triSumAnd x = 1 :=
    (by decide : ∀ a b c d e : F2, 1 + a + (0 + b) + (0 + c) + (0 + d) * (0 + e) = 1 ↔ ¬a + b + c + d * e = 1)
      (x 0) (x 1) (x 2) (x 3) (x 4)
  have same : (unif (Str 5)).pr (triSumAnd · = 1) = (unif (Str 5)).pr fun x => ¬triSumAnd x = 1 :=
    (congrArg (·.pr (triSumAnd · = 1)) (law_add_left (Pi.single 0 1))).symm.trans ((unif (Str 5)).pr_congr flips)
  rw [Law.pr_not] at same
  rw [IsBalanced]
  linarith

/-- Of all the conclusions, keep the encryption schemes and the obfuscator without setup. -/
theorem for_any_predicate : ForAnyPredicate := by
  intro k P m balanced stretch
  obtain ⟨polynomial, subexponential⟩ := theorems_in_full.fromOneWayness k P m balanced stretch
  refine ⟨fun hard => (polynomial hard).1, fun hard => ?_⟩
  obtain ⟨encryption, -, -, obfuscator⟩ := subexponential hard
  exact ⟨encryption, obfuscator.for_gate_lists⟩

/-- **Three XORs and an AND gate give public-key encryption and obfuscation.** -/
theorem main_theorem : MainTheorem := fun d hd =>
  for_any_predicate 5 triSumAnd (outputs d) triSumAnd_balanced (outputs_has_polynomial_stretch hd)

end ThreeXors.Paper
