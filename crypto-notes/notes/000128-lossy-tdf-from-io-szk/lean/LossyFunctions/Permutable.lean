import LossyFunctions.Statements
import LossyFunctions.Permutable.Family
import Shared.Cryptography.OneWay.Generator

/-!
# The ingredients exist

A one-way function gives a generator, and a generator gives a permutable family (`Permutable/Family`).
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography

theorem permutable_family_exists : PermutableFamilyExists := fun oneWay =>
  permutableFamily_of_generator oneWay.generatorExists

theorem perfectObfuscationExists_iff : PerfectObfuscationExists Subexponentially ↔ ∃ O : PerfectObfuscator, O.Secure :=
  ⟨fun ⟨p, O, efficient, correct, secure⟩ => ⟨⟨p, O, efficient, correct⟩, secure⟩,
    fun ⟨O, secure⟩ => ⟨_, O.scheme, O.efficient, O.correct, secure⟩⟩

/-- The standing assumption gives both ingredients. -/
theorem Assumption.ingredients (h : Assumption) : ∃ (O : PerfectObfuscator) (P : PermutableFamily), O.Secure ∧ P.Secure :=
  let ⟨O, hO⟩ := perfectObfuscationExists_iff.1 h.1
  let ⟨P, hP⟩ := permutable_family_exists h.2
  ⟨O, P, hO, hP⟩

end LossyFunctions
