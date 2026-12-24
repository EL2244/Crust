import NashFromLpn.Assumptions.Compression
import NashFromLpn.Assumptions.FromThreeXors
import NashFromLpn.Assumptions.LocalFunctions
import NashFromLpn.Assumptions.Lpn
import NashFromLpn.Statements
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Cryptography.PublicKey.Notions

/-!
# LPN and the other assumptions (Section 10)

Each of the three assumptions is brought into the form in which the companion papers make it. From there they build a public-key
encryption scheme, and a family of obfuscators whose security falls with the size of the truth table
(`Assumptions/FromThreeXors`). The first gives a one-way function, and the second a compressing obfuscator.
-/

namespace NashFromLpn
open Cryptography
open PathHiding (CompressingObfuscatorExists)

variable {hardness : Hardness}

theorem SomeProblemIsHard.schemes : SomeProblemIsHard hardness.level → hardness.Schemes
  | .lpn _ pos _ hard => (hard.lowNoiseLpn pos).schemes
  | .goldreich _ _ _ long hard => (hard.somePredicateHides long).schemes
  | .sparseLpn _ _ _ arity long pos below hard => (hard.somePredicateHides arity long pos.le below).schemes

theorem SomeProblemIsHard.primitives (hard : SomeProblemIsHard hardness.level) :
    OneWayFunctionExists hardness.level ∧ CompressingObfuscatorExists hardness.level :=
  ⟨hard.schemes.encryption.encryptionExists.oneWayFunctionExists, hard.schemes.obfuscators.compressing⟩

/-- **Proposition 10.6.** -/
theorem assumptions_give_primitives : AssumptionsGivePrimitives :=
  ⟨SomeProblemIsHard.primitives (hardness := .polynomial), SomeProblemIsHard.primitives (hardness := .subexponential)⟩

end NashFromLpn
