import Shared.Cryptography.Definitions.Obfuscation

/-!
# Obfuscating programs between two given types

This is the form in which constructions use an obfuscator, usually written `iO(1ⁿ, 1ˢ, C)`: a circuit with at most `s`
gates is padded and then obfuscated. It is the usual notion when every string of the right length is an element of `X`,
and then `ObfuscationExists.programs` obtains it from the basic form. For other types `X` it can be stronger.
-/

noncomputable section
namespace Cryptography
open Complexity

variable {X Y P : Type} [Bits X] [Bits Y]

/-- The circuit `C` computes the bits of `f x` from those of `x`. -/
def Implements (C : Netlist (Idx X) (Idx Y)) (f : X → Y) : Prop := ∀ x, C.run (bit · x) = (bit · (f x))

/-- An obfuscator for circuits from `X` to `Y`. It writes programs in `P`. -/
structure ProgramObfuscator (X Y P : Type) [Bits X] [Bits Y] where
  obf : Netlist (Idx X) (Idx Y) → Law P
  eval : P → X → Y

namespace ProgramObfuscator
variable (O : ProgramObfuscator X Y P)

/-- Except with probability `δ`, a circuit with at most `s` gates keeps its function. -/
def Correct (s : ℕ) (δ : ℝ) : Prop := ∀ C f, C.1 ≤ s → Implements C f → ((O.obf C).pr fun p => O.eval p ≠ f) ≤ δ

/-- Two circuits for one function, each with at most `s` gates, have indistinguishable obfuscations. -/
def Hides [Bits P] (s S : ℕ) (ε : ℝ) : Prop :=
  ∀ C C' (f : X → Y), C.1 ≤ s → C'.1 ≤ s → Implements C f → Implements C' f → O.obf C ≈[S, ε] O.obf C'

end ProgramObfuscator

/-- Obfuscation runs in probabilistic polynomial time, and evaluation in polynomial time. -/
structure ProgramObfuscator.IsEfficient {X Y P : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (Y n)] [∀ n, Coded (X n)]
    [∀ n, Coded (Y n)] [∀ n, Coded (Idx (X n))] [∀ n, Coded (Idx (Y n))] [∀ n, Coded (P n)]
    (O : ∀ n, ProgramObfuscator (X n) (Y n) (P n)) : Prop where
  obf : PPT fun n => (O n).obf
  eval : Efficient fun n => Function.uncurry (O n).eval

end Cryptography
