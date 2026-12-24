import Shared.Complexity.Definitions.Netlist
import Shared.Cryptography.Definitions.Algorithms

/-!
# Indistinguishability obfuscation

An obfuscated program is a string that a public algorithm evaluates. At the security parameter `n`, the obfuscator takes
circuits with `n` inputs, `n` gates and `n` outputs. Any other circuit is first padded to this shape.
-/

noncomputable section
namespace Cryptography
open Complexity

/-- An obfuscator for circuits with `l` inputs, `s` gates and `m` outputs. It writes programs in `P`. -/
structure Obfuscator (l s m : ℕ) (P : Type) where
  obf : Gates (Fin l) (Fin m) s → Law P
  eval : P → Str l → Str m

namespace Obfuscator
variable {l s m : ℕ} {P : Type} (O : Obfuscator l s m P)

/-- Except with probability `δ`, the program agrees with the circuit on all inputs. -/
def Correct (δ : ℝ) : Prop := ∀ C, ((O.obf C).pr fun p => O.eval p ≠ C.run) ≤ δ

/-- The obfuscations of two circuits with the same function are indistinguishable. -/
def Hides [Bits P] (S : ℕ) (ε : ℝ) : Prop :=
  ∀ C C' : Gates (Fin l) (Fin m) s, C.run = C'.run → O.obf C ≈[S, ε] O.obf C'

end Obfuscator

/-- Obfuscation runs in probabilistic polynomial time, and evaluation in polynomial time. -/
structure Obfuscator.IsEfficient {l s m : ℕ → ℕ} {P : ℕ → Type} [∀ n, Coded (P n)]
    (O : ∀ n, Obfuscator (l n) (s n) (m n) (P n)) : Prop where
  obf : PPT fun n => (O n).obf
  eval : Efficient fun n => Function.uncurry (O n).eval

/-- **Indistinguishability obfuscation exists:** some efficient obfuscator is correct and secure at the level `L`. The level
bounds the error too. Since circuits can be padded, `AtSize (2 ^ ·)` says the same here as `Subexponentially`. -/
def ObfuscationExists (L : Level) : Prop :=
  ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n n (Str (p n))),
    Obfuscator.IsEfficient O ∧ L fun n S ε => (O n).Correct ε ∧ (O n).Hides S ε

/-- The same for an obfuscator that never errs. -/
def PerfectObfuscationExists (L : Level) : Prop :=
  ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n n (Str (p n))),
    Obfuscator.IsEfficient O ∧ (∀ n, (O n).Correct 0) ∧ L fun n => (O n).Hides

end Cryptography
