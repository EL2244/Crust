import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorsAndGenerators
import ThreeXors.PublicKeys.KeyEncapsulation.EncodingsOfPuncturedPrograms

/-! # Encodings given by circuits

The statements that the folder `CircuitFamilies` uses. `HasEncodings` says that every small tree program has a perfectly
correct path-hiding encoding with small circuits, as in Theorem 14.12 once a good string is fixed. `PolynomialEncodings`
and `SubexponentialEncodings` are its two asymptotic forms. -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Pke.Keys Pke.Path Filter

/-- A generator with one bit of stretch whose output bits have branching programs of size `c`, like the map G of
Definition 14.1. -/
structure ShallowStep (n c S : ℕ) (ε : ℝ) (G : V n → V n × F2) : Prop extends Step n c S ε G where
  prog : HasProgs G c

/-- Every tree program of size `T` has a perfectly correct encoding of size `Z` that is (S, ε)-path-hiding. -/
def HasEncodings (T Z S : ℕ) (ε : ℝ) : Prop :=
  ∀ (σ o d : ℕ) (P : Program (V σ) (V o)), P.Sized d T →
    ∃ (r b : ℕ) (B : Encoding (V σ) (V o) (V r) (V b) d), B.Sized Z ∧ B.Correct P 0 ∧ B.Hiding P S ε

/-- Programs of polynomial size have encodings whose size is one polynomial, whatever polynomial security is asked
for. -/
def PolynomialEncodings : Prop := ∀ j, ∃ e, ∀ C, ∀ᶠ t in atTop, HasEncodings (t ^ j) (t ^ e) (t ^ C) (1 / t ^ C)

/-- Programs of size polynomial in `t` have encodings of polynomial size with security 2^(t²). -/
def SubexponentialEncodings : Prop :=
  ∀ j, ∃ e, ∀ᶠ t in atTop, HasEncodings (t ^ j) (t ^ e) (2 ^ t ^ 2) (1 / 2 ^ t ^ 2)

end Pke.Obf
