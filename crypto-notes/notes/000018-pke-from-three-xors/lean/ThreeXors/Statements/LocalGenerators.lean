import ThreeXors.Definitions.GeneralTheorem

/-! # Local generators and balanced predicates, in the working definitions

Local pseudorandom generators, together with the hardness of the hint problem, give obfuscation and public-key
encryption. Goldreich's function gives both of these assumptions. This file has the forms in which the proof reaches the
two implications. The forms for the reader are in `Paper/StatementsInFull`.

Seeds and keys have n = 2^u bits, and there are m = 2^(u + ⌊u/d⌋) outputs. Adversaries are non-uniform classical
circuits, and L allows the size 2^j if `L u j` holds. Several statements assert that there is a constant e for which
a bound of 1/e on the adversary's advantage suffices. In the proof, this constant is astronomically large. -/

/-! ## The assumptions -/

namespace ThreeXors

/-- For all large y, the hint problem with n = 2^y hidden bits and n^3 inner wires is not solved at size
2^(2^⌊y/r⌋). -/
def HintHardSubexponentially (r : Nat) : Prop :=
  ∃ N, ∀ y ≥ N, ¬HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ 2 ^ (y / r))

/-- For every j and all large y, the hint problem with n = 2^y hidden bits and n^3 inner wires is not solved at
size n^j. -/
def HintHardPolynomially : Prop :=
  ∀ j, ∃ N, ∀ y ≥ N, ¬HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ (j * y))

end ThreeXors

namespace Local
open ThreeXors

/-- No circuit of size S distinguishes X from Y with advantage above 1/e. -/
def Fools {Ω Ω' κ : Type} (l : List Ω) (X : Ω → Bits κ) (l' : List Ω') (Y : Ω' → Bits κ) (S e : Nat) : Prop :=
  ∀ A : Bits κ → Bits Unit, HasCircuit A S →
    Close (prob l fun ω => A (X ω) () = 1) (prob l' fun ω => A (Y ω) () = 1) e

/-- There are k-local generators that are pseudorandom with advantage 1/e. A circuit of size n^c computes the positions
(as indicator vectors) and the truth tables of all output bits from a uniform string w, which the adversary also
sees. -/
def LocalGenerator (k d c e : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N,
    ∃ (p : Nat) (place : Bits (Fin p) → Fin (2 ^ (u + u / d)) → Fin k → Fin (2 ^ u))
      (P : Bits (Fin p) → Fin (2 ^ (u + u / d)) → Bits (Fin k) → Fin 2),
    HasCircuit (κ := Fin (2 ^ (u + u / d)) × (Fin k × Fin (2 ^ u) ⊕ Fin (bits k).length))
      (fun w (i, q) => q.elim (fun (j, x) => if place w i j = x then 1 else 0) fun z => P w i (bits k)[z])
      (2 ^ (c * u)) ∧
    ∀ j, L u j →
      Fools (pairs (bits p) (bits (2 ^ u))) (fun (w, s) => Sum.elim w fun i => P w i fun a => s (place w i a))
        (pairs (bits p) (bits (2 ^ (u + u / d)))) (fun (w, y) => Sum.elim w y) (2 ^ j) e

end Local

/-! ## Perfectly correct obfuscators that are families of circuits -/

namespace CircuitObfuscation
open ThreeXors

/-- The assumption T and the hardness of the hint problem together give obfuscation. In the polynomial case, both
hold against every polynomial size, and they give obfuscation for short inputs. In the subexponential case, each
holds against some subexponential size, and they give obfuscation for all circuits. -/
def WithHint (T : (Nat → Nat → Prop) → Prop) : Prop :=
  ((∀ j, T (polynomialSize j)) → HintHardPolynomially → ShortObfuscation) ∧
    ∀ s r, 0 < s → 0 < r → T (subexponentialSize s) → HintHardSubexponentially r → Obfuscation

/-- A local generator and a hard hint problem give such obfuscators. The constant e does not depend on c. -/
def FromLocalGenerator : Prop := ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ c, WithHint (Local.LocalGenerator k d c e)

end CircuitObfuscation

/-! ## Any two conclusions -/

namespace Schemes
open ThreeXors CircuitObfuscation

variable (P X : Prop)

/-- If the assumption T and the hardness of the hint problem both hold against every polynomial size, then P holds.
If each of them holds against some subexponential size, then X holds. -/
def _root_.ThreeXors.InBothCasesWithHint (T : (Nat → Nat → Prop) → Prop) : Prop :=
  ((∀ j, T (polynomialSize j)) → HintHardPolynomially → P) ∧
    ∀ s r, 0 < s → 0 < r → T (subexponentialSize s) → HintHardSubexponentially r → X

/-- The conclusions follow from a local generator with a public random hypergraph and the hardness of the hint
problem. -/
def FromLocalGenerator : Prop :=
  ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ c, InBothCasesWithHint P X (Local.LocalGenerator k d c e)

end Schemes

/-! ## Goldreich's function with any balanced predicate

In this section P is a predicate on k bits. One-wayness is `GoldreichOneWay`, which bounds the success probability
by 1/2 and has no hidden constant e. -/

namespace AnyPredicate
open ThreeXors

/-- For all large n, no circuit of a size that L allows distinguishes the m outputs of Goldreich's function with the
predicate P from a uniform string with advantage above 1/e. The circuit is also given the uniform hypergraph z. -/
def GoldreichPseudorandom {k : Nat} (P : Bits (Fin k) → Fin 2) (d e : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j →
    Local.Fools (pairs (bits _) (bits (2 ^ u)))
      (fun (z, K) => Sum.elim z (listOutputs (outputBit P u) (2 ^ (u + u / d)) (Sum.elim z K)))
      (pairs (bits _) (bits _)) (fun (z, y) => Sum.elim z y) (2 ^ j) e

/-- **One-wayness gives a local generator.** For every balanced P and all constants d, e ≥ 1, one-wayness gives both a
generator with advantage at most 1/e and the hardness of the hint problem. The generator has locality 60 d k and
2^(u + ⌊u/(4d)⌋) outputs, and a circuit of size n^6 computes its hypergraph and truth tables from a public uniform
string. In the polynomial case, both conclusions hold against every polynomial size. In the subexponential case,
each holds against some subexponential size. -/
def OneWayGivesGenerator : Prop :=
  ∀ k d e (P : Bits (Fin k) → Fin 2), 0 < d → 0 < e → IsBalanced P →
    InBothCases
      ((∀ j, Local.LocalGenerator (60 * d * k) (4 * d) 6 e (polynomialSize j)) ∧ HintHardPolynomially)
      (∃ s r, 0 < s ∧ 0 < r ∧
        Local.LocalGenerator (60 * d * k) (4 * d) 6 e (subexponentialSize s) ∧ HintHardSubexponentially r)
      (GoldreichOneWay P d)

/-- Each of two assumptions on Goldreich's function gives A in the polynomial case and X in the subexponential case.
The first is one-wayness for a balanced P. The second is pseudorandomness with advantage at most 1/e, for some
constant e that depends only on k and d. For the second, P need not be balanced. -/
def FromBalanced (A X : Prop) : Prop :=
  (∀ k d (P : Bits (Fin k) → Fin 2), 0 < d → IsBalanced P → InBothCases A X (GoldreichOneWay P d)) ∧
    ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ P : Bits (Fin k) → Fin 2, InBothCases A X (GoldreichPseudorandom P d e)

end AnyPredicate

-- The project `block-ciphers` opens this namespace.
namespace Goldreich
end Goldreich
