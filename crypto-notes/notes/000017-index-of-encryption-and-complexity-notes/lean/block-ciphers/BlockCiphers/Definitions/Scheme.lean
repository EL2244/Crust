import ThreeXors.Definitions.GeneralTheorem
import ThreeXors.Definitions.QuasiPolynomial

/-! # What the scheme needs

Depth, natural properties, the hint problem, short witnesses and sums of products. These definitions extend those of the
companion project, and most of them share its namespace.

Exponents are fractions: "size 2^(x^(a/b))" means size 2^k for every k with k^b ≤ x^a. -/

namespace ThreeXors
open Classical

/-! ## Depth -/

/-- A formula whose gates are arbitrary functions of two bits. -/
inductive Formula (ι : Type) : Type
  | var (i : ι) | const (c : Fin 2) | gate (op : Fin 2 → Fin 2 → Fin 2) (l r : Formula ι)

def Formula.val {ι : Type} (x : Bits ι) : Formula ι → Fin 2
  | var i => x i | const c => c | gate op l r => op (l.val x) (r.val x)

def Formula.depth {ι : Type} : Formula ι → Nat
  | var _ => 0 | const _ => 0 | gate _ l r => max l.depth r.depth + 1

/-- The Boolean function T of n bits has at most the given depth. -/
def IsFormula {n : Nat} (depth : Nat) (T : Table n) : Prop :=
  ∃ φ : Formula (Fin n), φ.depth ≤ depth ∧ ∀ x, T x = φ.val x

/-- The truth table of T, as a string of 2^n bits. -/
def truth {n : Nat} (T : Table n) : Bits (Fin (bits n).length) := fun j => T (bits n)[j]

end ThreeXors

/-! ## The first requirement: no natural properties -/

namespace NaturalProperties
open ThreeXors Classical

/-- Some circuit of size S accepts at least half of all strings of 2^μ bits and rejects the truth table of every
function of μ bits that has depth D. -/
def ExistsAt (μ D S : Nat) : Prop :=
  ∃ A : Bits (Fin (bits μ).length) → Bits Unit, HasCircuit A S ∧ 1 / 2 ≤ prob (bits _) (fun z => A z () = 1) ∧
    ∀ φ : Formula (Fin μ), φ.depth ≤ D → A (fun j => φ.val (bits μ)[j]) () = 0

/-- Natural properties against NC¹ exist: for every d and infinitely many μ there is one of size 2^μ against depth
d log μ + d. -/
def ExistAgainstNC1 : Prop := ∀ d N, ∃ μ ≥ N, ExistsAt μ (d * μ.log2 + d) (2 ^ μ)

end NaturalProperties

namespace ThreeXors
open Classical

/-! ## The second requirement: the hint problem, or short witnesses -/

/-- The hint problem is hard at the quasi-polynomial exponent γ = a/b. For all large L, no circuit of size
2^((log L)^γ) solves it for all maps of size L³ with L hidden bits and strings of L bits. -/
def HintsHard (a b : Nat) : Prop := ∃ N, ∀ L ≥ N, ∀ k, k ^ b ≤ L.log2 ^ a → ¬HintSolved L (L ^ 3) (2 ^ k)

/-- Short witnesses are hard at the exponent σ = a/b. For some c and all large v there is a verifier of depth c log v,
with instances of v^c bits and witnesses of v bits, such that no circuit of size 2^(v^σ) decides whether an instance has
a witness. -/
def ShortWitnessesAreHard (a b : Nat) : Prop :=
  ∃ c N, ∀ v ≥ N, ∃ φ : Formula (Fin (v ^ c) ⊕ Fin v), φ.depth ≤ c * v.log2 ∧ ∀ k, k ^ b ≤ v ^ a →
    ¬HasCircuit (fun y (_ : Unit) => if ∃ x : Bits (Fin v), φ.val (Sum.elim y x) = 1 then 1 else 0) (2 ^ k)

/-! ## Sums of products -/

/-- f is a (T, Λ)-sum of products. For every choice of T disjoint groups of variables, f is an XOR of 2^Λ products of T
factors, and the factor with the number v does not depend on the variables of group v. The factors are arbitrary Boolean
functions. -/
def IsShortSumOfProducts {μ : Nat} (T Λ : Nat) (f : Table μ) : Prop :=
  ∀ group : Fin μ → Option (Fin T), ∃ h : Fin (2 ^ Λ) → Fin T → Table μ,
    (∀ j v x x', (∀ i, group i ≠ some v → x i = x' i) → h j v x = h j v x') ∧
      ∀ x, f x = sum _ fun j => prod _ fun v => h j v x

end ThreeXors
