import BlockCiphers.Definitions.PseudorandomFunctions

/-! Natural properties against an arbitrary class of tables and of an arbitrary size, and the two forms of their absence
through which the security proof passes. -/

namespace ThreeXors

/-- A natural property: a circuit of size S reads the truth table, accepts at least half of all tables and
rejects every table of the class. -/
def Natural {n : Nat} (Class : Table n → Prop) (S : Nat) : Prop :=
  ∃ A : Bits (Fin (bits n).length) → Bits Unit, HasCircuit A S ∧ 1 / 2 ≤ prob (bits _) (fun z => A z () = 1) ∧
    ∀ T, Class T → A (truth T) () = 0

/-- Natural properties against NC¹ of some quasi-polynomial size exist. -/
def NaturalForNC1 : Prop := ∃ a, ∀ c N, ∃ n ≥ N, Natural (n := n) (IsFormula (c * n.log2 + c)) (2 ^ n ^ a)

/-- For some p and α < 1, no natural property of size 2^(n^δ) rejects all sums of 2^u products with (log n)^p
factors, u ≤ n^α. -/
def NoPropertyAgainstSums (a b : Nat) : Prop := ∃ p c N, ∀ n ≥ N, ∃ u, u ^ (c + 1) ≤ n ^ c ∧
  ∀ k, k ^ b ≤ n ^ a → ¬Natural (n := n) (IsShortSumOfProducts (n.log2 ^ p) u) (2 ^ k)
/-- For some d, no natural property of size 2^(n^δ) rejects all formulas of depth d log n + d. -/
def NoPropertyAgainstFormulas (a b : Nat) : Prop := ∃ d N, ∀ n ≥ N,
  ∀ k, k ^ b ≤ n ^ a → ¬Natural (n := n) (IsFormula (d * n.log2 + d)) (2 ^ k)
def NC1GivesForms : Prop := ∀ a b, NoPropertyAgainstFormulas a b → NoPropertyAgainstSums a b

end ThreeXors
