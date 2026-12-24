import FregeModP.Definitions.Principles
/-!
# Ranks, interpretations and boards (Sections 7 and 8)

These notions state the two halves of the method. The bounds for particular formulas do not mention them.
-/
noncomputable section
namespace FregeModP
open ProofSystems Finset Module Submodule
variable {p : ℕ} {Ω V : Type}

/-- The Boolean function that is 1 at the points where `P` holds, and 0 elsewhere. -/
def indicator (p : ℕ) (P : Ω → Prop) : Ω → ZMod p := Set.indicator {ω | P ω} 1

/-- A system of equations over F_p on the points `Ω`, given by two families of spaces of functions. -/
structure Equations (p : ℕ) (Ω : Type) where
  /-- The functions of degree at most `k`. -/
  B (k : ℕ) : Submodule (ZMod p) (Ω → ZMod p)
  /-- The span of the tests of degree `k`: the multiples of the equations that stay within that degree. -/
  I (k : ℕ) : Submodule (ZMod p) (Ω → ZMod p)

namespace Equations

/-- Degrees behave as they should (7.1). The product of two spaces is the span of the products of their members. -/
class Filtered (E : Equations p Ω) : Prop where
  one_mem : 1 ∈ E.B 0
  I_le_B : ∀ k, E.I k ≤ E.B k
  B_mono : Monotone E.B
  I_mono : Monotone E.I
  B_mul_B : ∀ j k, E.B j * E.B k ≤ E.B (j + k)
  B_mul_I : ∀ j k, E.B j * E.I k ≤ E.I (j + k)

/-- The paper's ρ(k, k'): the dimension of B_k modulo I_k'. Dually, it is the dimension of the fake solutions of
degree `k` that survive to degree `k'`. -/
def rank (E : Equations p Ω) (k k' : ℕ) : ℕ := finrank (ZMod p) ((E.B k).map (E.I k').mkQ)

/-- The dimension of Q_k = B_k / I_k, and dually of all fake solutions of degree `k`. -/
def dim (E : Equations p Ω) (k : ℕ) : ℕ := E.rank k k

/-- `Φ` has an interpretation of degree `c` (Definition 7.1): its variables are Boolean functions `X v` of that degree,
and each clause follows from the equations, in that 1 ∈ I_c + ∑ B_c ℓ, where ℓ runs over its literals. -/
def Interprets (E : Equations p Ω) (c : ℕ) (Φ : CNF V) : Prop :=
  ∃ X : V → Ω → Bool, (∀ v, indicator p (X v · = true) ∈ E.B c) ∧
    ∀ C ∈ Φ, 1 ∈ E.I c ⊔ E.B c * span (ZMod p) {indicator p (X l.1 · = l.2) | l ∈ C}

end Equations

/-! ## The equations of a bijection -/

variable {m n : ℕ}

/-- No two cells share a row or a column. -/
def IsMatching (μ : Finset (Cell m n)) : Prop := ∀ e ∈ μ, ∀ e' ∈ μ, e.1 = e'.1 ↔ e.2 = e'.2

/-- The points of the board are all its matchings, perfect or not. -/
abbrev Matching (m n : ℕ) := {μ : Finset (Cell m n) // IsMatching μ}

/-- A vertex of the board is a row or a column. -/
abbrev Vertex (m n : ℕ) := Fin m ⊕ Fin n

def cellsAt : Vertex m n → Finset (Cell m n) := Sum.elim row column

/-- The monomial x_σ indicates that a matching contains the cells `σ`. -/
def monomial (p : ℕ) (σ : Finset (Cell m n)) : Matching m n → ZMod p := indicator p fun μ => σ ⊆ μ.1

/-- The function u_v = 1 - ∑ x_e indicates that the vertex `v` is unmatched. -/
def unmatched (p : ℕ) (v : Vertex m n) : Matching m n → ZMod p := 1 - ∑ e ∈ cellsAt v, monomial p {e}

/-- The equations u_v = 0 of the `m` by `n` board. If `m > n` they have no solution. -/
def board (p m n : ℕ) : Equations p (Matching m n) where
  B k := span (ZMod p) {f | ∃ σ, #σ ≤ k ∧ f = monomial p σ}
  I k := span (ZMod p) {f | ∃ σ v, #σ < k ∧ f = monomial p σ * unmatched p v}

end FregeModP
