import Mathlib
import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.PolyTime
import Shared.Probability.Fourier.Definitions
import Shared.ProofSystems.CNF

/-!
# Circuit size, correlation, and the two polynomials

Circuits, CNFs, polynomial time and finite probability are those of the shared library. Its `HasDegreeLE f d` says that
`f` is the evaluation of an `MvPolynomial` of total degree at most `d`. Indices start at 0.
-/

noncomputable section

namespace DepthThree

open Complexity ProofSystems

variable {ι : Type}

/-- The field of two elements. The map `cubePoint` reads a string of bits as a vector over it. -/
abbrev 𝔽₂ := ZMod 2

/-! ## Circuits -/

/-- `f` has a circuit of depth at most `D` with at most `s` gates. These are ANDs and ORs of any fan-in, whose arguments
and results may be negated at no cost. (The paper negates only variables. So a lower bound here implies the paper's, by
`HasCircuit.of_literals`, and an upper bound implies it within a factor `2`, by `HasCircuit.without_negations`.) -/
def HasCircuit (D : ℕ) (f : (ι → 𝔽₂) → 𝔽₂) (s : ℕ) : Prop :=
  InSizeDepth .andOr (fun x => decide (f (cubePoint x) = 1)) s D

/-- The least number of gates in a circuit of depth `D` for `f`. There is such a circuit if `D ≥ 2` and the variables
are finitely many (`size_le_iff`). -/
def size (D : ℕ) (f : (ι → 𝔽₂) → 𝔽₂) : ℕ := sInf {s | HasCircuit D f s}

/-- A sequence of polynomials of degree at most three, which one Turing machine evaluates in polynomial time. -/
structure IsExplicitCubic (f : ∀ n, (Fin n → 𝔽₂) → 𝔽₂) : Prop where
  polyTime : PolyTime fun x : Σ n, Fin n → 𝔽₂ => f x.1 x.2
  degree : ∀ n, HasDegreeLE (f n) 3

/-! ## Correlation -/

/-- The function `(-1)^f`. -/
def sign (f : (ι → 𝔽₂) → 𝔽₂) (x : ι → Bool) : ℝ := bitSign (f (cubePoint x))

open Classical in
/-- The correlation `|E[g · 1_S]|` of a real function with a set of inputs. -/
def correlation [Fintype ι] (g : (ι → Bool) → ℝ) (S : (ι → Bool) → Prop) : ℝ :=
  |(unif (ι → Bool)).ex fun x => if S x then g x else 0|

/-- The largest correlation of `g` with a CNF of width `k`, which may have any number of clauses. It is attained
(`isGreatest_cnfCorrelation`). -/
def cnfCorrelation [Fintype ι] (k : ℕ) (g : (ι → Bool) → ℝ) : ℝ :=
  ⨆ F : {F : CNF ι // F.WidthAtMost k}, correlation g F.1.Holds

/-! ## A quadratic form in parities (Definition 6.1) -/

/-- The group `Γᵢ`, one of `r` intervals of nearly equal length into which the `m` variables are cut. -/
def group (m r : ℕ) (i : Fin r) : Finset (Fin m) :=
  {v : Fin m | i.val * m < (v.val + 1) * r ∧ (v.val + 1) * r ≤ (i.val + 1) * m}

/-- The `r` groups are gathered in blocks of this many. -/
def blockSize (r : ℕ) : ℕ := ⌈(r : ℝ) ^ (0.9 : ℝ)⌉₊

/-- The set `E` of pairs `i < l` in the same block. -/
abbrev Pair (r : ℕ) := {e : Fin r × Fin r // e.1 < e.2 ∧ e.1.val / blockSize r = e.2.val / blockSize r}

/-- The quadratic form `q_a(y)`. -/
def form {r : ℕ} (a : Pair r → 𝔽₂) (y : Fin r → 𝔽₂) : 𝔽₂ := ∑ e, a e * y e.1.1 * y e.1.2

/-- The cubic polynomial `f_{m,r}(a, x) = q_a(y(x))`, where `yᵢ(x)` is the parity of `x` on the group `Γᵢ`. The input
`z` consists of `a` on the left and `x` on the right. -/
def formOfParities (m r : ℕ) (z : Pair r ⊕ Fin m → 𝔽₂) : 𝔽₂ :=
  form (fun e => z (.inl e)) fun i => ∑ v ∈ group m r i, z (.inr v)

/-! ## The middle coefficient in a product of three polynomials -/

/-- The polynomial `∑ a_{i+l} xᵢ y_l`. The input `z` consists of `a`, `x` and `y`, which are `4b - 1` variables in
all. -/
def tripleProduct (b : ℕ) (z : Fin (2 * b - 1) ⊕ Fin b ⊕ Fin b → 𝔽₂) : 𝔽₂ :=
  ∑ i : Fin b, ∑ l : Fin b, z (.inl ⟨i.val + l.val, by omega⟩) * z (.inr (.inl i)) * z (.inr (.inr l))

end DepthThree
