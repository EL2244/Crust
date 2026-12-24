import Mathlib
import Shared.Probability.Definitions
import Shared.Algebra.Graphs.MultigraphDefs
import Shared.Cryptography.Definitions.Queries
/-!
# Definitions

Systems of equations (Definition 1.1), the random sets of Section 3, and the two constructions. A reader who wants only the
mirror theorem and its range can stop after the first of the three parts.

From the shared library come finite probability (`Law`, `unif`), multigraphs, and algorithms with an oracle (`QueryAlg`).
Mathlib's `N.descFactorial p` is the paper's `(N)ₚ = N (N - 1) ⋯ (N - p + 1)`, and its `g • A` is the translate of the set `A`.
-/
noncomputable section
open Finset
open Fintype (card)
open scoped Pointwise

namespace MirrorTheory

/-! ## Systems of equations -/

/-- A system of equations in the group `G`, with one unknown for each vertex of a multigraph and one equation for each edge.
The equation of the edge `i` is `P (tail i) = P (head i) * const i`.

A system inherits the notions of its graph, so `S.IsAcyclic` says that the graph is a forest. -/
structure System (G V E : Type) extends Multigraph V E where
  const : E → G

namespace System
variable {G V E : Type} [Group G] [Fintype G] [Fintype V] [Fintype E] (S : System G V E)

/-- The values `P` satisfy the equation `i`. -/
def Holds (P : V → G) (i : E) : Prop := P (S.tail i) = P (S.head i) * S.const i

/-- The values `P` satisfy all the equations. -/
def IsSolution (P : V → G) : Prop := ∀ i, S.Holds P i

/-- The equations imply `P a = P b`. -/
def Identifies (a b : V) : Prop := ∀ P, S.IsSolution P → P a = P b

/-- The equations do not imply that two different unknowns are equal. -/
def NonDegenerate : Prop := ∀ a b, a ≠ b → ¬S.Identifies a b

open Classical in
/-- The connected component of the unknown `a`. -/
def component (a : V) : Finset V := (S.toSimpleGraph.connectedComponentMk a).supp.toFinset

open Classical in
/-- The connected components. -/
def components : Finset (Finset V) := univ.image S.component

/-- The components with at least two unknowns. -/
def nontrivialComponents : Finset (Finset V) := {A ∈ S.components | 2 ≤ #A}

/-- The size of the largest component, which the paper calls `ξ_max`. -/
def maxSize : ℕ := S.components.sup (#·)

/-- The number of solutions with pairwise distinct entries. -/
def distinctSolutions : ℕ := Nat.card {P : V → G // S.IsSolution P ∧ P.Injective}

/-- The number `(N)ₚ / Nᵉ`, for `e` equations in `p` unknowns over a group of order `N`. It is the average of
`distinctSolutions` over all choices of the constants. -/
def average (_ : System G V E) : ℝ := (card G).descFactorial (card V) / (card G : ℝ) ^ card E

/-- Inequality (1.1): the constants of the system are no worse than average. -/
def MirrorInequality : Prop := S.average ≤ S.distinctSolutions

end System

/-- The bit strings of length `n` under XOR, with the operation written as multiplication. -/
abbrev BitStrings (n : ℕ) : Type := Multiplicative (Fin n → ZMod 2)

/-- Every acyclic non-degenerate system over the `n`-bit strings, with `p` unknowns and components of size at most `ξ`, has at
least `c (N)ₚ / Nᵉ` solutions with pairwise distinct entries. For `c = 1` this is the mirror inequality. -/
def BoundHolds (c : ℝ) (n : ℕ) (ξ : ℝ) (p : ℕ) : Prop :=
  ∀ (e : ℕ) (S : System (BitStrings n) (Fin p) (Fin e)), S.IsAcyclic → S.NonDegenerate → S.maxSize ≤ ξ →
    c * S.average ≤ S.distinctSolutions

/-- That bound holds for fewer than `p₀` unknowns, and fails for every number of unknowns from `p₀` to `N`. -/
def IsThreshold (c : ℝ) (n : ℕ) (ξ : ℝ) (p₀ : ℕ) : Prop :=
  p₀ ≤ 2 ^ n ∧ ∀ p ≤ 2 ^ n, BoundHolds c n ξ p ↔ p < p₀

/-! ## Random sets -/

/-- The data of Section 3: independent random subsets `B₀, …, B_k'` of `Ω`, whose orbits are named by the elements of `C`.
What is assumed of them is in `RandomSets.Hypotheses`. -/
structure RandomSets (Ω C : Type) where
  /-- The orbit of a point. -/
  orbit : Ω → C
  /-- The size of the smallest orbit, or any positive lower bound on it. -/
  N : ℕ
  /-- The sets `B₁, …, B_k` have at least two points. -/
  k : ℕ
  /-- The later sets, up to `B_k'`, are single points. -/
  k' : ℕ
  /-- The distribution of `B_j`. The set `B₀` is the fixed set `F`. -/
  μ : ℕ → Law (Finset Ω)
  /-- The number `n_jc` of points of `B_j` in the orbit `c`. -/
  count : ℕ → C → ℕ
  /-- The parameters of (Intersection) and (Codegree). The paper takes `w₀ = w₁`, and any `w₀ ≥ w₁` is allowed here. -/
  w : ℕ → ℝ

namespace RandomSets
variable {Ω C : Type} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C] (R : RandomSets Ω C)

/-- The size `N_c` of an orbit. -/
def orbitSize (c : C) : ℕ := #{x | R.orbit x = c}

/-- The size of `B_j`. -/
def n (j : ℕ) : ℕ := ∑ c, R.count j c

/-- For `w = n`, this is the sum of the cubes of the sizes, over `N`. -/
def s : ℝ := (∑ j ∈ range (R.k + 1), R.w j * (R.n j : ℝ) ^ 2) / R.N

/-- Twice the head start: points of one set cannot collide. -/
def m : ℝ := (∑ j ∈ Icc 1 R.k, (R.n j : ℝ) * (R.n j - 1)) / R.N

/-- The gain from repeats. The subtraction is in `ℕ`, so it takes the positive part. -/
def γ : ℝ := ∑ i ∈ Icc 1 R.k, ∑ j ∈ range i, (R.μ i).ex fun S => (R.μ j).ex fun B => (#(S ∩ B) - 1 : ℕ)

/-- The probability that loose points, as many in each orbit as `B_i` has, would all avoid the earlier sets. -/
def b (i : ℕ) : ℝ := ∏ c, (1 - (∑ j ∈ range i, R.count j c : ℕ) / (R.orbitSize c : ℝ)) ^ R.count i c

/-- The setting of Section 3. Independence is not listed, since the statements draw the sets from the product `Law.pi`. -/
structure Hypotheses (H : Type) [Group H] [MulAction H Ω] : Prop where
  orbit_eq_iff : ∀ x y, R.orbit x = R.orbit y ↔ y ∈ MulAction.orbit H x
  N_pos : 0 < R.N
  N_le : ∀ c, R.N ≤ R.orbitSize c
  fixed : ∃ F, R.μ 0 = .pure F
  invariant : ∀ j ∈ Icc 1 R.k', ∀ h : H, (R.μ j).map (h • ·) = R.μ j
  count_eq : ∀ j ≤ R.k', ∀ B ∈ (R.μ j).support, ∀ c, #{x ∈ B | R.orbit x = c} = R.count j c
  room : ∀ c, ∑ j ∈ range (R.k' + 1), R.count j c ≤ R.orbitSize c
  k_le : R.k ≤ R.k'
  large : ∀ j ∈ Icc 1 R.k, 2 ≤ R.n j ∧ 2 ≤ R.w j
  single : ∀ j ∈ Ioc R.k R.k', R.n j = 1
  n_sorted : ∀ i ≤ R.k, ∀ j ∈ Ico 1 i, R.n i ≤ R.n j
  w_sorted : ∀ i ≤ R.k, ∀ j < i, R.w i ≤ R.w j
  /-- The hypothesis (Intersection). -/
  intersection : ∀ i ≤ R.k, ∀ j ∈ Ico 1 i, ∀ S ∈ (R.μ i).support, ∀ B ∈ (R.μ j).support, #(S ∩ B) ≤ R.w i
  /-- The hypothesis (Codegree). -/
  codegree : ∀ i ∈ Icc 1 R.k, ∀ x y, x ≠ y → ((R.μ i).pr fun B => x ∈ B ∧ y ∈ B) ≤ R.w i / R.N

end RandomSets

/-! ## Two constructions -/

/-- The function `x ↦ π(0‖x) ⊕ π(1‖x)` of the introduction. -/
def xorOfPermutation {n : ℕ} (π : Equiv.Perm (Fin (n + 1) → ZMod 2)) (x : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  π (Fin.cons 0 x) + π (Fin.cons 1 x)

/-- The distinguisher that asks for the values at the listed inputs and waits for a zero. -/
def waitForZero {Q R : Type} [Zero R] [DecidableEq R] : List Q → Cryptography.QueryAlg Q R Bool
  | [] => .ret false
  | x :: xs => .ask x fun r => if r = 0 then .ret true else waitForZero xs

/-- Encrypted Davies–Meyer, `x ↦ π₂(π₁(x) x)`. -/
def encryptedDaviesMeyer {G : Type} [Group G] (π : Equiv.Perm G × Equiv.Perm G) (x : G) : G := π.2 (π.1 x * x)

end MirrorTheory
