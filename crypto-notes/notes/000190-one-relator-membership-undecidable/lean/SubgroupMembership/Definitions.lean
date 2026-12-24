import Shared.Algebra.Groups.PresentationDefs

/-!
# Definitions

Groups, presentations, graphs and computability are Mathlib's. In particular `ComputablePred p` says that an algorithm
decides the predicate `p`. The file imported above adds the value `evalWord x w` of a word, and Artin's presentation of
`BraidGroup n`.
-/

namespace SubgroupMembership

open FreeGroup (evalWord of)
open SimpleGraph (cycleGraph)
open scoped commutatorElement

variable {G V : Type} [Group G] {n : ℕ}

/-! ## Membership problems

An algorithm is handed an element of `G` as a word in generators `x 0, …, x (n - 1)`. The last three definitions ask for
some choice of generators; by `GeneratorsDoNotMatter` they then hold for every choice. -/

/-- A word in `n` letters and their inverses: `(i, true)` is the letter `i`, and `(i, false)` is its inverse. -/
abbrev Word (n : ℕ) : Type := List (Fin n × Bool)

/-- The membership problem of a fixed subset `S`: given a word, does its value lie in `S`? -/
def MembershipProblem (x : Fin n → G) (S : Set G) : Word n → Prop := fun w => evalWord x w ∈ S

/-- The problem in which the subgroup is part of the input: given `(g, [h₁, …, hₖ])`, is `g ∈ ⟨h₁, …, hₖ⟩`? -/
def SubgroupMembershipProblem (x : Fin n → G) : Word n × List (Word n) → Prop :=
  fun p => evalWord x p.1 ∈ Subgroup.closure (evalWord x '' {h | h ∈ p.2})

/-- No algorithm decides whether a word stands for an element of `S`. -/
def HasUndecidableMembership (S : Set G) : Prop :=
  ∃ (n : ℕ) (x : Group.Generators G (Fin n)), ¬ComputablePred (MembershipProblem x.val S)

variable (G) in
/-- The group has a finitely generated subgroup with undecidable membership problem. -/
def HasUndecidableSubgroup : Prop := ∃ H : Subgroup G, H.FG ∧ HasUndecidableMembership (H : Set G)

variable (G) in
/-- One algorithm decides, given words `g, h₁, …, hₖ`, whether `g ∈ ⟨h₁, …, hₖ⟩`. -/
def HasDecidableSubgroupMembership : Prop :=
  ∃ (n : ℕ) (x : Group.Generators G (Fin n)), ComputablePred (SubgroupMembershipProblem x.val)

/-! ## The groups -/

/-- The free group of rank `r`. -/
abbrev F (r : ℕ) : Type := FreeGroup (Fin r)

/-- The one-relator group `⟨a, s ∣ [a, s⁻ᵏ a sᵏ]⟩`, with the generator `0` for `a` and the generator `1` for `s`. -/
abbrev OneRelatorGroup (k : ℕ) : Type := PresentedGroup {⁅(of 0 : F 2), ((of 1 ^ k)⁻¹ * of 0 * of 1 ^ k : F 2)⁆}

/-- The group `⟨a, t ∣ [a, t⁻¹ a t]⟩` of Burns, Karrass and Solitar, which the paper calls `G`. -/
abbrev BKS : Type := OneRelatorGroup 1

/-- Its generator `t`. -/
def BKS.t : BKS := .of 1

/-- The group `⟨a, s ∣ [a, s⁻² a s²]⟩`. -/
abbrev E : Type := OneRelatorGroup 2

/-- The right-angled Artin group `A(Γ)` has a generator for each vertex, and adjacent generators commute. -/
abbrev ArtinGroup (Γ : SimpleGraph V) : Type := PresentedGroup {r | ∃ u v, Γ.Adj u v ∧ r = ⁅of u, of v⁆}

/-- A graph is chordal if it has no induced cycle of length at least four. -/
def IsChordal (Γ : SimpleGraph V) : Prop := ∀ n ≥ 4, ¬(cycleGraph n).IsIndContained Γ

/-- The subgroup that the orbit of a finite set under an automorphism generates. -/
def orbitSubgroup (φ : MulAut G) (X : Finset G) : Subgroup G := .closure {g | ∃ x ∈ X, ∃ i : ℤ, g = (φ ^ i) x}

/-! ## The Collatz map and the pentagon -/

/-- The Collatz map. -/
def collatz (N : ℕ) : ℕ := if N % 2 = 1 then (3 * N + 1) / 2 else N / 2

namespace Pentagon

/-- The generators `a₀, …, a₄` of `A(C₅)`. -/
abbrev a (i : Fin 5) : ArtinGroup (cycleGraph 5) := .of i

/-- The subgroup with the six generators (2.2). -/
def collatzSubgroup : Subgroup (ArtinGroup (cycleGraph 5)) := .closure
  {a 2 * (a 1 ^ 2)⁻¹,  a 0 * a 2 * (a 1 ^ 3)⁻¹ * (a 0)⁻¹,  a 0 ^ 2 * a 2 * (a 1)⁻¹ * (a 0 ^ 2)⁻¹,
    a 1 * a 3 * (a 1 ^ 2)⁻¹ * (a 0)⁻¹,  a 1 ^ 2 * a 3 * (a 1)⁻¹ * (a 0 ^ 2)⁻¹,  a 1 * a 4 * (a 1)⁻¹}

end Pentagon

/-- The twists about the five curves of Figure 6, as braids on four strands. -/
def twist : Fin 5 → BraidGroup 4 :=
  let σ₁ : BraidGroup 4 := .σ (0 : Fin 3)
  let σ₂ : BraidGroup 4 := .σ (1 : Fin 3)
  let σ₃ : BraidGroup 4 := .σ (2 : Fin 3)
  ![σ₁ ^ 2, σ₃ ^ 2, (σ₂ * σ₃) ^ 3, σ₂ ^ 2, (σ₁ * σ₂) ^ 3]

end SubgroupMembership
