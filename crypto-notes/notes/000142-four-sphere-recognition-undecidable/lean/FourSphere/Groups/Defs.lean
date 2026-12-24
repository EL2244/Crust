import FourSphere.Statements
import Shared.Algebra.Groups.FreeGroup
import Shared.Complexity.Definitions.PolyTime

/-!
# What the topology needs to know about groups
-/
namespace FourSphere

open Complexity Monoid Monoid.Coprod

variable {α G H : Type} [Coded α] [Group G] [Group H]

/-- The map `f` presents `H` as the quotient of `G` by the relators `s`. -/
structure IsQuotientBy (f : G →* H) (s : Set G) : Prop where
  surjective : Function.Surjective f
  ker : f.ker = Subgroup.normalClosure s

/-- The elements `a` and `b` freely generate a free group of rank 2. -/
def FreePair (a b : G) : Prop := Function.Injective (FreeGroup.lift ![a, b])

/-- An algorithm writes `u a` as a word in finitely many fixed elements. -/
def IsComputableWord (u : α → G) : Prop :=
  ∃ (k : ℕ) (g : Fin k → G) (c : α → Word k), TuringComputable c ∧ ∀ a, u a = FreeGroup.evalWord g (c a)

open FreeGroup (of) in
/-- The group of the `n`-twist-spun trefoil: the trefoil group `⟨μ, μ' | μμ'μ = μ'μμ'⟩`, with `μⁿ` made central. -/
abbrev BlockGroup (n : ℕ) : Type :=
  PresentedGroup (α := Fin 2) {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹, of 0 ^ n * of 1 * (of 1 * of 0 ^ n)⁻¹}

/-- The meridian of a block. -/
def BlockGroup.μ (n : ℕ) : BlockGroup n := PresentedGroup.of 0

/-- The groups that are put together from blocks like a row of dominoes. Each has a distinguished element, its meridian.
Two of them are joined by one relation, which sets the meridian of the second equal to a word `c` that becomes trivial
when the first group is killed. -/
inductive Dominoes : ∀ (G : Type) [Group G], G → Prop
  | block (n : ℕ) : Dominoes (BlockGroup n) (BlockGroup.μ n)
  | join {G₁ G₂ G : Type} [Group G₁] [Group G₂] [Group G] {μ₁ : G₁} {μ₂ : G₂} {c : G₁ ∗ G₂} {f : G₁ ∗ G₂ →* G} :
    Dominoes G₁ μ₁ → Dominoes G₂ μ₂ → Coprod.snd c = 1 → IsQuotientBy f {inr μ₂ * c⁻¹} →
    Dominoes G (f (inl μ₁))

/-- The family `u` tests the word problem: `u w` is trivial if `w = 1`, and otherwise it and `μ` generate a free
group. -/
structure IsTest {n : ℕ} (relators : List (Word n)) (μ : G) (u : Word n → G) : Prop where
  computable : IsComputableWord u
  mem_commutator : ∀ w, u w ∈ commutator G
  trivial : ∀ w ∈ wordProblem relators, u w = 1
  free : ∀ w ∉ wordProblem relators, FreePair (u w) μ

end FourSphere
