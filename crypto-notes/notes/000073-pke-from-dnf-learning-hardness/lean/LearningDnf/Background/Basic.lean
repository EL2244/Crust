import Foundations.Bits.Strings
import Foundations.Math.Growth
import Foundations.Prob.Hiding
import ThreeXors.Definitions.GeneralTheorem

/-! # The working vocabulary

The proofs use the library Foundations, in the namespace `Pke`, as does the scheme of *Three XORs*. There `V n` is the space of
strings of n bits, `law X` is the distribution of a function X of uniform coins, and `μ ≈[s, ε] ν` says that circuits of size s
tell μ from ν with advantage at most ε. -/

noncomputable section
namespace LearningDnf
open Pke Filter

/-- A finite sample space with equally likely outcomes. -/
structure Coins : Type 1 where
  of ::
  carrier : Type
  [finite : Finite carrier]
  [nonempty : Nonempty carrier]

instance : CoeSort Coins Type := ⟨Coins.carrier⟩
attribute [instance] Coins.finite Coins.nonempty

/-- The random string Y looks uniform to circuits of size s that are also shown X. -/
def PseudorandomGiven {Ω α β : Type} [Finite Ω] [Nonempty Ω] [Bits α] [Bits β] [Finite β] [Nonempty β]
    (s : ℕ) (ε : ℝ) (X : Ω → α) (Y : Ω → β) : Prop :=
  (law fun ω => (X ω, Y ω)) ≈[s, ε] law fun p : Ω × β => (X p.1, p.2)

/-- The paper's Hint(γ): for all large u, the hint problem with 2^u secret bits is hard at level u^γ. -/
def Hint (γ : ℝ) : Prop := ∀ᶠ u : ℕ in atTop, Generic.HintIsHard u ⌊(u : ℝ) ^ γ⌋₊

end LearningDnf
