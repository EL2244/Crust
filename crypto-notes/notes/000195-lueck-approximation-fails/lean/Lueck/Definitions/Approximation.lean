import Mathlib

/-!
# Normalized nullities and residual chains

These are the notions of Section 1. The main theorem mentions no others.
-/

noncomputable section

open Filter Topology

namespace Lueck

variable {k Γ I J : Type*} [Field k] [Group Γ] [Fintype J]

section

variable (M : Matrix I J (MonoidAlgebra k Γ)) (N : Subgroup Γ) [N.Normal]

/-- The group acts on the functions `Γ ⧸ N → k` by `(γ f) g = f (g * γ)`. Through this action a matrix over the group
algebra defines a linear map from `J`-tuples to `I`-tuples of such functions. -/
def inducedMap : (J → Γ ⧸ N → k) →ₗ[k] (I → Γ ⧸ N → k) where
  toFun f i g := ∑ j, (M i j).coeff.sum fun (γ : Γ) c => c * f j (g * γ)
  map_add' f f' := by ext; simp [Finsupp.sum, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by ext; simp [Finsupp.sum, Finset.mul_sum, mul_left_comm]

/-- The dimension of the kernel of `M` at `N`. It is used only where `N` has finite index. -/
def nullity : ℕ := Module.finrank k (LinearMap.ker (inducedMap M N))

/-- The nullity divided by the index: the number of independent solutions per sheet. -/
def normalizedNullity : ℝ := (nullity M N : ℝ) / N.index

end

variable (Γ) in
/-- A descending sequence of normal subgroups of finite index with trivial intersection. -/
structure ResidualChain where
  term : ℕ → Subgroup Γ
  normal : ∀ n, (term n).Normal
  finiteIndex : ∀ n, (term n).FiniteIndex
  antitone : Antitone term
  iInf_eq_bot : ⨅ n, term n = ⊥

attribute [instance] ResidualChain.normal ResidualChain.finiteIndex

/-- The normalized nullities of `M` converge to `L` along the chain `c`. -/
def HasLimit (M : Matrix I J (MonoidAlgebra k Γ)) (c : ResidualChain Γ) (L : ℝ) : Prop :=
  Tendsto (fun n => normalizedNullity M (c.term n)) atTop (𝓝 L)

/-- The index of `N` is a power of `p`. -/
def HasPowerIndex (p : ℕ) (N : Subgroup Γ) : Prop := ∃ e, N.index = p ^ e

/-- All the indices in the chain are powers of `p`. -/
def ResidualChain.IsPChain (p : ℕ) (c : ResidualChain Γ) : Prop := ∀ n, HasPowerIndex p (c.term n)

/-- The indices are powers of `p`, and the chain eventually enters every normal subgroup whose index is a power of
`p`. -/
def ResidualChain.IsCofinal (p : ℕ) (c : ResidualChain Γ) : Prop :=
  c.IsPChain p ∧ ∀ N : Subgroup Γ, N.Normal → HasPowerIndex p N → ∃ n, c.term n ≤ N

variable (k) in
/-- Part (b) of the Lück approximation conjecture over `k` (Conjecture 1.1): the limit does not depend on the chain. -/
def LimitIndependentOfChain : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.FG Γ] (a b : ℕ) (M : Matrix (Fin a) (Fin b) (MonoidAlgebra k Γ))
    (c c' : ResidualChain Γ) (L L' : ℝ), HasLimit M c L → HasLimit M c' L' → L = L'

variable (k) in
/-- The further prediction that the limit is an integer. It is made for all torsion-free groups. We ask it only of free
groups, which makes its refutation stronger. -/
def LimitIsInteger : Prop :=
  ∀ (r a b : ℕ) (M : Matrix (Fin a) (Fin b) (MonoidAlgebra k (FreeGroup (Fin r))))
    (c : ResidualChain (FreeGroup (Fin r))) (L : ℝ), HasLimit M c L → ∃ n : ℤ, L = n

end Lueck
