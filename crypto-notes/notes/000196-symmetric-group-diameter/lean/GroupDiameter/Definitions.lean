import Shared.Probability.Definitions

/-!
# Definitions

The symmetric group on `n` points is `Perm (Fin n)`, and a probability measure on it is a `Law (Perm (Fin n))`.
Logarithms are natural.
-/

noncomputable section

open Equiv Real

namespace GroupDiameter

/-! ## Words and random walks in a group -/

section
variable {G : Type*} [Group G]

open scoped Pointwise in
/-- `g` is a product of at most `d` elements of `S`. Here `S ^ k` is the product set `S * ⋯ * S`, so inverses are not
allowed. -/
def IsProductOfAtMost (d : ℝ) (S : Set G) (g : G) : Prop := ∃ k : ℕ, k ≤ d ∧ g ∈ S ^ k

/-- Measures on a group multiply by convolution: `μ₁ * μ₂` is the distribution of `g₁ * g₂`, for independent samples
`g₁` from `μ₁` and `g₂` from `μ₂`. So `μ ^ r` is the distribution of a random walk after `r` steps. -/
scoped instance convolution : Monoid (Law G) where
  mul μ₁ μ₂ := μ₁.bind fun g₁ => μ₂.map fun g₂ => g₁ * g₂
  one := .pure 1
  mul_assoc μ₁ μ₂ μ₃ := show μ₁.bind (fun a => μ₂.bind fun b => μ₃.map fun c => a * b * c) =
    μ₁.bind (fun a => μ₂.bind fun b => μ₃.map fun c => a * (b * c)) by simp only [mul_assoc]
  one_mul μ := show μ.map (1 * ·) = μ by simp only [one_mul]; rfl
  mul_one μ := show μ.map (· * 1) = μ by simp only [mul_one]; rfl

/-- The uniform measure on a subgroup. -/
def unifSubgroup [Finite G] (H : Subgroup G) : Law G := (unif H).map Subtype.val

end

variable {n : ℕ}

/-! ## Mixing a number of points -/

/-- The paper's `Ω_t`: ordered tuples of `t` distinct points out of `n`. A permutation acts on them entry by entry. -/
abbrev Tuple (n t : ℕ) := Fin t ↪ Fin n

/-- The paper's `a_t(μ)` (Definition 1.2): the total, over all tuples `x`, of the collision probability of `g • x`. -/
def collisions (t : ℕ) (μ : Law (Perm (Fin n))) : ℝ :=
  ∑ x : Tuple n t, ∑ y : Tuple n t, (μ.pr fun g => g • x = y) ^ 2

/-- The measure `μ` mixes `t` points (Definition 1.2). -/
structure Mixes (μ : Law (Perm (Fin n))) (t : ℕ) : Prop where
  le : t ≤ n
  collisions_le : collisions t μ ≤ 2

/-- The number `t` is past the threshold, which is condition (1) of the paper. -/
structure PastThreshold (n t : ℕ) : Prop where
  two_le : 2 ≤ t
  le : t ≤ n
  log_sq_le : 10 ^ 6 * log n ^ 2 ≤ t * log t

/-- The paper's `t'`: the number of points that are mixed after a doubling, if `t` were mixed before it. -/
def afterDoubling (n t : ℕ) : ℕ := ⌊t + t * log t / (40 * log n)⌋₊

/-! ## Uniformity on the whole group -/

/-- The sign of a permutation, as a real number. -/
def sgn (g : Perm (Fin n)) : ℝ := (Perm.sign g : ℤ)

/-- Every permutation `g` has probability `(1 + z sgn g ± ε) / n!`, where `z` is the mean of the sign. -/
def UniformUpToSign (ε : ℝ) (μ : Law (Perm (Fin n))) : Prop :=
  ∀ g, |n.factorial * μ.mass g - 1 - μ.ex sgn * sgn g| ≤ ε

/-! ## The affine group -/

/-- The group `AGL(d, 2)` of the invertible affine maps of `F₂^d`, whose vectors `e` identifies with the `n` points. -/
def affineGroup {d : ℕ} (e : Fin n ≃ (Fin d → ZMod 2)) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∃ A : (Fin d → ZMod 2) ≃ᵃ[ZMod 2] (Fin d → ZMod 2), ∀ p, e (g p) = A (e p)}
  one_mem' := ⟨1, fun _ => rfl⟩
  mul_mem' := fun ⟨A, h⟩ ⟨A', h'⟩ => ⟨A * A', by simp [h, h']⟩
  inv_mem' := fun {g} ⟨A, h⟩ => ⟨A.symm, g.surjective.forall.2 (by simp [h])⟩

end GroupDiameter
