import EquivalenceEncryption.Rigidity.Modules.Decomposition

/-! # The Weyr characteristic (Section 10.1)

The entry of the Weyr characteristic `μ` at the index `(λ, j)` is the number of Jordan blocks with the eigenvalue `λ` and a size
above `j`. (The paper counts `j` from 1.) We do not extend the field. An eigenvalue is named by its minimal polynomial `π` and a
number below `deg π`. Over a finite field, `π` has that many distinct roots. They all have the same Jordan blocks, so they take
equal shares of the kernel of `π(A)ʲ`. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Finset
open scoped Classical
variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  {A : V →ₗ[F] V} {B : U →ₗ[F] U} {π ρ : F[X]}

/-- The index `(π, j, i)` stands for root number `i` of `π`, and sizes above `j`. -/
abbrev Index (F : Type) [Field F] : Type := F[X] × ℕ × ℕ

/-- The number of Jordan blocks that an index counts. -/
def jordanCount (A : V →ₗ[F] V) : Index F → ℕ
  | (π, j, i) => if MonicIrreducible π ∧ i < π.natDegree then (nullity A (π ^ (j + 1)) - nullity A (π ^ j)) / π.natDegree else 0

/-- The indices at which the Weyr characteristic of `F[X] / (π ^ a)` is 1. -/
def block (π : F[X]) (a : ℕ) : Finset (Index F) := {π} ×ˢ range a ×ˢ range π.natDegree

theorem mem_block {a j i : ℕ} : (ρ, j, i) ∈ block π a ↔ π = ρ ∧ j < a ∧ i < ρ.natDegree := by
  simp only [block, mem_product, mem_singleton, mem_range]
  exact ⟨fun ⟨same, h⟩ => ⟨same.symm, same ▸ h⟩, fun ⟨same, h⟩ => ⟨same.symm, same ▸ h⟩⟩

theorem card_block (π : F[X]) (a : ℕ) : #(block π a) = a * π.natDegree := by simp [block]

/-- The indices of one summand. -/
abbrev Decomposition.indices (D : Decomposition A) (i : D.Summand) : Finset (Index F) := block (D.prime i) (D.exponent i)

variable [FiniteDimensional F V]

/-- The count is additive over the summands. -/
theorem Decomposition.jordanCount_eq (D : Decomposition A) (ν : Index F) :
    jordanCount A ν = ∑ i, if ν ∈ D.indices i then 1 else 0 := by
  obtain ⟨π, j, k⟩ := ν
  simp only [jordanCount, mem_block]
  split_ifs with valid
  · rw [D.nullity_eq valid.1, D.nullity_eq valid.1, ← Nat.sub_mul, Nat.mul_div_cancel _ valid.1.natDegree_pos]
    refine Nat.sub_eq_of_eq_add ((sum_congr rfl fun i _ => ?_).trans sum_add_distrib)
    by_cases same : D.prime i = π
    · simp only [same, valid.2, true_and, and_true, ite_true]
      split_ifs <;> omega
    · simp [same]
  · refine (sum_eq_zero fun i _ => ite_eq_right ?_).symm
    rintro ⟨rfl, -, lt⟩
    exact valid ⟨D.irreducible i, lt⟩

theorem finite_support_jordanCount (A : V →ₗ[F] V) : (Function.support (jordanCount A)).Finite := by
  obtain ⟨D⟩ := nonempty_decomposition A
  exact (univ.biUnion D.indices).finite_toSet.subset fun ν h => by simpa [D.jordanCount_eq] using h

/-- **The Weyr characteristic `μ(V)`.** It determines the module up to isomorphism, so it names a conjugacy class. -/
def weyr (A : V →ₗ[F] V) : Index F →₀ ℕ := .ofSupportFinite (jordanCount A) (finite_support_jordanCount A)

namespace Decomposition
variable (D : Decomposition A) {Z : Finset (Index F)}

theorem weyr_eq (ν : Index F) : weyr A ν = ∑ i, if ν ∈ D.indices i then 1 else 0 := D.jordanCount_eq ν

theorem sum_weyr_mul (Z : Finset (Index F)) (f : Index F → ℕ) : ∑ ν ∈ Z, weyr A ν * f ν = ∑ i, ∑ ν ∈ Z ∩ D.indices i, f ν := by
  simp only [D.weyr_eq, sum_mul, ite_mul, one_mul, zero_mul]
  exact sum_comm.trans (sum_congr rfl fun i _ => sum_ite_mem ..)

theorem sum_weyr (Z : Finset (Index F)) : ∑ ν ∈ Z, weyr A ν = ∑ i, #(Z ∩ D.indices i) := by
  simpa using D.sum_weyr_mul Z fun _ => 1

theorem inter_indices (all : (weyr A).support ⊆ Z) (i : D.Summand) : Z ∩ D.indices i = D.indices i :=
  inter_eq_right.2 fun ν h => all (Finsupp.mem_support_iff.2 (by simpa [D.weyr_eq] using ⟨i, h⟩))

end Decomposition

variable {Z : Finset (Index F)}

/-- The entries add up to the dimension. -/
theorem sum_weyr (all : (weyr A).support ⊆ Z) : ∑ ν ∈ Z, weyr A ν = finrank F V := by
  obtain ⟨D⟩ := nonempty_decomposition A
  simp only [D.sum_weyr, D.finrank_eq, D.inter_indices all, card_block]

theorem sum_weyr_block (A : V →ₗ[F] V) (hπ : MonicIrreducible π) (a : ℕ) : ∑ ν ∈ block π a, weyr A ν = nullity A (π ^ a) := by
  obtain ⟨D⟩ := nonempty_decomposition A
  rw [D.sum_weyr, D.nullity_eq hπ, sum_mul]
  refine sum_congr rfl fun i _ => Eq.trans (congrArg card ?_) (card_block π _)
  ext ⟨ρ, j, k⟩
  simp only [mem_inter, mem_block]
  grind

/-- The first entry for an eigenvalue is the dimension of its eigenspace. -/
theorem weyr_first_mul_natDegree (A : V →ₗ[F] V) (hπ : MonicIrreducible π) : weyr A (π, 0, 0) * π.natDegree = nullity A π := by
  obtain ⟨D⟩ := nonempty_decomposition A
  have kernel := D.nullity_eq hπ 1
  rw [pow_one] at kernel
  rw [kernel, D.weyr_eq]
  refine congrArg (· * _) (sum_congr rfl fun i _ => ?_)
  simp only [mem_block, hπ.natDegree_pos, and_true, ite_and]
  split_ifs <;> omega

theorem weyr_linear (A : V →ₗ[F] V) (c : F) : weyr A (X - C c, 0, 0) = nullity A (X - C c) := by
  simpa using weyr_first_mul_natDegree A (monicIrreducible_linear c)

/-- No entry is above the first entry for its eigenvalue. -/
theorem exists_le_weyr_first (A : V →ₗ[F] V) (ν : Index F) : ∃ π, MonicIrreducible π ∧ weyr A ν ≤ weyr A (π, 0, 0) := by
  obtain ⟨D⟩ := nonempty_decomposition A
  obtain ⟨π, j, k⟩ := ν
  by_cases hπ : MonicIrreducible π
  · refine ⟨π, hπ, ?_⟩
    simp only [D.weyr_eq, mem_block]
    exact sum_le_sum fun i _ => by grind
  · exact ⟨_, monicIrreducible_linear 0, (ite_eq_right fun h => hπ h.1 : weyr A (π, j, k) = 0).trans_le (Nat.zero_le _)⟩

variable [FiniteDimensional F U]

theorem weyr_congr (same : ∀ f, nullity A f = nullity B f) : weyr A = weyr B :=
  Finsupp.ext fun ⟨π, j, i⟩ => show jordanCount A (π, j, i) = jordanCount B (π, j, i) by simp only [jordanCount, same]

/-- **Equation (10.1):** `dim Hom(V₁, V₂) = μ(V₁) · μ(V₂)`. -/
theorem homDim_eq_sum (all : (weyr A).support ⊆ Z) (B : U →ₗ[F] U) : homDim A B = ∑ ν ∈ Z, weyr A ν * weyr B ν := by
  obtain ⟨D⟩ := nonempty_decomposition A
  simp only [D.homDim_eq, D.sum_weyr_mul, D.inter_indices all, sum_weyr_block B (D.irreducible _)]

theorem homDim_comm (A : V →ₗ[F] V) (B : U →ₗ[F] U) : homDim A B = homDim B A := by
  rw [homDim_eq_sum (subset_union_left (s₂ := (weyr B).support)), homDim_eq_sum (subset_union_right (s₁ := (weyr A).support))]
  exact sum_congr rfl fun _ _ => mul_comm ..

end EquivalenceEncryption.Rigidity
