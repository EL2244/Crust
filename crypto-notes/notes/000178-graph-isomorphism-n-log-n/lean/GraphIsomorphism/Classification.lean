import GraphIsomorphism.Definitions

/-!
# Three consequences of the classification of finite simple groups

These published results are the only facts that are assumed. They are about finite groups, and say nothing about
algorithms. The third is needed only for the bounds `n ^ O(log d)`.

Mathlib's `IsPreprimitive` says that an action is transitive and has only trivial blocks, and `Set.powersetCard X j` is
the set of the `j`-element subsets of `X`.
-/

namespace GraphIsomorphism

open Equiv MulAction

/-- The inner automorphisms of a group form a normal subgroup of its automorphism group. -/
instance normal_inner (T : Type) [Group T] : (MulAut.conj : T →* MulAut T).range.Normal :=
  ⟨by rintro _ ⟨t, rfl⟩ φ; exact ⟨φ t, by ext; simp⟩⟩

/-- **Schreier's conjecture**, a theorem since the classification (Dixon and Mortimer, *Permutation Groups*, Appendix A;
quoted in the paper as Theorem 5.3). The outer automorphism group of a finite nonabelian simple group is solvable. -/
def Schreier : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], ¬IsMulCommutative T →
    Group.IsSolvable (MulAut T ⧸ (MulAut.conj : T →* MulAut T).range)

variable {Ω : Type}

/-- Let `φ` name the points by `r`-tuples of `j`-element subsets of a `k`-element set. Then `g` acts as the element of
`S_k ≀ S_r` that applies `σ i` to coordinate `i` and moves that coordinate to position `π i`. -/
def ActsAs {k j r : ℕ} (φ : Ω ≃ (Fin r → Set.powersetCard (Fin k) j)) (g : Perm Ω)
    (σ : Fin r → Perm (Fin k)) (π : Perm (Fin r)) : Prop :=
  ∀ ω i, φ (g ω) (π i) = σ i • φ ω i

/-- A Cameron group with parameters `(k, j, r)` (Definition 5.4 of the paper): under a naming of the points as above,
`A_k^r ≤ P ≤ S_k ≀ S_r`. -/
def IsCameron (k j r : ℕ) (P : Subgroup (Perm Ω)) : Prop :=
  1 ≤ r ∧ 1 ≤ j ∧ 2 * j ≤ k ∧ ∃ φ : Ω ≃ (Fin r → Set.powersetCard (Fin k) j),
    (∀ g ∈ P, ∃ σ π, ActsAs φ g σ π) ∧ ∀ σ, (∀ i, σ i ∈ alternatingGroup (Fin k)) → ∃ g ∈ P, ActsAs φ g σ 1

/-- **Cameron's theorem.** A primitive group of degree `m ≥ 2` is a Cameron group or has order `m ^ O(log m)`. This is
Theorem 1.1 of Maróti, *On the orders of primitive groups* (quoted in the paper as Theorem 5.5), with an unspecified
constant in place of the explicit bound and the four Mathieu groups. -/
def Cameron : Prop :=
  ∃ c : ℕ, ∀ (Ω : Type) [Finite Ω] [Nontrivial Ω] (P : Subgroup (Perm Ω)), IsPreprimitive P Ω →
    (∃ k j r, IsCameron k j r P) ∨ Nat.card P ≤ Nat.card Ω ^ (c * Nat.log 2 (Nat.card Ω))

/-- **The bounds of Grohe, Neuen and Schweitzer.** A primitive group of degree `m ≥ 2` in `Γ_d` is a Cameron group or
has order `m ^ O(log d)`. They prove this for one O'Nan–Scott type at a time, in Section 3 of *A faster isomorphism test
for graphs of small degree*. The single statement that collects their cases is Theorem 13.1 of the paper. -/
def GroheNeuenSchweitzer : Prop :=
  ∃ c : ℕ, ∀ d, 2 ≤ d → ∀ (Ω : Type) [Finite Ω] [Nontrivial Ω] (P : Subgroup (Perm Ω)), IsPreprimitive P Ω →
    InGamma d P → (∃ k j r, IsCameron k j r P) ∨ Nat.card P ≤ Nat.card Ω ^ (c * Nat.log 2 d)

end GraphIsomorphism
