import GraphIsomorphism.Classification
import Shared.Algebra.Groups.Alternating
import Shared.Complexity.PermGroups.Orbits

/-!
# The group theory in which the algorithm is described

Sections and thickness (Section 5.1), the count `λ` of copies of `A₅` (Definition 6.1), the measure of progress `Λ`, and
giant representations (Definition 7.1). One ambient group acts on all the sets that occur, and the groups of the paper
are its subgroups. A representation is then just an invariant set.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv MulAction PermGroups Pointwise

/-- `T` is a quotient of a subgroup of `G`. -/
def IsSection (T G : Type) [Group T] [Group G] : Prop := ∃ (H : Subgroup G) (ψ : H →* T), Function.Surjective ψ

/-- The largest `k ≥ 5` such that `A_k` is a section of `G`, or 4 if there is none. -/
def thickness (G : Type) [Group G] : ℕ := sSup {k | k ≤ 4 ∨ IsSection (alternatingGroup (Fin k)) G}

/-- What Luks's recursion needs to know about the permutation groups of degree `m ≤ n` that are sections of `G`. It
holds with `d = n` for every group, and with the given `d` for the groups in `Γ_d`. -/
structure Tame (c d n : ℕ) (G : Type) [Group G] : Prop where
  /-- Their order is `d ^ O(m)`. -/
  order : ∀ (Y : Type) [Finite Y] (P : Subgroup (Perm Y)), IsSection P G → Nat.card Y ≤ n →
    Nat.card P ≤ d ^ (c * (Nat.card Y - 1))
  /-- If primitive, they have order `d ^ O(log m)` or are Cameron groups with `8 ≤ k ≤ d`. -/
  primitive : ∀ (Y : Type) [Finite Y] (P : Subgroup (Perm Y)), IsSection P G → Nat.card Y ≤ n → IsPreprimitive P Y →
    Nat.card P ≤ d ^ (c * Nat.log 2 (Nat.card Y)) ∨ ∃ k j r, 8 ≤ k ∧ k ≤ d ∧ IsCameron k j r P

variable {A X : Type} [Group A] [MulAction A X]

/-- `H / N ≅ A₅`, and the pair is transitive at `p` (Definition 6.1): the stabilizer of `p` maps onto `A₅`, and the
kernel of `H` on the orbit of `p` lies in `N`. -/
def TransitivePair (p : X) (H N : Subgroup A) : Prop :=
  ∃ ψ : H →* alternatingGroup (Fin 5), N = ψ.ker.map H.subtype ∧ (∀ t, ∃ h : H, h.1 • p = p ∧ ψ h = t) ∧
    ∀ h : H, (∀ g ∈ H, h.1 • g • p = g • p) → ψ h = 1

/-- There is a chain `G ≥ H₁ ≥ N₁ ≥ ⋯ ≥ H_r ≥ N_r` of `r` such pairs. -/
def HasChain (p : X) : ℕ → Subgroup A → Prop
  | 0, _ => True
  | r + 1, G => ∃ H ≤ G, ∃ N, TransitivePair p H N ∧ HasChain p r N

/-- `λ(G, p)`: how many copies of `A₅` the orbit of `p` can lose without being split by the loss. -/
def copies (G : Subgroup A) (p : X) : ℕ := sSup {r | HasChain p r G}

/-- The measure of progress `Λ = log |O| + λ`, where `O` is the orbit of `p`. -/
def height [Fintype X] (G : Subgroup A) (p : X) : ℕ := Nat.log 2 (orb G p).card + copies G p

/-- The unit in which the price of an instance with group `G` and window `W` is measured. Each point of the window
contributes `D ^ Λ`. -/
def weight [Fintype X] (D : ℕ) (G : Subgroup A) (W : Finset X) : ℕ := ∑ p ∈ W, D ^ height G p

variable [DecidableEq X]

/-- The set `Γ`, which is the union of its parts. -/
def ground (parts : Finset (Finset X)) : Finset X := parts.biUnion fun Δ => Δ

section
variable {parts : Finset (Finset X)} {Δ : Finset X} {z : X} {G : Subgroup A}

theorem mem_ground : z ∈ ground parts ↔ ∃ Δ ∈ parts, z ∈ Δ := Finset.mem_biUnion

theorem subset_ground (h : Δ ∈ parts) : Δ ⊆ ground parts := fun _ hz => mem_ground.2 ⟨Δ, h, hz⟩

theorem invariant_ground (h : Invariant G parts) : Invariant G (ground parts) := fun g hg _ hz =>
  let ⟨Δ, hΔ, hz⟩ := mem_ground.1 hz
  mem_ground.2 ⟨g • Δ, h g hg Δ hΔ, (Finset.smul_mem_smul_finset_iff g).2 hz⟩

end

/-- A giant representation (Definition 7.1): `G` permutes disjoint parts of at least eight points, and induces on their
union the product of their alternating groups, or more. -/
structure IsGiantOn (G : Subgroup A) (parts : Finset (Finset X)) : Prop where
  disjoint : ∀ Δ ∈ parts, ∀ Δ' ∈ parts, ∀ a ∈ Δ, a ∈ Δ' → Δ = Δ'
  eight_le : ∀ Δ ∈ parts, 8 ≤ Δ.card
  invariant : Invariant G parts
  threeCycle : ∀ Δ ∈ parts, ∀ a ∈ Δ, ∀ b ∈ Δ, ∀ c ∈ Δ, a ≠ b → a ≠ c → b ≠ c →
    ∃ g ∈ G, ∀ z ∈ ground parts, g • z = Perm.threeCycle a b c z

/-- The relation is not invariant under the alternating group of some part. -/
def Asymmetric (parts : Finset (Finset X)) (R : Finset (List X)) : Prop :=
  ∃ Δ ∈ parts, ∃ a ∈ Δ, ∃ b ∈ Δ, ∃ c ∈ Δ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ u ∈ R, u.map (Perm.threeCycle a b c) ∉ R

end GraphIsomorphism
