import Superlinear.Networks.Subgroup

/-! # Indexing the fibers (Step 2 of Proposition 11.2)

Over a subgroup each node has many copies `H`. We share them out evenly among the wire ends of the node, so that almost
every copy *belongs* to one wire end.

The copies that belong to a wire end come in twos, with the indices `(j, false)` and `(j, true)`. In this way a wire can
be paired with another copy of itself, and we need neither the paper's order on the wire ends nor its diagonal wires. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network
variable {G H Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [Bits Δ]

/-- Each wire end at the node `u` gets twice this number of copies. -/
def Network.share (N : Network G Δ) (H : Type) [Fintype H] (u : N.Node) : ℕ := Fintype.card H / (2 * (N.ends u).card)

theorem Network.share_le (N : Network G Δ) (H : Type) [Fintype H] (u : N.Node) :
    N.share H u * 2 * (N.ends u).card ≤ Fintype.card H :=
  (Nat.mul_assoc ..).trans_le (Nat.div_mul_le_self _ _)

/-- A way to share out the copies `H` of every node among its wire ends. -/
structure Indexing (N : Network G Δ) (H : Type) [Fintype H] where
  /-- Among the copies that belong to a wire end, the one with the given index. -/
  copy : N.Wire × Bool → ℕ × Bool → H
  /-- No copy of a node is given away twice. -/
  distinct : ∀ i i' x x', N.node i = N.node i' → x.1 < N.share H (N.node i) → x'.1 < N.share H (N.node i') →
    copy i x = copy i' x' → i = i' ∧ x = x'

namespace Indexing
variable {N : Network G Δ}

theorem nonempty (N : Network G Δ) (H : Type) [Fintype H] [Nonempty H] : Nonempty (Indexing N H) := by
  have atOneNode (u : N.Node) : ∃ copy : N.Wire × Bool → ℕ × Bool → H, ∀ i i' x x', i ∈ N.ends u ∧ x.1 < N.share H u →
      i' ∈ N.ends u ∧ x'.1 < N.share H u → copy i x = copy i' x' → i = i' ∧ x = x' := by
    obtain ⟨copy⟩ : Nonempty (N.ends u × Fin (N.share H u) × Bool ↪ H) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      lengths
      rw [Fintype.card_coe, Nat.mul_comm]
      exact N.share_le H u
    refine ⟨fun i x => if valid : i ∈ N.ends u ∧ x.1 < N.share H u then copy (⟨i, valid.1⟩, ⟨x.1, valid.2⟩, x.2)
      else Classical.arbitrary H, fun i i' x x' valid valid' same => ?_⟩
    simp only [dite_eq_left valid, dite_eq_left valid'] at same
    simpa [Prod.ext_iff] using copy.injective same
  choose copy distinct using atOneNode
  refine ⟨fun i => copy (N.node i) i, fun i i' x x' sameNode valid valid' same => ?_⟩
  rw [sameNode] at valid same
  exact distinct (N.node i') i i' x x' ⟨mem_ends.2 sameNode, valid⟩ ⟨mem_ends.2 rfl, valid'⟩ same

variable (I : Indexing N H) {i i' : N.Wire × Bool} {f : H}

/-- The copies that belong to the wire end `i`. -/
def copiesOf (i : N.Wire × Bool) : Finset H := (range (N.share H (N.node i)) ×ˢ univ).image (I.copy i)

theorem mem_copiesOf : f ∈ I.copiesOf i ↔ ∃ x : ℕ × Bool, x.1 < N.share H (N.node i) ∧ I.copy i x = f := by
  simp only [copiesOf, mem_image, mem_product, mem_range, mem_univ, and_true]

theorem card_copiesOf (i : N.Wire × Bool) : (I.copiesOf i).card = N.share H (N.node i) * 2 := by
  refine (card_image_of_injOn fun x valid x' valid' same => ?_).trans (by simp)
  exact (I.distinct i i x x' rfl (mem_range.1 (mem_product.1 valid).1) (mem_range.1 (mem_product.1 valid').1) same).2

/-- A copy of a node belongs to at most one of its wire ends. -/
theorem owner_unique (sameNode : N.node i = N.node i') (belongs : f ∈ I.copiesOf i) (belongs' : f ∈ I.copiesOf i') :
    i = i' := by
  obtain ⟨x, valid, rfl⟩ := I.mem_copiesOf.1 belongs
  obtain ⟨x', valid', same⟩ := I.mem_copiesOf.1 belongs'
  exact (I.distinct i i' x x' sameNode valid valid' same.symm).1

/-- The copies of the node `u` that belong to no wire end. -/
def leftOver (u : N.Node) : Finset H := ((N.ends u).biUnion I.copiesOf)ᶜ

/-- At a node with a wire, only the remainder of a division is left over. -/
theorem card_leftOver {D : ℕ} (degree : N.DegreeAtMost D) (i : N.Wire × Bool) :
    (I.leftOver (N.node i)).card ≤ 2 * D := by
  have hasEnd : 0 < (N.ends (N.node i)).card := card_pos.2 ⟨i, mem_ends.2 rfl⟩
  generalize N.node i = u at hasEnd
  have given : ((N.ends u).biUnion I.copiesOf).card = (N.ends u).card * (N.share H u * 2) := by
    rw [card_biUnion, sum_congr rfl fun j here => by rw [card_copiesOf, mem_ends.1 here], sum_const, smul_eq_mul]
    refine fun j here j' here' different => disjoint_left.2 fun f belongs belongs' => different ?_
    exact I.owner_unique ((mem_ends.1 here).trans (mem_ends.1 here').symm) belongs belongs'
  rw [leftOver, card_compl, given, Nat.sub_le_iff_le_add, share]
  linarith [Nat.lt_mul_div_succ (Fintype.card H) (Nat.mul_pos two_pos hasEnd), degree u]

end Indexing
end Superlinear
