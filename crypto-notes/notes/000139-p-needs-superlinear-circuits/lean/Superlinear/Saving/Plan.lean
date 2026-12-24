import Superlinear.Saving.Pairing
import Superlinear.Saving.Indexing

/-! # Crossing pairs and their two merges (Step 3 of Proposition 11.2)

Fix a set `S` of nodes, later those with a color from a given set, and take two wires that leave `S` at the same node.
Over the subgroup, each of them starts at every copy of this node. The first wire at a copy that belongs to the second,
and the second wire at the corresponding copy that belongs to the first, form a *crossing pair*.

The inward merge puts all copies of a node together, and with them the near ends of the pair. The outward merge instead
sends each copy along the wire to which it belongs, where it meets the far end of the other wire of the pair. The far
ends are outside `S`, so they do not move away. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network
variable {G H K Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [Bits Δ]

/-- What is needed to rewrite a network: pairs of wires, and both an inward and an outward merge of all these pairs at
once. The hosts are `U`, and each has at most `b` guests and `b` wire ends. -/
structure Plan (N : Network K Δ) (A : Translations K Δ) (U : Type) [Fintype U] [DecidableEq U] (b : ℕ) : Type 1 where
  pairing : Pairing N.Wire
  host : Merging → N.Node → U
  lag : Merging → N.Node → K
  merged : ∀ o, Pairing.Merged (N.merge A (host o) (lag o)) pairing o
  guests : ∀ o v, #{u | host o u = v} ≤ b
  degree : ∀ o, (N.merge A (host o) (lag o)).DegreeAtMost b

/-- The other end of the same wire. -/
abbrev oppositeEnd {W : Type} (i : W × Bool) : W × Bool := (i.1, !i.2)

namespace Network
variable (N : Network G Δ) (A : Translations G Δ) (φ : H × K ≃+ G) (S : N.Node → Bool)

/-- The wire leaves the set `S` through its end `i`. -/
abbrev Outgoing (i : N.Wire × Bool) : Prop := S (N.node i) = true ∧ S (N.node (oppositeEnd i)) = false

variable {N S} in
/-- A wire has at most one outgoing end, and this is how to find it. -/
theorem Outgoing.side : ∀ {i : N.Wire × Bool}, N.Outgoing S i → S (N.node (i.1, true)) = i.2
  | (_, false), outgoing => outgoing.2
  | (_, true), outgoing => outgoing.1

/-- The paper's `N₂`: the network over the subgroup. Every outgoing wire is turned so that it begins in `S`, and then
its copy `f` begins at the copy `f` of its node. -/
abbrev spread : Network K Δ := (N.orient A fun e => S (N.node (e, true))).restrict A φ

theorem card_ends_spread (u : N.Node × H) : ((N.spread A φ S).ends u).card ≤ (N.ends u.1).card := by
  have copies := (N.orient A fun e => S (N.node (e, true))).card_ends_restrict A φ u
  have turned := N.card_ends_orient A (fun e => S (N.node (e, true))) u.1
  exact Nat.le_trans copies turned

/-- The fiber to which all copies of a wire lead from its end `i`: a node, and the difference of the sites. -/
def farFiber (i : N.Wire × Bool) : N.Node × K :=
  (N.node (oppositeEnd i), (φ.symm (N.offset (oppositeEnd i) - N.offset i)).2)

variable (H) in
/-- The name of a crossing pair: two outgoing ends at one node, which may be equal, and an index. -/
@[ext] structure CrossingPair : Type where
  /-- The end at which each of the two wires starts. -/
  start : Bool → N.Wire × Bool
  index : ℕ
  outgoing : ∀ k, N.Outgoing S (start k)
  same_node : ∀ k, N.node (start (!k)) = N.node (start k)
  index_lt : ∀ k, index < N.share H (N.node (start k))

instance : Fintype (N.CrossingPair H S) :=
  .ofInjective (fun p => (p.start, Fin.mk p.index ((p.index_lt true).trans_le (Nat.div_le_self _ _))))
    fun _ _ same => CrossingPair.ext (Prod.mk.inj same).1 (Fin.mk.inj (Prod.mk.inj same).2)

end Network

namespace Indexing
variable {N : Network G Δ} (I : Indexing N H) (A : Translations G Δ) (φ : H × K ≃+ G) (S : N.Node → Bool)

/-! ## The pairs -/

/-- A wire of a crossing pair. It starts at a copy that belongs to the other wire. -/
def crossingWire (x : N.CrossingPair H S × Bool) : N.Wire × H :=
  ((x.1.start x.2).1, I.copy (x.1.start (!x.2)) (x.1.index, x.2))

/-- Crossing pairs are disjoint, because a wire determines its outgoing end, and its copy determines the rest. -/
theorem crossingWire_injective : Function.Injective (I.crossingWire S) := by
  rintro ⟨p, k⟩ ⟨p', k'⟩ same
  have wire : (p.start k).1 = (p'.start k').1 := (Prod.mk.inj same).1
  have own : p.start k = p'.start k' := Prod.ext wire (by rw [← (p.outgoing k).side, ← (p'.outgoing k').side, wire])
  obtain ⟨other, sameCopy⟩ := I.distinct (p.start (!k)) (p'.start (!k')) (p.index, k) (p'.index, k')
    (by rw [p.same_node, p'.same_node, own]) (p.index_lt _) (p'.index_lt _) (Prod.mk.inj same).2
  obtain ⟨index, rfl⟩ := Prod.mk.inj sameCopy
  exact Prod.ext (CrossingPair.ext (funext fun b => by cases b <;> cases k <;> assumption) index) rfl

/-- All crossing pairs for the set `S`. -/
abbrev pairing : Pairing (N.spread A φ S).Wire := .ofInjective (I.crossingWire_injective S)

/-! ## The merges -/

/-- The host of a copy of a node, and the difference of their sites. In the outward merge, a copy that belongs to an
outgoing wire goes to the far end of that wire. All other copies stay with their own node. -/
def destination (o : Merging) (x : N.Node × H) : N.Node × K :=
  if moves : ∃ i, o = .outward ∧ N.Outgoing S i ∧ N.node i = x.1 ∧ x.2 ∈ I.copiesOf i then N.farFiber φ moves.choose
  else (x.1, 0)

theorem destination_inward (x : N.Node × H) : I.destination φ S .inward x = (x.1, 0) :=
  dite_eq_right fun ⟨_, outward, _⟩ => Merging.noConfusion outward

theorem destination_outside (o : Merging) {u : N.Node} (outside : S u = false) (f : H) :
    I.destination φ S o (u, f) = (u, 0) := by
  refine dite_eq_right ?_
  rintro ⟨i, -, outgoing, here, -⟩
  exact Bool.noConfusion (outgoing.1.symm.trans ((congrArg S here).trans outside))

theorem destination_outward {i : N.Wire × Bool} {f : H} (outgoing : N.Outgoing S i) (belongs : f ∈ I.copiesOf i) :
    I.destination φ S .outward (N.node i, f) = N.farFiber φ i := by
  have moves : ∃ j, Merging.outward = .outward ∧ N.Outgoing S j ∧ N.node j = N.node i ∧ f ∈ I.copiesOf j :=
    ⟨i, rfl, outgoing, rfl, belongs⟩
  obtain ⟨-, -, sameNode, belongs'⟩ := moves.choose_spec
  exact (dite_eq_left moves).trans (congrArg _ (I.owner_unique sameNode belongs' belongs))

/-- A host gets its own fiber, and through each of its wires the copies that belong to the other end. Here each guest
counts with a `weight` that is at most the degree of its node. -/
theorem sum_guests (o : Merging) (v : N.Node) (weight : N.Node → ℕ)
    (small : ∀ i, weight (N.node i) ≤ (N.ends (N.node i)).card) :
    ∑ x with (I.destination φ S o x).1 = v, weight x.1 ≤ (weight v + (N.ends v).card) * Fintype.card H := by
  let own (x : N.Node × H) := if x.1 = v then weight x.1 else 0
  let sentBy (i : N.Wire × Bool) (x : N.Node × H) :=
    if x.1 = N.node i then if x.2 ∈ I.copiesOf i then weight x.1 else 0 else 0
  have origin (x : N.Node × H) (guest : (I.destination φ S o x).1 = v) :
      weight x.1 ≤ own x + ∑ i ∈ N.ends v, sentBy (oppositeEnd i) x := by
    unfold destination at guest
    split_ifs at guest with moves
    · refine le_trans ?_ ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_ends.2 guest)).trans (Nat.le_add_left _ _))
      simp [sentBy, oppositeEnd, moves.choose_spec.2.2]
    · exact (ite_eq_left guest).ge.trans (Nat.le_add_right _ _)
  have ownTotal : ∑ x, own x = weight v * Fintype.card H := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp [own, Nat.mul_comm]
  have sentTotal (i : N.Wire × Bool) : ∑ x, sentBy i x ≤ Fintype.card H := by
    rw [Fintype.sum_prod_type, sum_comm]
    simpa [sentBy, card_copiesOf] using (Nat.mul_le_mul_left _ (small i)).trans (N.share_le H _)
  calc _ ≤ ∑ x, (own x + ∑ i ∈ N.ends v, sentBy (oppositeEnd i) x) :=
        (sum_le_sum fun x guest => origin x (mem_filter.1 guest).2).trans (sum_le_sum_of_subset (subset_univ _))
    _ ≤ _ := by
        rw [sum_add_distrib, sum_comm, Nat.add_mul]
        exact Nat.add_le_add ownTotal.le (sum_le_card_nsmul _ _ _ fun i _ => sentTotal _)

/-- Where an end of a crossing pair is after a merge: its host, and the offset of the pair from this host. -/
def position (o : Merging) (p : N.CrossingPair H S) (t : Terminal) : N.Node × K :=
  let i := (I.crossingWire S (p, t.1), t.2)
  let host := I.destination φ S o ((N.spread A φ S).node i)
  (host.1, host.2 + (N.spread A φ S).offset i)

/-- The far ends are outside `S`, so they stay with their own fibers. -/
theorem position_far (o : Merging) (p : N.CrossingPair H S) (k : Bool) :
    I.position A φ S o p (farEnd k) = N.farFiber φ (p.start k) := by
  simp [position, crossingWire, farFiber, (p.outgoing k).side, I.destination_outside φ S o (p.outgoing k).2]

/-- A near end stays with its own fiber in the inward merge, and goes to the far fiber of the other wire in the outward
merge. -/
theorem position_near (o : Merging) (p : N.CrossingPair H S) (k : Bool) : I.position A φ S o p (nearEnd k) =
    if o = .inward then (N.node (p.start k), 0) else N.farFiber φ (p.start (!k)) := by
  have here : I.position A φ S o p (nearEnd k) =
      I.destination φ S o (N.node (p.start k), I.copy (p.start (!k)) (p.index, k)) := by
    simp [position, crossingWire, (p.outgoing k).side]
  rw [here]
  cases o
  · exact I.destination_inward φ S _
  · rw [← p.same_node]
    exact I.destination_outward φ S (p.outgoing _) (I.mem_copiesOf.2 ⟨(p.index, k), p.index_lt _, rfl⟩)

/-- So both merges do what their names say. -/
theorem position_together (o : Merging) (p : N.CrossingPair H S) :
    ∀ s t, o.Together s t → I.position A φ S o p s = I.position A φ S o p t := by
  have same : N.node (p.start true) = N.node (p.start false) := p.same_node false
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> cases o <;> simp [Merging.Together, position_near, position_far, same]

/-- **Step 3.** The crossing pairs for the set `S`, with their two merges. The hosts are the fibers. -/
def plan {D b : ℕ} (D_pos : 0 < D) (degree : N.DegreeAtMost D) (room : 2 * D * Fintype.card H ≤ b) :
    Plan (N.spread A φ S) (A.restrict (remaining φ)) N.Node b where
  pairing := I.pairing A φ S
  host o x := (I.destination φ S o x).1
  lag o x := (I.destination φ S o x).2
  merged o p s t together := by exact Prod.mk.inj (I.position_together A φ S o p s t together)
  guests o v := by
    have count := I.sum_guests φ S o v (fun _ => 1) fun i => card_pos.2 ⟨i, mem_ends.2 rfl⟩
    rw [← card_eq_sum_ones] at count
    exact count.trans (le_trans (Nat.mul_le_mul_right _ (by linarith [degree v])) room)
  degree o v := by
    have count := I.sum_guests φ S o v (fun u => (N.ends u).card) fun _ => le_rfl
    have fewer := sum_le_sum (s := {x | (I.destination φ S o x).1 = v}) fun u _ => N.card_ends_spread A φ S u
    rw [card_ends_merge]
    exact (fewer.trans count).trans (le_trans (Nat.mul_le_mul_right _ (by linarith [degree v])) room)

end Indexing
end Superlinear
