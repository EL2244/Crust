import MatchingSDP.Lifting
import MatchingSDP.Matching.Gadget
import MatchingSDP.Matching.Partners
import MatchingSDP.Matching.Tseitin
import Shared.Algebra.Graphs.Multigraph

/-!
# The Tseitin contradiction inside a matching (Section 5.4)

Each node of the expander becomes a gadget. The keys of all the gadgets determine a perfect matching, with a variable
edge between two gadgets for each edge of the expander, and with one parity edge and many decoys inside each gadget. If
a set of vertices encodes the assignment `z`, then it is odd, and the edges that leave it are exactly the parity edges
of the equations that `z` violates. -/

noncomputable section

namespace MatchingSDP

open Finset ProofSystems

variable {V E C D : Type} {d : ℕ}

/-! ## One node -/

/-- The named vertices of a gadget: the ends of its `d` variable edges, and the two ends of its parity edge. -/
abbrev Named (d : ℕ) := Fin d ⊕ Bool

/-- The paper's `y^u(s)`. The end of a variable edge is in the odd set if the variable is 1. The first end of the parity
edge never is, and the second is if the gadget would otherwise have the wrong parity. -/
def pattern (τ : ZMod 2) (s : Bits d) : Finset (Named d) :=
  Finset.disjSum {i | s i} (if (#{i | s i} : ZMod 2) = τ then ∅ else {true})

theorem pattern_mem (τ : ZMod 2) (s : Bits d) : pattern τ s ∈ patterns (Named d) τ := by
  rw [mem_patterns, pattern, card_disjSum, Nat.cast_add]
  generalize (#{i | s i} : ZMod 2) = parity
  revert τ parity
  decide

variable [Fintype D] [DecidableEq D] [Fintype C]

/-- The decoys do not change the parity. -/
theorem parity_fill {N : Type} [Fintype N] [DecidableEq N] (φ : C ≃ Role N D) (y : Finset N) (b : D → Bool) :
    (∑ c, if fill y b (φ c) then 1 else 0 : ZMod 2) = #y := by
  rw [φ.sum_comp fun role => if fill y b role then (1 : ZMod 2) else 0, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have decoy (e : D) : (∑ c, if fill y b (.inr (e, c)) then 1 else 0 : ZMod 2) = 0 :=
    (Fintype.sum_bool _).trans (CharTwo.add_self_eq_zero _)
  simp only [decoy]
  simp [fill]

variable (C D) in
/-- The gadget of a node with charge `τ`, on the vertices `C` and with the decoys `D`. -/
def matchingGadget [Nonempty (C ≃ Role (Named d) D)] (τ : ZMod 2) : Gadget (C ≃ Role (Named d) D) (C → Bool) d where
  encode φ s := hide φ (pattern τ s)
  reference := hideAnything (Named d) D C τ

/-- **Lemma 5.8.** The paper's `L` is the number of decoys plus one. -/
theorem matchingGadget_hides [Nonempty (C ≃ Role (Named d) D)] (hd : 1 ≤ d) (τ : ZMod 2) :
    (matchingGadget C D τ : Gadget _ _ d).Hides (2 ^ (d + 1)) (2 ^ (d + 2) * (d + 4) ^ 2 / (Fintype.card D + 1)) where
  size F := by simpa [matchingGadget] using ex_hide_sq_le (D := D) (pattern_mem τ (⊥ : Bits d)) F
  change s F := by
    refine (ex_hide_sub_sq_le (by simpa) (pattern_mem τ s) (pattern_mem τ ⊥) F).trans_eq (congrArg (· * _) ?_)
    simp
    ring

/-! ## The whole graph -/

variable [Fintype E] {G : Multigraph V E}

theorem mem_cut_singleton {u : V} {e : E} : e ∈ G.cut {u} ↔ (G.tail e = u ↔ G.head e ≠ u) := by simp

/-- The edges at each node `u` are numbered `edge u 0, …, edge u (d - 1)`. -/
structure Numbering (G : Multigraph V E) (d : ℕ) where
  edge : V → Fin d → E
  injective : ∀ u, (edge u).Injective
  mem_cut : ∀ u e, e ∈ G.cut {u} ↔ ∃ i, edge u i = e

theorem nonempty_numbering (loopless : G.IsLoopless) (regular : G.IsRegularOfDegree d) : Nonempty (Numbering G d) := by
  classical
  have card (u : V) : #(G.cut {u}) = d := by
    rw [← regular u, G.degree_eq, G.card_cut, card_filter, card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by have := loopless e; simp only [mem_singleton]; grind
  let number (u : V) := equivFinOfCardEq (card u)
  exact ⟨fun u i => (number u).symm i, fun u => Subtype.val_injective.comp (number u).symm.injective,
    fun u e => ⟨fun h => ⟨number u ⟨e, h⟩, by simp⟩, fun ⟨i, h⟩ => h ▸ Subtype.prop _⟩⟩

namespace Numbering

variable (N : Numbering G d)

theorem edge_mem (u : V) (i : Fin d) : G.tail (N.edge u i) = u ↔ G.head (N.edge u i) ≠ u :=
  mem_cut_singleton.1 ((N.mem_cut u _).2 ⟨i, rfl⟩)

theorem exists_across (u : V) (i : Fin d) : ∃ q : V × Fin d, q.1 ≠ u ∧ N.edge q.1 q.2 = N.edge u i := by
  have := N.edge_mem u i
  obtain ⟨u', ne, mem⟩ : ∃ u' ≠ u, N.edge u i ∈ G.cut {u'} := by
    simp only [mem_cut_singleton]
    by_cases h : G.tail (N.edge u i) = u
    exacts [⟨G.head (N.edge u i), by grind⟩, ⟨G.tail (N.edge u i), by grind⟩]
  obtain ⟨j, same⟩ := (N.mem_cut u' _).1 mem
  exact ⟨(u', j), ne, same⟩

/-- The node at the other end of edge number `i` of `u`, and the number that the edge has there. -/
def across (u : V) (i : Fin d) : V × Fin d := (N.exists_across u i).choose

theorem across_spec (u : V) (i : Fin d) :
    (N.across u i).1 ≠ u ∧ N.edge (N.across u i).1 (N.across u i).2 = N.edge u i :=
  (N.exists_across u i).choose_spec

theorem ends_edge (u : V) (i : Fin d) : G.ends (N.edge u i) = s(u, (N.across u i).1) := by
  have here := N.edge_mem u i
  have there := N.edge_mem (N.across u i).1 (N.across u i).2
  have := N.across_spec u i
  rw [G.ends_eq_iff]
  grind

theorem across_across (u : V) (i : Fin d) : N.across (N.across u i).1 (N.across u i).2 = (u, i) := by
  have same := (N.across_spec (N.across u i).1 (N.across u i).2).2.trans (N.across_spec u i).2
  have node := N.ends_edge (N.across u i).1 (N.across u i).2
  rw [(N.across_spec u i).2, N.ends_edge, Sym2.eq_swap, Sym2.congr_right] at node
  rw [← node] at same
  exact Prod.ext node.symm (N.injective u same)

/-- The matching in terms of roles. It has variable edges, parity edges and decoy edges. -/
def rolePartner : V × Role (Named d) D → V × Role (Named d) D
  | (u, .inl (.inl i)) => ((N.across u i).1, .inl (.inl (N.across u i).2))
  | (u, .inl (.inr c)) => (u, .inl (.inr !c))
  | (u, .inr (e, c)) => (u, .inr (e, !c))

/-- The paper's matching `M_φ`, for the keys `φ`. -/
def partner (φ : V → C ≃ Role (Named d) D) (a : V × C) : V × C :=
  let b := N.rolePartner (a.1, φ a.1 a.2)
  (b.1, (φ b.1).symm b.2)

omit [Fintype D] [DecidableEq D] in
theorem isPairing_partner {size : ℕ} (φ : V → Fin size ≃ Role (Named d) D) :
    IsPairing (gadgetGraph G size) (N.partner φ) := by
  constructor <;> rintro ⟨u, c⟩ <;> obtain ⟨(i | c) | ⟨e, c⟩, rfl⟩ := (φ u).symm.surjective c <;>
    simp [partner, rolePartner, gadgetGraph, N.across_across]
  have := G.ends_eq_iff.1 (N.ends_edge u i)
  have := (N.across_spec u i).1
  grind

/-- The second end of the parity edge is in the odd set exactly when the equation fails. -/
theorem parity_mem_pattern (τ : V → ZMod 2) (u : V) (z : E → Bool) :
    .inr true ∈ pattern (τ u) (z ∘ N.edge u) ↔ ¬Tseitin.HoldsAt G τ u z := by
  have : {e ∈ G.cut {u} | z e} = .map ⟨N.edge u, N.injective u⟩ {i | z (N.edge u i)} := by
    ext e
    simp only [mem_filter, N.mem_cut, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    grind
  rw [Tseitin.HoldsAt, this, card_map, pattern, inr_mem_disjSum]
  split_ifs with h <;> simpa using h

end Numbering

variable [Fintype V]

/-- The set of vertices that has the part `x u` in the gadget of each node `u`. -/
def vertexSet (x : V → C → Bool) : Finset (V × C) := {a | x a.1 a.2}

@[simp] theorem mem_vertexSet {x : V → C → Bool} {a : V × C} : a ∈ vertexSet x ↔ x a.1 a.2 := by simp [vertexSet]

variable [Nonempty (C ≃ Role (Named d) D)] {N : Numbering G d} {τ : V → ZMod 2} {φ : V → C ≃ Role (Named d) D}
  {z : E → Bool} {x : V → C → Bool}

theorem exists_decoy_bits (encodes : x ∈ (encoding (fun u => matchingGadget C D (τ u)) N.edge φ z).support) :
    ∃ b : V → D → Bool, x = fun u c => fill (pattern (τ u) (z ∘ N.edge u)) (b u) (φ u c) := by
  choose b hb using fun u => mem_support_law.1 (Law.mem_support_pi.1 encodes u)
  exact ⟨b, funext fun u => (hb u).symm⟩

/-- If the total charge is odd, then a set that encodes an assignment is odd. -/
theorem odd_card_vertexSet (odd : ∑ u, τ u = 1)
    (encodes : x ∈ (encoding (fun u => matchingGadget C D (τ u)) N.edge φ z).support) : Odd #(vertexSet x) := by
  obtain ⟨b, rfl⟩ := exists_decoy_bits encodes
  rw [← ZMod.natCast_eq_one_iff_odd, vertexSet, natCast_card_filter, Fintype.sum_prod_type]
  simpa only [parity_fill, mem_patterns.1 (pattern_mem ..)] using odd

/-- **Lemma 5.7.** If a set encodes `z`, then `viol z` edges of the matching leave it. -/
theorem card_leaving [DecidableEq V] [DecidableEq C]
    (encodes : x ∈ (encoding (fun u => matchingGadget C D (τ u)) N.edge φ z).support) :
    #{a ∈ vertexSet x | N.partner φ a ∉ vertexSet x} = viol G τ z := by
  have leaves (u : V) (role : Role (Named d) D) :
      (u, (φ u).symm role) ∈ vertexSet x ∧ N.partner φ (u, (φ u).symm role) ∉ vertexSet x ↔
        role = .inl (.inr true) ∧ ¬Tseitin.HoldsAt G τ u z := by
    obtain ⟨b, rfl⟩ := exists_decoy_bits encodes
    have first (τ s) : .inr false ∉ pattern (d := d) τ s := by rw [pattern]; split_ifs <;> simp
    obtain (i | c) | ⟨e, c⟩ := role
    · simp [Numbering.partner, Numbering.rolePartner, fill, pattern, (N.across_spec u i).2]
    · cases c <;> simp [Numbering.partner, Numbering.rolePartner, fill, first, N.parity_mem_pattern]
    · simp [Numbering.partner, Numbering.rolePartner, fill]
  refine congrArg _ (card_bij (fun u _ => (u, (φ u).symm (.inl (.inr true)))) ?_
    (fun _ _ _ _ => congrArg Prod.fst) ?_).symm
  · exact fun u fails => mem_filter.2 ((leaves u _).2 ⟨rfl, by simpa using fails⟩)
  · rintro ⟨u, c⟩ h
    obtain ⟨role, rfl⟩ := (φ u).symm.surjective c
    obtain ⟨rfl, fails⟩ := (leaves u role).1 (mem_filter.1 h)
    exact ⟨u, by simpa using fails, rfl⟩

/-- The row of the slack matrix for the tables `x`. If they make up an even set, which encodes nothing, any row will
do. -/
def oddSet [Nonempty V] [Nonempty C] (x : V → C → Bool) : {U : Finset (V × C) // Odd #U} :=
  if h : Odd #(vertexSet x) then ⟨vertexSet x, h⟩ else ⟨{Classical.arbitrary _}, odd_one⟩

/-- The column of the slack matrix for the keys `φ`. -/
def Numbering.matching (N : Numbering G d) {size : ℕ} (φ : V → Fin size ≃ Role (Named d) D) :
    {M // (gadgetGraph G size).IsPerfectMatching M} :=
  ⟨pairs (N.partner φ), (N.isPairing_partner φ).isPerfectMatching⟩

/-- A proof that some edge leaves the odd set is thus a proof that some equation fails. -/
theorem slack_eq_viol [Nonempty V] {size : ℕ} [NeZero size] [Nonempty (Fin size ≃ Role (Named d) D)]
    {φ : V → Fin size ≃ Role (Named d) D} {x : V → Fin size → Bool} (odd : ∑ u, τ u = 1) (ε : ℝ)
    (encodes : x ∈ (encoding (fun u => matchingGadget (Fin size) D (τ u)) N.edge φ z).support) :
    slackMatrix (gadgetGraph G size) ε (oddSet x) (N.matching φ) = viol G τ z - 1 + ε := by
  classical
  rw [slackMatrix_apply, oddSet, dite_eq_left (odd_card_vertexSet odd encodes), ← card_leaving encodes,
    ← (N.isPairing_partner φ).sum_cut]
  rfl

end MatchingSDP
