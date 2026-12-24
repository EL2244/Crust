import MappingClasses.Periodic.Counting.Sides

/-!
# Signed crossings

The triangles of the Farey tessellation form a tree. A path in it crosses an edge `0` or `±1` times, counted with signs,
according to the sides of the edge on which it begins and ends. We call the sum of these numbers over a set `K` of
oriented edges the *flow* through `K`, and compute it one step of the path at a time.
-/

noncomputable section

namespace MappingClasses.Lefschetz

open Equiv Triangulation

variable {T : Triangulation} {δ : Perm Cusp} {K : Set Chord} {E F M : Chord}

open Classical in
/-- How often a path from the triangle `M` to the triangle `M'` crosses an edge in `K` from right to left, less the
number of crossings from left to right. -/
def flow (K : Set Chord) (M M' : Chord) : ℤ := ∑ᶠ E, if E ∈ K then side M' E - side M E else 0

theorem farey_smul (hδ : δ ∈ T.deck) (hE : Farey E.1 E.2) : Farey (δ • E).1 (δ • E).2 := hE.map (deck_le_modular hδ)

theorem finite_side_ne {M' : Chord} (hM : Farey M.1 M.2) (hM' : Farey M'.1 M'.2) :
    {E : Chord | Farey E.1 E.2 ∧ side M' E ≠ side M E}.Finite := by
  refine ((finite_between M M').union (finite_between M' M)).subset fun E ⟨hE, ne⟩ => ?_
  simp only [between, Set.mem_union, Set.mem_ofPred_eq, onLeft_swap hM hE, onLeft_swap hM' hE]
  grind [side]

theorem flow_add (hK : ∀ E ∈ K, Farey E.1 E.2) (hE : Farey E.1 E.2) (hM : Farey M.1 M.2) (hF : Farey F.1 F.2) :
    flow K E M + flow K M F = flow K E F := by
  classical
  have few {E F : Chord} (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) :
      Function.HasFiniteSupport fun G => if G ∈ K then side F G - side E G else 0 :=
    (finite_side_ne hE hF).subset fun G ne => (ite_ne_right_iff.1 ne).imp (hK G) sub_ne_zero.1
  rw [flow, flow, ← finsum_add_distrib (few hE hM) (few hM hF)]
  exact finsum_congr fun G => by split_ifs <;> omega

open Classical in
/-- The flow of a single step across `E`. -/
theorem flow_swap (hE : Farey E.1 E.2) : flow K E E.swap = (if E.swap ∈ K then 1 else 0) - if E ∈ K then 1 else 0 := by
  have ne : E.swap ≠ E := fun eq => hE.ne (congrArg Prod.snd eq)
  have own (E : Chord) : side E E = 1 := ite_eq_left (.inr ⟨rfl, rfl⟩)
  have other : side E.swap E = 0 := by simpa [own] using side_swap (M := E.swap) (E := E.swap) hE.symm hE.symm
  rw [flow, finsum_eq_sum_of_support_subset _ (s := {E.swap, E}), Finset.sum_pair ne, side_swap hE hE, own, own, other]
  · split_ifs <;> rfl
  · intro G hG
    by_contra out
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at out
    exact hG (by dsimp only; rw [side, side, onLeft_swap_left (Ne.symm out.2) (Ne.symm out.1), sub_self, ite_self])

/-- After a turn we leave the same triangle by another side. -/
theorem flow_turnEdge (hK : ∀ E ∈ K, Farey E.1 E.2) (hE : Farey E.1 E.2) (t : Bool) :
    flow K E (turnEdge E t) = -flow K (turnEdge E t) (turnEdge E t).swap := by
  have hF := farey_turnEdge hE t
  rw [eq_neg_iff_add_eq_zero, flow_add (F := (turnEdge E t).swap) hK hE hF hF.symm]
  refine finsum_eq_zero_of_forall_eq_zero fun G => ?_
  split_ifs with mem
  · cases t
    exacts [sub_eq_zero.2 (side_next hE.triangle (hK G mem)),
      sub_eq_zero.2 (side_next hE.triangle.rotate.rotate (hK G mem)).symm]
  · rfl

end MappingClasses.Lefschetz
