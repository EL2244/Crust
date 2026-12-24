import MappingClasses.Curves.Length
import MappingClasses.Hardness.Reduction

/-!
# The curves are short

Each generator of the fundamental group goes once across the polygon from which the surface is glued. A neck or a hole
is a word that is no longer than the boundary word. So these curves have polynomial weight, and could be drawn
explicitly. The paper does not need this. We prove it to show that the hardness does not come from binary coordinates.
-/

noncomputable section

namespace MappingClasses.Hardness

open Complexity Equiv Fan

variable {γ δ : Perm Cusp} {u v x y z : Cusp}

private theorem edgeDist_base_le (edge : Farey x y) (edge' : Farey u v) :
    edgeDist (⊤, 0) (u, v) ≤ edgeDist (⊤, 0) (x, y) + edgeDist (x, y) (u, v) :=
  edgeDist_triangle (E := (⊤, 0)) (F := (x, y)) (G := (u, v)) fareyTriangle_base.farey edge edge'

private theorem edgeDist_next_le (h : FareyTriangle x y z) : edgeDist (⊤, 0) (y, z) ≤ edgeDist (⊤, 0) (x, y) + 1 := by
  refine (edgeDist_base_le h.farey h.rotate.farey).trans_eq (congrArg _ ?_)
  rw [← edgeDist_swap_right, ← h.apex_eq]
  exact edgeDist_walkEdge (E := (x, y)) h.farey [false]

/-- The edges of the polygon are numbered so that each is next to the one before. -/
private theorem edgeDist_side_le (e : ℕ) : edgeDist (⊤, 0) (cusp (vertex e), cusp (vertex (next e))) ≤ e := by
  induction e with
  | zero => rw [cusp_next_zero]; exact (edgeDist_self _).le
  | succ e ih =>
    by_cases last : e % 3 = 2
    · have reversed : vertex (e + 1) = vertex (next e) ∧ vertex (next (e + 1)) = vertex e := by
        unfold vertex next
        split_ifs <;> omega
      rw [reversed.1, reversed.2, ← edgeDist_swap_right]
      exact ih.trans e.le_succ
    · have le := (edgeDist_next_le (triangle_vertex e)).trans (Nat.succ_le_succ ih)
      rwa [show next e = e + 1 from ite_eq_right last] at le

/-- How far a deck transformation moves the base edge. -/
private def shift (γ : Perm Cusp) : ℕ := edgeDist (⊤, 0) (γ ⊤, γ 0)

private theorem shift_mul_le (hγ : γ ∈ modular) (hδ : δ ∈ modular) : shift (γ * δ) ≤ shift γ + shift δ :=
  (edgeDist_base_le (fareyTriangle_base.map hγ).farey (fareyTriangle_base.map (mul_mem hγ hδ)).farey).trans_eq
    (congrArg _ (modular.edgeDist_apply hγ (⊤, 0) (δ ⊤, δ 0)))

private theorem shift_le (mem : γ ∈ modular) (edge : Farey x y) (edge' : Farey u v) (hx : γ x = v) (hy : γ y = u) :
    shift γ ≤ edgeDist (⊤, 0) (u, v) + edgeDist (⊤, 0) (x, y) := by
  have moved := (fareyTriangle_base.map mem).farey
  refine (edgeDist_base_le edge' moved).trans_eq (congrArg _ ?_)
  rw [edgeDist_comm (E := (u, v)) (F := (γ ⊤, γ 0)) edge' moved, ← edgeDist_swap_right, ← hx, ← hy]
  exact modular.edgeDist_apply mem (⊤, 0) (x, y)

private theorem shift_pairing_le (F : Fan) (e : Fin F.T.size) : shift (F.domain.pairing e) ≤ 2 * F.T.size :=
  (shift_le (F.T.deck_le_modular (F.domain.pairing_mem e)) (F.lies_over (F.T.rev e)).farey (F.lies_over e).farey
    (F.domain.pairing_corner_rev e) (F.domain.pairing_corner_next e)).trans <|
    (Nat.add_le_add (edgeDist_side_le _) (edgeDist_side_le _)).trans (by omega)

unseal IsBoundaryWord.marking in
private theorem shift_word_le {α : Type} {W : List (α × Bool)} (hW : IsBoundaryWord W) (w : List (α × Bool)) :
    shift (hW.marking.iso (.mk w)).1 ≤ w.length * (2 * hW.marking.T.size) := by
  show shift (hW.spell (.mk w)).1 ≤ _
  induction w with
  | nil => simp [hW.spell_mk, shift, edgeDist_self]
  | cons l w ih =>
    rw [hW.spell_mk, List.map_cons, List.prod_cons, ← hW.spell_mk, List.length_cons, Nat.succ_mul, add_comm]
    exact (shift_mul_le (Triangulation.deck_le_modular (hW.petal l).2)
      (Triangulation.deck_le_modular (hW.spell _).2)).trans (Nat.add_le_add (shift_pairing_le ..) ih)

/-- Every normal coordinate of a neck or a hole is at most the fourth power of the number of oriented edges. -/
theorem systemCode_curve_le (n : ℕ) (k : Curve n) :
    ∀ c ∈ (tubes n).T.systemCode ((tubes n).T.axes ((tubes n).iso (curve rowOrColumn (allOf _) k)).1),
      c.val ≤ (tubes n).T.size ^ 4 := by
  have simple := isCurve_curve n k
  have size := (tubes n).size_eq
  have long := le_length_boundary n
  have few : (curveWord rowOrColumn (allOf _) k).length ≤ (boundary n).length := by
    obtain v | _ | _ := k
    · exact (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := neckWord _ _) (mem_allOf v))).length_le
    all_goals exact le_trans (by simp [curveWord, holeWord]) long
  have near := (shift_word_le (isBoundaryWord_boundary n) (curveWord rowOrColumn (allOf _) k)).trans
    (Nat.mul_le_mul_right _ (few.trans (show (boundary n).length ≤ (tubes n).T.size by omega)))
  rw [mk_curveWord, ← tubes] at near
  generalize ((tubes n).iso _).1 = γ at simple near
  generalize (tubes n).T = T at *
  have short := LengthBits.of_edgeDist (T.deck_le_modular simple.mem) fareyTriangle_base.farey
    (near.trans_lt Nat.lt_log2_self)
  have log := Nat.log2_self_le (n := T.size * (2 * T.size)) (Nat.mul_ne_zero (by omega) (by omega))
  generalize Nat.log2 _ = H at short log
  intro c mem
  calc c.val ≤ 2 ^ (H + 3) * T.size := (simple.isTwisting 1).isCurveSystem.systemCode_le
        (fun _ h => h.elim short.of_sameCurve short.inv.of_sameCurve) c mem
    _ = 2 ^ H * (8 * T.size) := by ring
    _ ≤ T.size * (2 * T.size) * (8 * T.size) := Nat.mul_le_mul_right _ log
    _ = T.size ^ 3 * 16 := by ring
    _ ≤ T.size ^ 4 := Nat.mul_le_mul_left _ (show 16 ≤ T.size by omega)

end MappingClasses.Hardness
