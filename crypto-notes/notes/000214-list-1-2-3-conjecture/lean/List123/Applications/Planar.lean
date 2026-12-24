import List123.Applications.Additive
import Shared.Algebra.Graphs.Planar

/-!
# Additive colorings of planar graphs

Every part of a planar graph has at most three edges per vertex (`IsPlanar.card_interedges_le`, proved in the shared library
from the drawing by arcs). So Corollary 6.3 applies with six spare values at each vertex.
-/

open Finset

namespace List123

/-- Lists of size 7 suffice for planar graphs. -/
theorem planar_lists_of_seven : PlanarListsOfSeven := fun K _ _ V _ G _ planar L hL =>
  additive_colorings K V G (6 : ℕ) (fun U => by exact_mod_cast planar.card_interedges_le U) L (by rwa [Nat.ceil_natCast])

/-- The labels 1 to 7 suffice for planar graphs. -/
theorem planar_one_to_seven : PlanarOneToSeven := by
  intro V _ G _ planar
  obtain ⟨y, hy, additive⟩ := planar_lists_of_seven ℚ V G planar (fun _ => (Icc 1 7).map Nat.castEmbedding)
    fun _ => by simp
  choose label mem eq using fun v => mem_map.1 (hy v)
  obtain rfl : (fun v => (label v : ℚ)) = y := funext eq
  exact ⟨label, mem, fun u v adj same => additive u v adj (by simp only [← Nat.cast_sum, same])⟩

end List123
