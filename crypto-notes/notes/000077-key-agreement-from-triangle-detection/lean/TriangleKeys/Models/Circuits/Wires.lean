import TriangleKeys.Cost.Writing
import Shared.Probability.Basic

/-! # What is on the input and output wires of a circuit -/

noncomputable section
namespace TriangleKeys.Models

variable {X Y : Type} [Written X] [Written Y]

/-- The written bits, one for each wire. -/
def wires (x : X) : Str (length X) := fun k => bit x k

theorem ofFn_wires (x : X) : List.ofFn (wires x) = write x := (write_eq_ofFn x).symm

theorem wires_pair (x : X) (y : Y) : wires (x, y) = Fin.append (wires x) (wires y) := by
  funext (k : Fin (length X + length Y))
  induction k using Fin.addCases with
  | left k => exact ((bit_pair ..).trans (ite_eq_left k.2)).trans (Fin.append_left (wires x) (wires y) k).symm
  | right k =>
    exact ((bit_pair x y (length X + k)).trans (by simp [wires])).trans (Fin.append_right (wires x) (wires y) k).symm

theorem output_eq_iff (C : Circuit X Y) (x : X) (μ : Law Y) :
    C.output x = μ.map write ↔ (law fun coins : Str C.1 => C.2.run (Sum.elim (wires x) coins)) = μ.map wires := by
  have output : C.output x = (law fun coins : Str C.1 => C.2.run (Sum.elim (wires x) coins)).map List.ofFn := rfl
  have written : μ.map write = (μ.map wires).map List.ofFn := by simp only [Law.map_map, ofFn_wires]
  have readBack (ν : Law (Str (length Y))) : ((ν.map List.ofFn).map fun l (k : Fin (length Y)) => l.getD k 0) = ν := by
    simp [Law.map_map]
  rw [output, written]
  exact ⟨fun eq => by rw [← readBack (μ.map wires), ← eq, readBack], fun eq => by rw [eq]⟩

end TriangleKeys.Models
