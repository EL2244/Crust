import ThreeXors.Background.Arithmetic.Subcubes

/-! The subcube of vectors over F2 that vanish outside a set `U` has 2^|U| elements (`card_cube`), and it contains
the restriction of every vector to `U`. -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Finset

variable {V : Type} {U : Finset V} {b c : V → F2} [Fintype V] [DecidableEq V]

theorem mem_cube : b ∈ cube U ↔ ∀ v ∉ U, b v = 0 := by simp [cube]

/-- The subcube on U has 2^|U| points. -/
theorem card_cube : #(cube U) = 2 ^ #U := by
  have e : cube U = Fintype.piFinset fun v => if v ∈ U then univ else {0} := by
    ext b
    refine mem_cube.trans (.trans (forall_congr' fun v => ?_) Fintype.mem_piFinset.symm)
    split_ifs with hv <;> simp [hv]
  simp [e, apply_ite Finset.card, prod_ite_mem]

theorem restrictTo_mem_cube : restrictTo U c ∈ cube U := mem_cube.2 fun _ hv => ite_eq_right hv

end Pke.Obf
