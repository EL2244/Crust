import ThreeXors.ThinTables.Tables.Subcubes
import Foundations.Circuit.Boolean

/-! Agreement of points outside a set of coordinates V is symmetric. A table is blind to V whenever its value 1
carries over between points that agree outside V (`mem_Bl_of_one`). -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

open Pke.Keys Finset

variable {X : Type} {V : Finset X} {f : Table X} {x y : X → F2}

theorem Agree.symm (h : Agree V x y) : Agree V y x := fun c hc => (h c hc).symm

/-- A table is blind to V if the set where it is 1 is a union of V-subcubes. -/
theorem mem_Bl_of_one (h : ∀ x y, Agree V x y → f x = 1 → f y = 1) : f ∈ Bl V := fun x y e => by
  rw [F2.eq_ite (f x), F2.eq_ite (f y)]
  exact if_congr ⟨h x y e, h y x (Agree.symm e)⟩ rfl rfl

end Pke.BiasedNoise
