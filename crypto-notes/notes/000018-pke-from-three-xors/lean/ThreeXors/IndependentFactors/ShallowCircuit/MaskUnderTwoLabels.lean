import Mathlib
import ThreeXors.ThinTables.Tables.BlindTables
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Hiding
import Foundations.Prob.Plant
import Foundations.Program.Closure

/-! # One-time pads under two labels

The selection tables of Proposition 16.20 are sums of two one-time pads, one under a label of each of two hidden bits
(`pairPad`). Every bit of every table uses its own address of the pads (`exists_address`). A table is made blind to its
window by setting those coordinates to zero (`law_comp_zeroOn`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

/-- An index and a string of bits can be packed injectively into an address, if addresses are long enough. For a fixed
index this takes no gates. -/
theorem exists_address (J Y : Type) [Fintype J] [AddCommGroup Y] [Bits Y] [LinearBits Y] {e a : ℕ}
    (hJ : Fintype.card J ≤ 2 ^ e) (ha : e + len Y ≤ a) :
    ∃ ad : J → Y → V a, (∀ j, IsProj (ad j)) ∧ Function.Injective fun p : J × Y => ad p.1 p.2 := by
  obtain ⟨code, inj⟩ := exists_code J (k := e) (by simpa using hJ)
  obtain ⟨r, hr⟩ := exists_isRenaming (V e × Y)
  refine ⟨fun j y => resize _ a (r (code j, y)), fun j => isProj_resize.comp (hr.proj.comp (by fun_prop)),
    fun p q eq => ?_⟩
  have := r.injective (resize_injective (by simpa using ha) eq)
  exact Prod.ext (inj (Prod.mk.inj this).1) (Prod.mk.inj this).2

/-- A uniform table, read with the coordinates in `W` set to zero, is uniform among the tables blind to `W`. -/
theorem law_comp_zeroOn {X : Type} [Fintype X] [DecidableEq X] (W : Finset X) :
    (law fun (f : Table X) x => f (zeroOn W x)) = law fun f : Bl W => (f : Table X) := by
  refine law_eq_of_range_eq (AddMonoidHom.mk' (fun (f : Table X) x => f (zeroOn W x)) fun _ _ => rfl)
    (Bl W).toAddSubgroup.subtype (le_antisymm ?_ ?_)
  · rintro _ ⟨f, rfl⟩
    exact ⟨⟨_, Bl.mono (Bl.comp_zeroOn (W := ∅) (by simp) W) Finset.subset_union_left⟩, rfl⟩
  · rintro _ ⟨f, rfl⟩
    exact ⟨f, funext (Bl.apply_zeroOn f.2)⟩

variable {I J Y K A : Type}

/-- The one-time pad of the item `j` for the value `b` of its two hidden bits, at the point `y`. It is the sum of two
values of `G` at different addresses, under the two labels that `b` would select. -/
def pairPad (G : K → A → F2) (pair : J → I × I) (ad : J → ((F2 × F2) × F2) × Y → A) (L : I → F2 → K) (j : J)
    (b : F2 × F2) (y : Y) : F2 :=
  G (L (pair j).1 b.1) (ad j ((b, 0), y)) + G (L (pair j).2 b.2) (ad j ((b, 1), y))

end Pke.Keys
