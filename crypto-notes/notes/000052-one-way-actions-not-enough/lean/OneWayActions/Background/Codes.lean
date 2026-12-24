import Shared.Complexity.Definitions.Encoding

/-! # Padding a code with zeros -/

namespace OneWayActions
open Complexity

/-- Reading past the end of a list pads it with zeros. -/
theorem map_getD_range {l : List Bool} {n : ℕ} (le : l.length ≤ n) :
    (List.range n).map (l.getD · false) = l ++ List.replicate (n - l.length) false := by
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  by_cases h : i < l.length <;> simp [List.getElem_append, h]

/-- Codes of at most `n` bits stay distinct when they are padded to `n` bits, since no code is a prefix of another. -/
theorem injective_firstBits (α : Type) [Coded α] (n : ℕ) :
    Function.Injective fun (a : {a : α // codeLength a ≤ n}) (i : Fin n) => (encode a.1).getD i false := fun a b eq => by
  have same : (List.range n).map ((encode a.1).getD · false) = (List.range n).map ((encode b.1).getD · false) :=
    List.map_congr_left fun i mem => congrFun eq ⟨i, List.mem_range.1 mem⟩
  rw [map_getD_range a.2, map_getD_range b.2] at same
  exact Subtype.ext (enc_injective (Tree.word_append_inj same).1)

end OneWayActions
