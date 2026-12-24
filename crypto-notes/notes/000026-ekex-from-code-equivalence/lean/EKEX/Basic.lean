import EKEX.Definitions.Codes

/-! # First facts about the field and the coordinates -/

namespace EKEX

section field
variable {p : ℕ} [Modulus p]

instance : NeZero (2 : ZMod p) := ⟨fun h => Modulus.two_not_square (h ▸ IsSquare.zero)⟩

theorem lee_eq_min (x : ZMod p) : lee x = min x.val (p - x.val) := x.valMinAbs_natAbs_eq_min

end field

variable {I J : Type} [Coordinates I] [Coordinates J]

theorem Coordinates.position_lt (i : I) : position i < Fintype.card I := (FinEnum.equiv i).2.trans_eq FinEnum.card_eq_fintypeCard

theorem Coordinates.position_injective : Function.Injective (position (I := I)) := Fin.val_injective.comp FinEnum.equiv.injective

@[simp] theorem position_fin {n : ℕ} (i : Fin n) : position i = i :=
  show (List.finRange n).dedup.idxOf i = i by rw [(List.nodup_finRange n).dedup, List.idxOf_finRange]

/-- In a sum, the coordinates of the first summand come first. -/
theorem position_sum (k : I ⊕ J) : position k = k.elim position (Fintype.card I + position ·) := by
  let all : List (I ⊕ J) := (FinEnum.toList I).map .inl ++ (FinEnum.toList J).map .inr
  have distinct : all.Nodup :=
    (FinEnum.nodup_toList.map Sum.inl_injective).append (FinEnum.nodup_toList.map Sum.inr_injective) (by simp [List.Disjoint])
  have found : all[k.elim position (Fintype.card I + position ·)]? = some k := by
    cases k <;> simp [all, FinEnum.toList, List.getElem?_append, position, ← FinEnum.card_eq_fintypeCard]
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.1 found
  let : BEq (I ⊕ J) := instBEqOfDecidableEq
  change all.dedup.idxOf k = _
  rw [distinct.dedup, ← distinct.idxOf_getElem _ inside, found]

@[simp] theorem position_inl (i : I) : position (.inl i : I ⊕ J) = position i := position_sum _

@[simp] theorem position_inr (j : J) : position (.inr j : I ⊕ J) = Fintype.card I + position j := position_sum _

theorem position_inl_lt_inr (i : I) (j : J) : position (.inl i : I ⊕ J) < position (.inr j : I ⊕ J) := by
  simpa using (Coordinates.position_lt i).trans_le (Nat.le_add_right _ _)

end EKEX
