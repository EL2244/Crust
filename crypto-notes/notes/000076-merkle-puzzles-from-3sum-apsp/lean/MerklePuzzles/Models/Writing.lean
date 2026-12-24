import MerklePuzzles.Definitions.Algorithms

/-!
# The single bits of a written value

A formula for each bit of a pair, an array, an optional value and an integer, as the statements write them.
-/

namespace MerklePuzzles

/-- A bit of a string, which is continued by zeros. -/
def bitAt {m : ℕ} (s : BitString m) (i : ℕ) : Bool := if h : i < m then s ⟨i, h⟩ else false

@[simp] theorem bitAt_fin {m : ℕ} (s : BitString m) (i : Fin m) : bitAt s i = s i := dite_eq_left i.2

theorem bitAt_of_lt {m i : ℕ} (s : BitString m) (h : i < m) : bitAt s i = s ⟨i, h⟩ := dite_eq_left h

theorem bitAt_of_le {m i : ℕ} (s : BitString m) (h : m ≤ i) : bitAt s i = false := dite_eq_right (not_lt.2 h)

variable {X Y : Type} [Written X] [Written Y] {m : ℕ}

theorem bitAt_wires (x : X) (i : ℕ) : bitAt (wires x) i = (write x)[i]?.getD false := by
  unfold bitAt wires
  split <;> simp [*]

theorem bitAt_prod (p : X × Y) (i : ℕ) : bitAt (wires p) i =
    if i < Written.length X then bitAt (wires p.1) i else bitAt (wires p.2) (i - Written.length X) := by
  simp only [bitAt_wires]
  show (write p.1 ++ write p.2)[i]?.getD false = _
  rw [Vector.getElem?_append]
  split <;> rfl

theorem bitAt_array (x : Fin m → X) (i : ℕ) : bitAt (wires x) i =
    if h : i / Written.length X < m then bitAt (wires (x ⟨i / Written.length X, h⟩)) (i % Written.length X)
    else false := by
  rcases lt_or_ge i (m * Written.length X) with lt | le
  · have pos : 0 < Written.length X := Nat.pos_of_lt_mul_left lt
    rw [dite_eq_left ((Nat.div_lt_iff_lt_mul pos).2 lt), bitAt_of_lt (wires x) lt, bitAt_of_lt _ (Nat.mod_lt _ pos)]
    exact (Vector.getElem_flatten (xss := .ofFn fun i => write (x i)) lt).trans (by simp [wires])
  · rw [bitAt_of_le (wires x) le]
    split
    · rename_i lt
      refine (bitAt_of_le _ (not_lt.1 fun h => ?_)).symm
      exact absurd ((Nat.div_lt_iff_lt_mul (by omega)).1 lt) (not_lt.2 le)
    · rfl

theorem bitAt_entry (x : Fin m → X) (j : Fin m) (i : Fin (Written.length X)) :
    bitAt (wires x) (Written.length X * j + i) = wires (x j) i := by
  simp [bitAt_array, Nat.mul_add_div i.pos, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]

theorem bitAt_bitString (s : BitString m) (i : Fin m) : bitAt (wires s) i = s i :=
  (congrArg (bitAt (wires s)) (Nat.one_mul i).symm).trans (bitAt_entry s i ⟨0, Nat.one_pos⟩)

theorem bitAt_none (i : ℕ) : bitAt (wires (none : Option X)) i = false := by
  rw [bitAt_wires]
  show (Vector.replicate (1 + Written.length X) false)[i]?.getD false = _
  rw [Vector.getElem?_replicate]
  split <;> rfl

theorem bitAt_some (x : X) (i : ℕ) : bitAt (wires (some x)) i = if i = 0 then true else bitAt (wires x) (i - 1) := by
  refine (bitAt_prod (true, x) i).trans ?_
  cases i <;> rfl

theorem wires_bounded {W : ℕ} (z : Bounded W) (i : Fin (2 * W).size) : wires z i = (z.val + W).toNat.testBit i :=
  Vector.getElem_ofFn ..

end MerklePuzzles
