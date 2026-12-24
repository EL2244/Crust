import Mathlib

/-!
# A trie of integers

Every integer that has occurred is a node, and the children of `z` are `2z` and `2z + 1`. There are two roots, `0` and `-1`,
each of which is its own parent. So the path from a node to its root is the list of its bits in two's complement, and since no
integer has two nodes, the node also serves as a short address.
-/

namespace RamSpace.LogarithmicCost

/-- The nodes `0, …, count - 1` stand for the integers `val i`, and hold the memory `X`. The child of `i` for the bit `d` has
the `key` `2i + d`, and is found under that key in the array `child`. -/
structure Trie (count : ℕ) (key child negative cell : ℕ → ℕ) (val : ℕ → ℤ) (X : ℤ → ℤ) : Prop where
  root : ∀ i ≤ 1, i < count ∧ val i = -i
  inj : ∀ i < count, ∀ j < count, val i = val j → i = j
  parent : ∀ i < count, key i / 2 < count ∧ val i = 2 * val (key i / 2) + key i % 2 ∧ child (key i) = i
  child_lt : ∀ k, child k < count
  sign : ∀ i < count, negative i = if val i < 0 then 1 else 0
  content : ∀ i < count, cell i < count ∧ val (cell i) = X (val i)
  fresh : ∀ i ≥ count, cell i = 0
  blank : ∀ z, (∀ i < count, val i ≠ z) → X z = 0

/-- At the start there are only the two roots. -/
theorem Trie.roots : Trie 2 (fun i => if i = 1 then 3 else 0) (fun k => if k = 3 then 1 else 0) (fun i => if i = 1 then 1 else 0)
    (fun _ => 0) (fun i => -i) 0 where
  root := by decide
  inj := by decide
  parent := by decide
  child_lt k := by split <;> decide
  sign := by decide
  content := by decide
  fresh _ _ := rfl
  blank _ _ := rfl

variable {count i j k : ℕ} {key child negative cell : ℕ → ℕ} {val : ℕ → ℤ} {X : ℤ → ℤ}
  (h : Trie count key child negative cell val X)
include h

theorem Trie.eq_root (hi : i < count) (hj : j ≤ 1) : i = j ↔ val i = -j :=
  ⟨fun eq => eq ▸ (h.root j hj).2, fun eq => h.inj i hi j (h.root j hj).1 (eq.trans (h.root j hj).2.symm)⟩

/-- A key that is not found gets a new node. -/
theorem Trie.allocate (lt : k / 2 < count) (missing : key (child k) ≠ k) :
    Trie (count + 1) (fun i => if i = count then k else key i) (fun i => if i = k then count else child i)
      (fun i => if i = count then negative (k / 2) else negative i) cell
      (fun i => if i = count then 2 * val (k / 2) + k % 2 else val i) X := by
  have other (i) (hi : i < count) : key i ≠ k := fun eq => missing (by rw [← eq, (h.parent i hi).2.2])
  have new (i) (hi : i < count) : val i ≠ 2 * val (k / 2) + k % 2 := fun eq => by
    obtain ⟨above, bits, -⟩ := h.parent i hi
    have := h.inj _ above _ lt (by omega)
    exact other i hi (by omega)
  exact {
    root i hi := by have := h.root i hi; split <;> omega
    inj i hi j hj := by
      have := new i; have := new j; have := fun hi hj => h.inj i hi j hj
      split_ifs <;> omega
    parent i hi := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with old | rfl
      · obtain ⟨above, rest⟩ := h.parent i old
        simp only [ite_eq_right old.ne, ite_eq_right above.ne, ite_eq_right (other i old)]
        exact ⟨by omega, rest⟩
      · simp only [ite_true, ite_eq_right lt.ne, and_true]
        omega
    child_lt i := by have := h.child_lt i; split <;> omega
    sign i hi := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with old | rfl
      · simpa only [ite_eq_right old.ne] using h.sign i old
      · simp only [ite_true, h.sign _ lt]
        exact if_congr (by omega) rfl rfl
    content i hi := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with old | rfl
      · obtain ⟨node, eq⟩ := h.content i old
        simp only [ite_eq_right old.ne, ite_eq_right node.ne]
        exact ⟨by omega, eq⟩
      · obtain ⟨pos, zero⟩ := h.root 0 zero_le_one
        simp [h.fresh i le_rfl, pos.ne, zero, h.blank _ new]
    fresh i hi := h.fresh i (by omega)
    blank z absent := h.blank z fun i hi => by simpa only [ite_eq_right hi.ne] using absent i (by omega) }

/-- The integer of the node `j` is written at the address of the node `i`. -/
theorem Trie.write (hi : i < count) (hj : j < count) :
    Trie count key child negative (fun k => if k = i then j else cell k) val (Function.update X (val i) (val j)) :=
  { h with
    content k hk := by
      rcases eq_or_ne k i with rfl | ne
      · simpa
      · simpa [ne, mt (h.inj k hk i hi) ne] using h.content k hk
    fresh k hk := (ite_eq_right (by omega)).trans (h.fresh k hk)
    blank z absent := (Function.update_of_ne (absent i hi).symm ..).trans (h.blank z absent) }

end RamSpace.LogarithmicCost
