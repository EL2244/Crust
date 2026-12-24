import ReversibleCircuits.Ring.Moves
/-!
# Laying a ring over the wires

For `n ≥ 14` there is a ring with the block sizes of Section 2.1. We lay it out folded flat, as in Figure 3, so that one ring
serves both for gates on arbitrary wires and for gates on a line.
-/
noncomputable section
namespace ReversibleCircuits
open Finset

/-- A ring of small blocks, each of whose moves takes place within a short interval `Jᵢ = [left i, right i)` of the line. No
wire lies in more than three of these intervals. -/
structure FoldedRing (n m : ℕ) [NeZero m] extends WireRing n m where
  card_le_seven : ∀ i, #(block i) ≤ 7
  card_eq_four : ∀ i, i ≠ 2 → i ≠ 3 → #(block i) = 4
  left : ZMod m → ℕ
  right : ZMod m → ℕ
  inside : ∀ i, ∀ u ∈ block (i + 1) ∪ block i, left i ≤ u ∧ u < right i
  short : ∀ i, right i ≤ left i + 17
  overlap : ∀ u : ℕ, #{i | left i ≤ u ∧ u < right i} ≤ 3

namespace Fold
variable {m r : ℕ} [NeZero m]

/-- The first wire of the `p`-th block on the line. These blocks have `6, 4, 4 + r, 4, 4, …` wires. -/
def start (r p : ℕ) : ℕ := if p = 0 then 0 else if p ≤ 2 then 4 * p + 2 else 4 * p + 2 + r

/-- Which block on the line holds the wire `u`. -/
def place (r u : ℕ) : ℕ := if u < 6 then 0 else if u < 10 then 1 else if u < 14 + r then 2 else (u - 2 - r) / 4

theorem start_le_iff {p u : ℕ} : start r p ≤ u ↔ p ≤ place r u := by
  unfold start place
  split_ifs <;> omega

theorem lt_start_iff {p u : ℕ} : u < start r (p + 1) ↔ place r u ≤ p := by
  rw [← not_le, start_le_iff]
  omega

/-- The position of `yᵢ` in the order `y₂, y₁, y₃, yₘ, y₄, yₘ₋₁, …`. The ring goes out by the even positions, and comes back by
the odd ones. -/
def position (i : ZMod m) : ℕ := if 2 * (i - 2).val < m then 2 * (i - 2).val else 2 * (m - (i - 2).val) - 1

theorem val_sub_two_injective : Function.Injective fun i : ZMod m => (i - 2).val :=
  (ZMod.val_injective m).comp sub_left_injective

theorem val_next (hm : 3 ≤ m) (i : ZMod m) :
    (i + 1 - 2).val = (i - 2).val + 1 ∧ (i - 2).val + 1 < m ∨ (i + 1 - 2).val = 0 ∧ (i - 2).val + 1 = m := by
  have : Fact (1 < m) := ⟨by omega⟩
  rw [add_sub_right_comm, ZMod.val_add, ZMod.val_one]
  rcases (Nat.add_one_le_of_lt (i - 2).val_lt).lt_or_eq with h | h
  exacts [.inl ⟨Nat.mod_eq_of_lt h, h⟩, .inr ⟨by rw [h, Nat.mod_self], h⟩]

theorem position_lt (i : ZMod m) : position i < m := by
  have := (i - 2).val_lt
  unfold position
  split_ifs <;> omega

theorem existsUnique_position {p : ℕ} (hp : p < m) : ∃! i : ZMod m, p = position i := by
  have injective : Function.Injective fun i : ZMod m => (⟨position i, position_lt i⟩ : Fin m) := fun i j e => by
    have := (i - 2).val_lt
    have := (j - 2).val_lt
    refine val_sub_two_injective ?_
    simp only [position, Fin.mk.injEq] at e ⊢
    split_ifs at e <;> omega
  simpa only [Fin.mk.injEq, eq_comm] using ((Fintype.bijective_iff_injective_and_card _).2 ⟨injective, by simp⟩).existsUnique ⟨p, hp⟩

/-- The wires of `yᵢ`. -/
def block (n r : ℕ) (i : ZMod m) : Finset (Fin n) := {u | place r u = position i}

theorem card_block (hm : 3 ≤ m) (i : ZMod m) :
    #(block (4 * m + 2 + r) r i) = if i = 2 then 6 else if i = 3 then 4 + r else 4 := by
  have : Fact (1 < m) := ⟨by omega⟩
  have fits : start r (position i + 1) ≤ 4 * m + 2 + r := by
    have := position_lt i
    unfold start
    split_ifs <;> omega
  have interval : (block (4 * m + 2 + r) r i).image Fin.val = Ico (start r (position i)) (start r (position i + 1)) := by
    ext u
    have := @lt_start_iff r (position i) u
    simp only [block, mem_image, mem_filter, mem_univ, true_and, mem_Ico, start_le_iff, lt_start_iff]
    exact ⟨by rintro ⟨u, h, rfl⟩; omega, fun h => ⟨⟨u, by omega⟩, le_antisymm h.2 h.1, rfl⟩⟩
  have two : i = 2 ↔ (i - 2).val = 0 := by rw [ZMod.val_eq_zero, sub_eq_zero]
  have three : i = 3 ↔ (i - 2).val = 1 := by
    rw [← val_sub_two_injective.eq_iff, show (3 - 2 : ZMod m) = 1 by norm_num, ZMod.val_one]
  have := (i - 2).val_lt
  rw [← card_image_of_injective _ Fin.val_injective, interval, Nat.card_Ico]
  have first : position i = 0 ↔ i = 2 := by rw [two, position]; split_ifs <;> omega
  have third : position i = 2 ↔ i = 3 := by rw [three, position]; split_ifs <;> omega
  simp only [← first, ← third]
  rcases position i with _ | _ | _ | p <;> simp [start] <;> omega

/-- A position is an end of two arrows, and at most one more passes over it. -/
theorem card_arrows_le (hm : 3 ≤ m) (p : ℕ) :
    #{i : ZMod m | min (position (i + 1)) (position i) ≤ p ∧ p ≤ max (position (i + 1)) (position i)} ≤ 3 := by
  refine (card_le_card_of_injOn (t := {p / 2, m - 1 - p / 2, if p % 2 = 0 then p / 2 - 1 else m - 2 - p / 2}) _
    (fun i hi => ?_) val_sub_two_injective.injOn).trans card_le_three
  have := val_next hm i
  simp only [mem_coe, mem_filter, mem_univ, true_and, position, mem_insert, mem_singleton, min_le_iff, le_max_iff] at hi ⊢
  generalize (i + 1 - 2).val = next, (i - 2).val = k at *
  grind

/-- The folded ring of `m` blocks, in which `y₃` takes up `r` extra wires. -/
def ring (hm : 3 ≤ m) (hr : r < 4) : FoldedRing (4 * m + 2 + r) m where
  three_le := hm
  block := block _ r
  partition u := by
    simpa only [block, mem_filter, mem_univ, true_and] using
      existsUnique_position (m := m) (p := place r u) (by unfold place; split_ifs <;> omega)
  four_le i := by rw [card_block hm]; split_ifs <;> omega
  field := .ofFinrankEq _ _ (by simp [card_block hm, GaloisField.finrank])
  card_le_seven i := by rw [card_block hm]; split_ifs <;> omega
  card_eq_four i two three := by rw [card_block hm, ite_eq_right two, ite_eq_right three]
  left i := start r (min (position (i + 1)) (position i))
  right i := start r (max (position (i + 1)) (position i) + 1)
  inside i u hu := by
    simp only [block, mem_union, mem_filter, mem_univ, true_and, start_le_iff, lt_start_iff] at hu ⊢
    omega
  short i := by
    have : max (position (i + 1)) (position i) ≤ min (position (i + 1)) (position i) + 2 := by
      have := val_next hm i
      unfold position
      split_ifs <;> omega
    unfold start
    split_ifs <;> omega
  overlap u := by simpa only [start_le_iff, lt_start_iff] using card_arrows_le hm (place r u)

end Fold

theorem exists_foldedRing {n : ℕ} (hn : 14 ≤ n) : ∃ (m : ℕ) (_ : NeZero m), Nonempty (FoldedRing n m) := by
  obtain ⟨m, r, hm, hr, rfl⟩ : ∃ m r, 3 ≤ m ∧ r < 4 ∧ n = 4 * m + 2 + r := ⟨(n - 2) / 4, (n - 2) % 4, by omega⟩
  have nonzero : NeZero m := ⟨by omega⟩
  exact ⟨m, nonzero, ⟨Fold.ring hm hr⟩⟩

end ReversibleCircuits
