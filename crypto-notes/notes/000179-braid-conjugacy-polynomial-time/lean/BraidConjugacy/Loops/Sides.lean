import BraidConjugacy.Braids.Action

/-!
# The directions at a vertex

The Cayley graph of `F` is a tree that lies in the universal cover. Around each vertex we meet, in this order, the lift
of the base point and the edges `x₀`, `x₀⁻¹`, `x₁`, `x₁⁻¹`, …. We call these directions sides, and number them
`0, 1, 2, …`.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

/-- A generator or its inverse. -/
abbrev Letter : Type := ℕ × Bool

/-- The inverse letter. -/
def opposite (l : Letter) : Letter := (l.1, !l.2)

/-- The side by which a letter leaves a vertex. -/
def side (l : Letter) : ℕ := 2 * l.1 + cond l.2 1 2

/-- The side by which a word leaves. The empty word goes straight to the base point, at side `0`. -/
def headSide : Word → ℕ
  | [] => 0
  | l :: _ => side l

/-- The direction of `x`, seen from the vertex `1`. -/
def dir (x : F) : ℕ := headSide x.toWord

variable {l l' : Letter} {u v w : Word} {x y : F} {lo hi : ℕ}

@[simp] theorem opposite_opposite (l : Letter) : opposite (opposite l) = l := by simp [opposite]
@[simp] theorem opposite_mk (i : ℕ) (b : Bool) : opposite (i, b) = (i, !b) := by rfl
@[simp] theorem side_true (i : ℕ) : side (i, true) = 2 * i + 1 := by rfl
@[simp] theorem side_false (i : ℕ) : side (i, false) = 2 * i + 2 := by rfl
@[simp] theorem headSide_nil : headSide [] = 0 := by rfl
@[simp] theorem headSide_cons (l : Letter) (w : Word) : headSide (l :: w) = side l := by rfl
@[simp] theorem dir_one : dir 1 = 0 := by rfl

@[simp] theorem side_ne_zero (l : Letter) : side l ≠ 0 := by rcases l with ⟨i, _ | _⟩ <;> simp

@[simp] theorem side_inj : side l = side l' ↔ l = l' := by
  rcases l with ⟨i, _ | _⟩ <;> rcases l' with ⟨j, _ | _⟩ <;>
    simp only [side_true, side_false, Prod.mk.injEq, and_true, and_false, iff_false, reduceCtorEq] <;> omega

theorem side_opposite_ne (l : Letter) : side (opposite l) ≠ side l := by rcases l with ⟨i, _ | _⟩ <;> simp

theorem exists_side {s : ℕ} (h : s ≠ 0) : ∃ l, side l = s := by
  by_cases h' : s % 2 = 0
  · exact ⟨(s / 2 - 1, false), by rw [side_false]; omega⟩
  · exact ⟨(s / 2, true), by rw [side_true]; omega⟩

@[simp] theorem headSide_eq_zero : headSide w = 0 ↔ w = [] := by cases w <;> simp

theorem headSide_eq_side : headSide w = side l ↔ ∃ u, w = l :: u := by
  cases w <;> simp [(side_ne_zero l).symm]

theorem headSide_append (h : u ≠ []) (v : Word) : headSide (u ++ v) = headSide u := by
  cases u <;> simp_all

@[simp] theorem dir_eq_zero : dir x = 0 ↔ x = 1 := by simp [dir]

theorem invRev_concat (u : Word) (l : Letter) : invRev (u ++ [l]) = opposite l :: invRev u := by
  simp [invRev, opposite]

theorem mk_opposite (l : Letter) : (mk [opposite l] : F) = (mk [l])⁻¹ := by rfl

/-! ## Reduced words -/

theorem isReduced_cons_iff : IsReduced (l :: w) ↔ headSide w ≠ side (opposite l) ∧ IsReduced w := by
  rcases w with _ | ⟨⟨j, c⟩, w⟩
  · simp [(side_ne_zero _).symm]
  · obtain ⟨i, b⟩ := l
    rw [isReduced_cons_cons, headSide_cons, Ne, side_inj]
    cases b <;> cases c <;> simp [eq_comm]

/-- Two reduced words can be joined if they leave their common vertex by different sides. -/
theorem isReduced_append_iff : IsReduced (u ++ v) ↔
    IsReduced u ∧ IsReduced v ∧ (headSide (invRev u) = headSide v → v = []) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simp +contextual [invRev, eq_comm (a := 0)]
  | append_singleton u l ih =>
    rw [List.append_assoc, ih, ih, List.singleton_append, isReduced_cons_iff (w := v), invRev_concat]
    have := side_ne_zero (opposite l)
    simp only [headSide_cons, IsReduced.singleton, reduceCtorEq, ← headSide_eq_zero (w := v)]
    grind

theorem toWord_mk_of_isReduced (h : IsReduced w) : (mk w : F).toWord = w := by rw [toWord_mk, h.reduce_eq]

theorem dir_mk (h : IsReduced w) : dir (mk w) = headSide w := by rw [dir, toWord_mk_of_isReduced h]

/-- Cutting the reduced word of `x` gives the reduced words of the two parts. -/
theorem toWord_of_eq_append (h : x.toWord = u ++ v) : (mk u : F).toWord = u ∧ ((mk u)⁻¹ * x).toWord = v := by
  have red := isReduced_append_iff.1 (h ▸ isReduced_toWord (x := x))
  refine ⟨toWord_mk_of_isReduced red.1, ?_⟩
  rw [← mk_toWord (x := x), h, ← mul_mk, inv_mul_cancel_left, toWord_mk_of_isReduced red.2.1]

/-- Nothing cancels in a product if the two factors leave their common vertex by different sides. -/
theorem toWord_mul_of_dir (h : dir x⁻¹ = dir y → y = 1) : (x * y).toWord = x.toWord ++ y.toWord := by
  rw [toWord_mul]
  refine (isReduced_append_iff.2 ⟨isReduced_toWord, isReduced_toWord, ?_⟩).reduce_eq
  rwa [← toWord_inv, toWord_eq_nil_iff]

@[simp] theorem dir_letter (l : Letter) : dir (mk [l]) = side l := by rfl

theorem toWord_letter_mul (h : dir x ≠ side (opposite l)) : (mk [l] * x).toWord = l :: x.toWord := by
  rw [toWord_mul_of_dir fun e => (h (by rw [← e, ← mk_opposite, dir_letter])).elim]
  rfl

theorem dir_letter_mul : dir (mk [l] * x) = side l ↔ dir x ≠ side (opposite l) := by
  refine ⟨fun h => ?_, fun h => by rw [dir, toWord_letter_mul h, headSide_cons]⟩
  obtain ⟨u, hu⟩ := headSide_eq_side.1 h
  have := (toWord_of_eq_append (u := [l]) hu).2
  rw [inv_mul_cancel_left] at this
  rw [dir, this]
  exact (isReduced_cons_iff.1 (hu ▸ isReduced_toWord)).1

theorem dir_eq_side : dir x = side l ↔ ∃ y, dir y ≠ side (opposite l) ∧ x = mk [l] * y := by
  refine ⟨fun h => ⟨(mk [l])⁻¹ * x, ?_, (mul_inv_cancel_left ..).symm⟩, fun ⟨y, h, e⟩ => e ▸ dir_letter_mul.2 h⟩
  rwa [← dir_letter_mul, mul_inv_cancel_left]

/-- Induction on the reduced word. -/
theorem letter_induction {P : F → Prop} (one : P 1)
    (cons : ∀ l x, dir x ≠ side (opposite l) → P x → P (mk [l] * x)) (x : F) : P x := by
  obtain ⟨w, hw, rfl⟩ := exists_isReduced x
  induction w with
  | nil => exact one
  | cons l w ih =>
    rw [isReduced_cons_iff] at hw
    exact cons l (mk w) (by rw [dir_mk hw.2]; exact hw.1) (ih hw.2)

end BraidConjugacy
