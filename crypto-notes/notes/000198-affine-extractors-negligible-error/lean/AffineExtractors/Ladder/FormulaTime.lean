import AffineExtractors.Fields.Descent
import AffineExtractors.Formula

/-!
# The formula `Ψ` is evaluated in polynomial time

The number of variables has a closed form. The class of a variable is found by walking down the formula. The value is
found by filling in a table with the value of every smaller formula at every offset.
-/

noncomputable section

namespace AffineExtractors

open Complexity Finset

variable {α : Type*} {e : α → Tree} {R : α → ℕ}

/-! ## The number of variables -/

/-- `ℓ(2 ^ k) = 10 ^ k`, and `ℓ` is linear between consecutive powers of two. -/
theorem leaves_two_pow_add {k j : ℕ} (h : j ≤ 2 ^ k) : leaves (2 ^ k + j) = 10 ^ k + 9 * 5 ^ k * j := by
  induction k generalizing j with
  | zero =>
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [leaves_leaf le_rfl, by simp [leaves_node one_lt_two, leaves_leaf]]
  | succ k ih =>
    have := Nat.two_pow_pos k
    rw [leaves_node (by omega), show (2 ^ (k + 1) + j + 1) / 2 = 2 ^ k + (j + 1) / 2 by omega,
      show (2 ^ (k + 1) + j) / 2 = 2 ^ k + j / 2 by omega, ih (by omega), ih (by omega)]
    have halves : (j + 1) / 2 + j / 2 = j := by omega
    linear_combination 45 * 5 ^ k * halves

@[ptime] theorem ptime_leaves (hR : PTime e R) : PTime e fun a => leaves (R a) := by
  have power (b : ℕ) : PTime e fun a => b ^ (R a).log2 :=
    .powNat (.const b) hR.log2 <| (hR.succ.powConst b).pbound.of_le fun a =>
      calc b ^ (R a).log2 ≤ (2 ^ b) ^ (R a).log2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ ≤ (R a + 1) ^ b := by
          rw [pow_right_comm]
          obtain zero | ne := eq_or_ne (R a) 0
          exacts [by simp [zero], Nat.pow_le_pow_left ((Nat.log2_self_le ne).trans (Nat.le_succ _)) _]
  have five := power 5
  have ten := power 10
  have two := power 2
  refine .congr (f := fun a => 10 ^ (R a).log2 + 9 * 5 ^ (R a).log2 * (R a - 2 ^ (R a).log2)) (by polytime) fun a => ?_
  obtain zero | ne := eq_or_ne (R a) 0
  · simp [zero, leaves_leaf]
  · have := (R a).lt_log2_self
    rw [← leaves_two_pow_add (by omega), Nat.add_sub_cancel' (Nat.log2_self_le ne)]

/-! ## The class of a variable -/

/-- The state of the walk is the number of classes to the left, and the degree and the variable in the subformula. -/
@[ptime] theorem ptime_classOf {i : α → ℕ} (hR : PTime e R) (hi : PTime e i) :
    PTime e fun a => classOf (R a) (i a) := by
  obtain ⟨s, hs, spec⟩ := finds_by_descent (e := e)
    (Inv := fun a (s : ℕ × ℕ × ℕ) => classOf (R a) (i a) = s.1 + classOf s.2.1 s.2.2 ∧ s.1 + s.2.1 ≤ R a ∧ s.2.2 ≤ i a)
    (Done := fun _ s => s.2.1 ≤ 1) (rank := fun _ s => s.2.1) (start := fun a => (0, R a, i a))
    (next := fun x => let (left, r, j) := x.2.val
      let j := j % (leaves ((r + 1) / 2) + leaves (r / 2))
      if j < leaves ((r + 1) / 2) then (left, (r + 1) / 2, j)
      else (left + (r + 1) / 2, r / 2, j - leaves ((r + 1) / 2)))
    (by simp)
    (fun a (left, r, j) inv h => by
      have := Nat.mod_le j (leaves ((r + 1) / 2) + leaves (r / 2))
      dsimp only at inv h ⊢
      rw [classOf.eq_1 r, ite_eq_right h] at inv
      dsimp only at inv
      split_ifs at inv ⊢ <;> dsimp only <;> omega)
    (((SmallIf.le hR.pbound).prod ((SmallIf.le hR.pbound).prod (.le hi.pbound))).mono fun _ _ _ => by omega)
  exact hs.fst.congr fun a => by rw [(spec a).1.1, classOf, ite_eq_left (spec a).2, add_zero]

/-! ## The value -/

section Table

variable {A : Type} [CommSemiring A] {rows columns : ℕ}

/-- One round of the evaluation. The entry in row `r` and column `o` is meant to be `Ψ r` at `y o, y (o + 1), …`. -/
def refill (y : ℕ → A) (table : Fin rows → Fin columns → A) (r : Fin rows) (o : Fin columns) : A :=
  if r.val ≤ 1 then y o else
    let a := leaves ((r.val + 1) / 2)
    let b := leaves (r.val / 2)
    ∑ i ∈ range 5, orZero (table ⟨(r.val + 1) / 2, by omega⟩) (o + (a + b) * i) *
      orZero (table ⟨r.val / 2, by omega⟩) (o + (a + b) * i + a)

/-- After `t` rounds the first `t` rows are right, wherever the formula fits. -/
theorem iterate_refill (y : ℕ → A) (table : Fin rows → Fin columns → A) (t : ℕ) (r : Fin rows) (o : ℕ) (ready : r < t)
    (fits : o + leaves r ≤ columns) : orZero ((refill y)^[t] table r) o = Ψ r fun i => y (o + i) := by
  induction t generalizing r o with
  | zero => omega
  | succ t ih =>
    have := leaves_pos r
    rw [orZero, dite_eq_left (by omega), Function.iterate_succ_apply', refill]
    split_ifs with h
    · rw [Ψ_leaf h, add_zero]
    · rw [leaves_node (not_le.1 h)] at fits
      rw [Ψ_node (not_le.1 h)]
      refine sum_congr rfl fun i hi => ?_
      have := Nat.mul_le_mul_left (leaves ((r.val + 1) / 2) + leaves (r.val / 2)) (Nat.le_of_lt_succ (mem_range.1 hi))
      rw [ih, ih] <;> first | (dsimp only; omega) | simp only [add_assoc]

end Table

theorem ptime_Ψ {A : α → Type} [∀ a, Coded (A a)] [∀ a, CommSemiring (A a)] {y : ∀ a, ℕ → A a} (add : PAdd e A)
    (mul : PMul e A) (hR : PTime e R) (hy : PTime (ext e fun _ => ℕ) fun x => y x.1 x.2) :
    PTime e fun a => Ψ (R a) (y a) := by
  have := add.bounded
  have table : PTime e fun a => (refill (y a))^[R a + 1] fun (_ : Fin (R a + 1)) (_ : Fin (leaves (R a))) => 0 :=
    .iterate (by polytime) (by unfold refill; polytime) hR.succ (by polytime)
  exact (PTime.orZero add.zero (.app _ _ table (.finLast hR)) (.const 0)).congr fun a =>
    ((iterate_refill (y a) _ _ (Fin.last (R a)) 0 (Nat.lt_succ_self _) (zero_add _).le).trans (by simp)).symm

end AffineExtractors
