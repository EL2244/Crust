import ShannonKEM.DecryptionFailures.PackedTables.Operations
/-! A packed table stores its entries as the digits of one natural number in base `2 ^ b`, together
with a bound on them. This file defines the relation `Has` between a packed table and its entries,
and shows how it carries over to sums, multiples and shifts of tables. The main result, `Has.le`,
shows that a successful comparison of two packed tables gives an inequality for every entry. -/
namespace ShannonKEM.NoiseLaw
open Packed
variable {b n : ℕ} {u v : V} {x y : ℕ → ℕ} {k : Packed}
theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl
theorem dig_zero (X : ℕ) : dig b X 0 = X % 2 ^ b := rfl
/-- Shifting right by whole digits drops them. -/
theorem dig_shr (X n i : ℕ) : dig b (X >>> (b * n)) i = dig b X (n + i) := by rw [dig, dig, ← Nat.shiftRight_add, Nat.mul_add]
theorem dig_succ (X i : ℕ) : dig b X (i + 1) = dig b (X / 2 ^ b) i := by rw [Nat.add_comm, ← dig_shr, Nat.mul_one, Nat.shiftRight_eq_div_pow]
theorem dig_nil (i : ℕ) : dig b 0 i = 0 := by simp [dig]
/-- A bitwise AND acts digit by digit. -/
theorem dig_and (X Y i : ℕ) : dig b (X &&& Y) i = dig b X i &&& dig b Y i := by rw [dig, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]; rfl
theorem dig_lt (X i : ℕ) : dig b X i < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
/-- Without carries, addition acts digit by digit. -/
theorem dig_add : ∀ (i X Y : ℕ), (∀ j, dig b X j + dig b Y j < 2 ^ b) → dig b (X + Y) i = dig b X i + dig b Y i
  | 0, X, Y, h => by rw [dig_zero, Nat.add_mod]; exact Nat.mod_eq_of_lt (h 0)
  | i + 1, X, Y, h => by
    rw [dig_succ, dig_succ, dig_succ, Nat.add_div (Nat.two_pow_pos b), ite_eq_right (Nat.not_le.2 (show X % 2 ^ b + Y % 2 ^ b < _ from h 0)), Nat.add_zero]
    exact dig_add i _ _ fun j => by rw [← dig_succ, ← dig_succ]; exact h _
/-- Shifting left by whole digits inserts zeros. -/
theorem dig_shl (X : ℕ) : ∀ n i, dig b (X <<< (b * n)) i = if i < n then 0 else dig b X (i - n)
  | 0, i => rfl
  | n + 1, i => by
    rw [Nat.mul_succ, Nat.shiftLeft_add, Nat.shiftLeft_eq _ b]
    cases i with
    | zero => rw [dig_zero, Nat.mul_mod_left, ite_eq_left (Nat.succ_pos n)]
    | succ i => rw [dig_succ, Nat.mul_div_cancel _ (Nat.two_pow_pos b), dig_shl X n i, Nat.add_sub_add_right]; simp only [Nat.add_lt_add_iff_right]
/-- `Has b u x` says that if the bound `u.c` fits in a digit of `b` bits, then the packed table `u`
has the digits `x`, each at most `u.c`. -/
def Has (b : ℕ) (u : V) (x : ℕ → ℕ) : Prop := u.c < 2 ^ b → ∀ i, dig b u.x i = x i ∧ x i ≤ u.c
theorem Has.nil : Has b ⟨0, 0⟩ fun _ => 0 := fun _ i => ⟨dig_nil i, Nat.le_refl _⟩
/-- Adding packed tables adds their entries. -/
theorem Has.add (h : Has b u x) (h' : Has b v y) : Has b (u.add v) fun i => x i + y i := fun (q : u.c + v.c < _) i => by
  have h := h (by omega); have h' := h' (by omega)
  exact ⟨by dsimp only; rw [← (h i).1, ← (h' i).1]; exact dig_add i _ _ fun j => by have := h j; have := h' j; omega, Nat.add_le_add (h i).2 (h' i).2⟩
/-- Multiplying a packed table by a number multiplies each entry. -/
theorem Has.mul (h : Has b u x) : ∀ n, Has b (u.mul n) fun i => n * x i
  | 0 => by simp only [V.mul, Nat.zero_mul]; exact .nil
  | n + 1 => by simp only [V.mul, Nat.succ_mul]; exact (h.mul n).add h
/-- A shift to the right drops the first `n` entries. -/
theorem Has.shr (h : Has b u x) (n : ℕ) : Has b (u.shr (b * n)) fun i => x (n + i) := fun q i => ⟨(dig_shr ..).trans (h q _).1, (h q _).2⟩
/-- A shift to the left puts `n` zeros before the entries. -/
theorem Has.shl (h : Has b u x) (n : ℕ) : Has b (u.shl (b * n)) fun i => if i < n then 0 else x (i - n) := fun q i =>
  ⟨(dig_shl ..).trans (by rw [(h q _).1]), by dsimp only; split; exact Nat.zero_le _; exact (h q _).2⟩
/-- The number `(2 ^ (b n) - 1) / (2 ^ b - 1)` has `n` digits, all of them 1. -/
theorem ones (hb : 0 < b) : ∀ n, ∃ X, (2 ^ b - 1) * X + 1 = 2 ^ (b * n) ∧ ∀ i, dig b X i = if i < n then 1 else 0
  | 0 => ⟨0, rfl, dig_nil⟩
  | n + 1 => by
    obtain ⟨X, e, h⟩ := ones hb n
    have p := Nat.one_lt_two_pow (Nat.ne_of_gt hb)
    refine ⟨1 + 2 ^ b * X, ?_, fun i => ?_⟩
    · rw [Nat.mul_succ, Nat.pow_add, ← e, Nat.mul_add, Nat.add_mul, Nat.mul_left_comm, Nat.mul_comm (2 ^ b)]; omega
    · cases i with
      | zero => rw [dig_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p, ite_eq_left (Nat.succ_pos n)]
      | succ i => rw [dig_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt p, Nat.zero_add, h]; simp only [Nat.add_lt_add_iff_right]
/-- Every digit of the layout is 1 in `k.U`. -/
theorem dig_U (hb : 0 < k.b) (i : ℕ) : dig k.b k.U i = if i < k.m * (k.l + 1) then 1 else 0 := by
  obtain ⟨X, e, h⟩ := ones hb (k.m * (k.l + 1))
  have p := Nat.one_lt_two_pow (Nat.ne_of_gt hb)
  rw [U, Nat.one_shiftLeft, ← e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega), h]
/-- The mask `k.low c` has the `c` lowest bits of every digit set. -/
theorem dig_low (hb : 0 < k.b) {c : ℕ} (h : 2 ^ c - 1 < 2 ^ k.b) (i : ℕ) : dig k.b (k.low c) i = if i < k.m * (k.l + 1) then 2 ^ c - 1 else 0 := by
  have : Has k.b ⟨k.U, 1⟩ (dig k.b k.U) := fun _ i => ⟨rfl, by rw [dig_U hb]; split <;> simp⟩
  rw [low]; refine ((this.mul (2 ^ c - 1)) (by simpa only [V.mul, Nat.mul_one] using h) i).1.trans ?_
  dsimp only; rw [dig_U hb]; split <;> simp
/-- For any number `X`, every digit of the table `k.cut c X` is at most the table's bound, provided
that this bound fits in a digit. -/
theorem Has.cut (hb : 0 < k.b) (c X : ℕ) : Has k.b (k.cut c X) (dig k.b (k.cut c X).x) := fun q i =>
  ⟨rfl, by rw [Packed.cut, dig_and, dig_low hb q]; exact Nat.le_trans Nat.and_le_right (by split; exact Nat.le_refl _; exact Nat.zero_le _)⟩
/-- If the comparison `k.le u v` of two packed tables succeeds, then each digit `x i` of `u` is at
most the corresponding digit `y i` of `v`. -/
theorem Has.le (hb : 0 < k.b) (h : Has k.b u x) (h' : Has k.b v y) (q : k.le u v = true) (i : ℕ) : x i ≤ y i := by
  simp only [Packed.le, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at q
  obtain ⟨⟨⟨a, e⟩, c⟩, d⟩ := q
  have p : 2 ^ k.b = 2 * 2 ^ (k.b - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hb]
  have s := ((h.add (Has.cut hb (k.b - 1) (v.x - u.x))) (show u.c + (2 ^ (k.b - 1) - 1) < _ by omega) i).1
  rw [show (u.add (k.cut (k.b - 1) (v.x - u.x))).x = v.x by show u.x + ((v.x - u.x) &&& _) = _; rw [e]; omega, (h' d i).1] at s
  exact s ▸ Nat.le_add_right _ _
end ShannonKEM.NoiseLaw
