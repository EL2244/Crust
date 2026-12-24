import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Computation
import ShannonKEM.DecryptionFailures.PackedTables.Digits
/-! This file reasons about natural numbers that pack many values as digits in base `2 ^ k.b`, and
shows that addition and multiplication by a constant act digit by digit as long as the digits stay
small enough. Under such bounds, `le_ok` shows that a successful packed comparison gives the
inequality for each of the `k.m` digits, and `quo_ok` shows that a successful packed division gives,
in each of these digits, the difference of the two operands divided by `2 ^ σ`, too small by at most
one. -/
noncomputable section
namespace ShannonKEM.Slots.Taylor
open NoiseLaw hiding force force_eq
open NoiseLaw.Packed
variable {k : P} {j x y n n' r r' : ℕ}
theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl
theorem and_iff {x y : Bool} : (@Bool.rec (fun _ => Bool) false y x = true) = (x = true ∧ y = true) := by cases x <;> simp
/-- Digit `j` exists, and a digit has more than 12 bits of room above a value. -/
def Ok (k : P) (j : ℕ) : Prop := j < k.m ∧ 3 < k.w ∧ k.w + 12 < k.b
/-- Provided that `Ok k j` holds and `n ≤ k.H`, all digits of `x` in base `2 ^ k.b` are at most
`n * (2 ^ k.w - 1)`, and digit `j` is `r`. -/
class S (k : P) (j x : ℕ) (n r : outParam ℕ) : Prop where
  h : Ok k j → n ≤ k.H → (∀ i, dig k.b x i ≤ n * (2 ^ k.w - 1)) ∧ dig k.b x j = r
/-- There is room to add 4096 values. -/
theorem Ok.big (o : Ok k j) (h : n ≤ 4096) : n ≤ k.H := Nat.le_trans h (Nat.pow_le_pow_right (n := 2) (i := 12) (by decide) (show _ ≤ k.b - k.w - 1 by have := o.2.2; omega))
theorem Ok.two (o : Ok k j) : 2 ^ k.w = 2 * 2 ^ (k.w - 1) ∧ 2 ^ (k.w - 1) = 2 * 2 ^ (k.w - 2) ∧ 4 ≤ 2 ^ (k.w - 2) ∧ 2 ^ k.b = 2 * 2 ^ (k.b - 1) := by
  obtain ⟨-, a, b⟩ := o
  have e (i j) (h : i = j + 1) : 2 ^ i = 2 * 2 ^ j := by rw [h, Nat.pow_succ']
  exact ⟨e _ _ (by omega), e _ _ (by omega), Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega), e _ _ (by omega)⟩
/-- A sum of at most `k.H` values stays below the highest bit of a digit. -/
theorem Ok.room (o : Ok k j) (h : n ≤ k.H) : n * (2 ^ k.w - 1) < 2 ^ (k.b - 1) := by
  rw [show k.b - 1 = k.b - k.w - 1 + k.w by have := o.2.2; omega, Nat.pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt h (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)
/-- The bound on the digits may be raised. -/
theorem S.up [h : S k j x n r] (e : n ≤ n') : S k j x n' r := ⟨fun o q => have h := h.h o (Nat.le_trans e q); ⟨fun i => Nat.le_trans (h.1 i) (Nat.mul_le_mul_right _ e), h.2⟩⟩
/-- A sum of at most four values, described by its own digit `j`. -/
theorem S.own [h : S k j x n r] (o : Ok k j) (e : n ≤ 4 := by decide) : S k j x 4 (dig k.b x j) ∧ dig k.b x j = r :=
  ⟨⟨fun o q => ⟨((h.up e).h o q).1, rfl⟩⟩, (h.h o (o.big (by omega))).2⟩
instance S.nil : S k j 0 0 0 := ⟨fun _ _ => ⟨fun i => by rw [dig_nil]; omega, dig_nil _⟩⟩
instance S.add [h : S k j x n r] [h' : S k j y n' r'] : S k j (x.add y) (n + n') (r + r') := ⟨fun o q => by
  have a := h.h o (by omega); have b := h'.h o (by omega)
  have e (i) := dig_add (b := k.b) i x y fun i => by have := a.1 i; have := b.1 i; have := o.room q; have := o.two; rw [Nat.add_mul] at *; omega
  exact ⟨fun i => by rw [Nat.add_mul, Nat.add_eq, e]; exact Nat.add_le_add (a.1 i) (b.1 i), by rw [Nat.add_eq, e, a.2, b.2]⟩⟩
instance S.mul [h : S k j x n r] {c : ℕ} : S k j (c.mul x) (c * n) (c * r) := by
  induction c with
  | zero => simp only [Nat.mul_eq, Nat.zero_mul]; exact .nil
  | succ c ih => simp only [Nat.mul_eq, Nat.succ_mul]; exact S.add (h := ih)
/-- Multiplying by `k.U` copies a number into every digit. -/
theorem dig_all (o : Ok k j) (h : x < 2 ^ k.b) (i : ℕ) : dig k.b (x.mul k.U) i = if i < k.m then x else 0 := by
  have e (i) : dig k.b k.U i = if i < k.m then 1 else 0 := (dig_U (k := ⟨k.b, k.m, 0, 0, 0⟩) (show 0 < k.b by have := o.2.2; omega) i).trans (by simp)
  have : NoiseLaw.Has k.b ⟨k.U, 1⟩ (dig k.b k.U) := fun _ i => ⟨rfl, by rw [e]; split <;> simp⟩
  refine ((this.mul x) (by simpa only [V.mul, Nat.mul_one] using h) i).1.trans ?_
  dsimp only; rw [e]; split <;> simp
/-- A constant in every digit. -/
theorem S.all (h : Ok k j → x ≤ n * (2 ^ k.w - 1)) : S k j (x.mul k.U) n x := ⟨fun o q => by
  have e := dig_all o (x := x) (by have := h o; have := o.room q; have := o.two; omega)
  exact ⟨fun i => by rw [e]; split; exact h o; omega, by rw [e, ite_eq_left o.1]⟩⟩
instance S.cu : S k j (k.cu n) n (n * 2 ^ (k.w - 1)) := S.all fun o => Nat.mul_le_mul_left n (by have := o.two; show 2 ^ (k.w - 1) ≤ _; omega)
/-- A mask reduces every digit modulo `2 ^ r`. -/
theorem dig_cut (o : Ok k j) (h : r ≤ k.b) (i : ℕ) : dig k.b (x.land (k.low r)) i = if i < k.m then dig k.b x i % 2 ^ r else 0 := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  have := Nat.two_pow_pos r
  rw [Nat.land_eq, dig_and, P.low, Nat.sub_eq, dig_all o (show 2 ^ r - 1 < _ by omega)]
  split; exact Nat.and_two_pow_sub_one_eq_mod ..; exact Nat.and_zero _
theorem cut_lt (o : Ok k j) (h : r ≤ k.b) (i : ℕ) : dig k.b (x.land (k.low r)) i < 2 ^ r := by
  rw [dig_cut o h]; split; exact Nat.mod_lt _ (Nat.two_pow_pos r); exact Nat.two_pow_pos r
/-- After a mask of at most `w` bits, any number is a table of values. -/
theorem S.low (h : r ≤ k.w) : S k j (x.land (k.low r)) 1 (dig k.b (x.land (k.low r)) j) := ⟨fun o _ => ⟨fun i => by
  have := cut_lt (x := x) o (show r ≤ _ by have := o.2.2; omega) i; have := Nat.pow_le_pow_right (n := 2) (by decide) h; omega, rfl⟩⟩
instance S.cut : S k j (k.cut x) 1 (dig k.b (k.cut x) j) := S.low (Nat.le_refl _)
/-- If `fits` succeeds, the subtraction acts digit by digit, and its result has at most `s` bits. -/
theorem fits_ok {s} [h : S k j x n r] [h' : S k j y n' r'] (o : Ok k j) (q : k.fits s x y = true) (e : s < k.b) (a : n ≤ k.H) (b : n' ≤ k.H) :
    dig k.b (y - x) j < 2 ^ s ∧ r + dig k.b (y - x) j = r' := by
  simp only [P.fits, and_iff, Nat.ble_eq, Nat.beq_eq, Nat.sub_eq] at q
  have c (i) : dig k.b (y - x) i < 2 ^ s := by rw [← q.2]; exact cut_lt o (by omega) i
  refine ⟨c j, ?_⟩
  rw [← (h.h o a).2, ← (h'.h o b).2, ← dig_add, Nat.add_sub_cancel' q.1]
  intro i
  have := (h.h o a).1 i; have := c i; have := o.room a; have := o.two; have := Nat.pow_le_pow_right (n := 2) (by decide) (show s ≤ k.b - 1 by omega); omega
/-- A successful comparison holds in digit `j`. -/
theorem le_ok [S k j x n r] [S k j y n' r'] (o : Ok k j) (q : k.le x y = true) (a : n ≤ 4096 ∧ n' ≤ 4096 := by decide) : (r : ℚ) ≤ r' :=
  Rat.natCast_le_natCast.2 (by have := fits_ok o q (show k.b - 1 < _ by have := o.2.2; omega) (o.big a.1) (o.big a.2); omega)
/-- A successful division gives in digit `j` the difference over `2 ^ σ`, rounded down. -/
theorem quo_ok {σ go} [S k j x n r] [S k j y n' r'] (o : Ok k j) (q : k.quo σ x y go = true) (e : σ + k.w < k.b) (a : n ≤ k.H) (b : n' ≤ k.H) :
    ∃ z, go (k.cut z) = true ∧ (2 : ℚ) ^ σ * dig k.b (k.cut z) j + r' ≤ r ∧ r ≤ (2 : ℚ) ^ σ * dig k.b (k.cut z) j + r' + 2 ^ σ := by
  rw [P.quo, and_iff] at q
  obtain ⟨c, d⟩ := fits_ok o q.1 e b a
  have f : dig k.b (k.cut ((x - y) >>> σ)) j = dig k.b (x - y) j / 2 ^ σ := by
    rw [P.cut, dig_cut o (by omega), ite_eq_left o.1, ← Nat.mod_eq_of_lt c, dig, dig, Nat.add_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt e)),
      Nat.pow_add, Nat.mod_mul_right_div_self, ← Nat.shiftRight_add, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ σ]
  have g := Nat.mul_div_le (dig k.b (x - y) j) (2 ^ σ)
  have h := Nat.lt_mul_div_succ (dig k.b (x - y) j) (Nat.two_pow_pos σ)
  rw [← f] at g h
  refine ⟨(x - y) >>> σ, q.2, ?_, ?_⟩ <;> norm_cast <;> rw [Nat.mul_succ] at h <;> omega
end ShannonKEM.Slots.Taylor
