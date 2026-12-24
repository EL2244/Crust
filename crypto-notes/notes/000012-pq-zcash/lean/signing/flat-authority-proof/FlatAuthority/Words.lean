import FlatAuthority.Relation
import BlakeMatrices.Field
/-! Facts about the words cov, u and p. -/
namespace SealedCell.Flat
open TowerField Leaf

theorem word_bit (f : Nat → Bool) (i : Nat) : ∀ n, (word f n).getLsbD i = (decide (i < n) && decide (i < 64) && f i)
  | 0 => by simp [word]
  | n+1 => by
    rw [word, BitVec.getLsbD_xor, word_bit f i n]
    by_cases h : i = n
    · subst h; cases f i <;> simp
    · have : (if f n then 1#64 <<< n else 0 : K).getLsbD i = false := by
        split <;> simp; omega
      have e : (i < n + 1) = (i < n) := by simp; omega
      simp only [this, e, Bool.xor_false]

theorem xt_eq (a : K) : xt a = kmul 2#64 a :=
  iK_inj (by rw [iK_mul]; exact (io_xt _ k2 (root_adj fK dvd_rfl) a).trans (by rw [iK, io_two]; rfl))

theorem xt_low {a : K} (h : a.getLsbD 63 = false) : xt a = a <<< 1 := by unfold xt; rw [h]; simp

theorem kmul_pow {a : K} (h : ∀ i, 32 ≤ i → a.getLsbD i = false) : ∀ k ≤ 32, kmul a (1#64 <<< k) = a <<< k
  | 0, _ => by simp
  | k+1, l => by
    have e : 1#64 <<< (k+1) = kmul 2#64 (1#64 <<< k) := by
      rw [← xt_eq, xt_low (by simp; omega), BitVec.shiftLeft_add]
    rw [e, ← kmul_assoc, kmul_comm a, kmul_assoc, kmul_pow h k (by omega), ← xt_eq,
      xt_low (by rw [BitVec.getLsbD_shiftLeft, h (63 - k) (by omega), Bool.and_false]), BitVec.shiftLeft_add]

/-- For a mask below 2^32, mask * (1 + 2^32) is two copies of the mask side by side. -/
theorem twice_bit {a : K} (h : ∀ i, 32 ≤ i → a.getLsbD i = false) {i : Nat} (l : i < 32) :
    (kmul a 0x100000001).getLsbD i = a.getLsbD i ∧ (kmul a 0x100000001).getLsbD (i + 32) = a.getLsbD i := by
  rw [show (0x100000001 : K) = 1#64 ^^^ 1#64 <<< 32 by decide, kmul_xor, kmul_one, kmul_pow h 32 (by omega)]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h (i + 32) (by omega), Nat.add_sub_cancel]
  simp [l, show i + 32 < 64 by omega]

variable {E : Env} (w : Wit)
theorem u_bit {i j : Nat} (l : Bool) (h : i < 32) : (w.u j).getLsbD (i + 32 * l.toNat) = w.e i l j := by
  rw [Wit.u, word_bit]; cases l <;> simp [h, show i < 64 by omega, show i + 32 < 64 by omega]

theorem u_zero {j : Nat} (h : ∀ i < 32, ∀ l, w.e i l j = false) : w.u j = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases g : b < 32
  · simpa [h b g] using u_bit w (j := j) false g
  · have := u_bit w (j := j) true (show b - 32 < 32 by omega)
    rw [h _ (by omega), show b - 32 + 32 * true.toNat = b by simp; omega] at this; simpa using this

theorem xorD_Z (x : Dg) : Cell.xorD x Z = x ∧ Cell.xorD Z x = x := by simp [Cell.xorD, Z]

theorem p_eq {i l} (b : w.beta i) : ∀ r, w.p E i l r = if (w.ptr i l).val < r then (w.c (w.ptr i l).val).pol E else Z
  | 0 => by simp [Wit.p]
  | r+1 => by
    rw [Wit.p, p_eq b r]
    by_cases h : (w.ptr i l).val = r
    · simp [Wit.e, b, h, xorD_Z]
    · have : ((w.ptr i l).val < r + 1) = ((w.ptr i l).val < r) := by simp; omega
      simp [Wit.e, h, xorD_Z, this]
end SealedCell.Flat
