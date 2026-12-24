import ShannonKEM.DecryptionFailures.PackedTables.Digits
import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.Conditions
/-! The layout of the coarse computation. A packed table has one block for each noise weight, and
each block has one digit for each interval whose probability is bounded. A *column* is thus a
function of the noise weight. This file says what the operations that move between blocks do to the
entries. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Packed Counting
variable {k : Packed} {u P F W : V} {x p f w ix : ℕ → ℕ} {a e o Q T j c ka : ℕ} {go : V → Bool}
/-- Column `c` of a table, as a function of the noise weight `v`. -/
def column (k : Packed) (x : ℕ → ℕ) (c v : ℕ) : ℚ := x (k.m * v + c)
theorem at_succ (v : ℕ) : k.m * (v + 1) + c = k.m + (k.m * v + c) := by rw [Nat.mul_succ]; omega
theorem at_lt (hc : c < k.m) {v l : ℕ} (h : v < l) : k.m * v + c < k.m * l := by have := Nat.mul_le_mul_left k.m (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega
/-- The entries of `pad`. -/
def pd (k : Packed) (i : ℕ) : ℕ := if i < k.m * k.l then 0 else dig k.b (k.cut k.c k.blk).x (i - k.m * k.l)
/-- The entries of `next`. -/
def nx (k : Packed) (x : ℕ → ℕ) (i : ℕ) : ℕ := x (k.m + i) + dig k.b (k.cut k.c ((k.pad.x >>> 1 &&& k.low k.c) + 64 * k.U)).x i
/-- The padding is zero before the last weight. -/
theorem pd_zero (hc : c < k.m) {v : ℕ} (h : v < k.l) : pd k (k.m * v + c) = 0 := ite_eq_left (at_lt hc h)
/-- A comparison with the next block, padded, shows that a column is nondecreasing. -/
theorem rising (hc : c < k.m) (h : ∀ i, x i ≤ x (k.m + i) + pd k i) {v : ℕ} : ∀ d, v + d ≤ k.l → x (k.m * v + c) ≤ x (k.m * (v + d) + c)
  | 0, _ => Nat.le_refl _
  | d + 1, q => by have := h (k.m * (v + d) + c); rw [pd_zero hc (show v + d < _ from q), ← at_succ] at this; exact Nat.le_trans (rising hc h d (by omega)) this
/-- If no entry is below the one in the next block, a column is greatest at weight 0. -/
theorem falling (h : ∀ i, x (k.m + i) ≤ x i) : ∀ v, x (k.m * v + c) ≤ x c
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | v + 1 => by rw [at_succ]; exact Nat.le_trans (h _) (falling h v)
variable (hb : 0 < k.b)
include hb
theorem Has.pad : Has k.b k.pad (pd k) := (Has.cut hb _ _).shl _
theorem Has.next (h : Has k.b u x) : Has k.b (k.next u) (nx k x) := (h.shr k.m).add (.cut hb _ _)
theorem Has.room (h : Has k.b u x) : Has k.b (k.room u) fun i => nx k x (k.m + i) + pd k i := ((h.next hb).shr k.m).add (.pad hb)
/-- The operation `idx` multiplies each entry by a fixed factor. That this factor is the noise
weight is checked by the computation itself. -/
theorem index : ∃ ix : ℕ → ℕ, ∀ u x, Has k.b u x → Has k.b (k.idx u) fun i => ix i * x i := by
  unfold Packed.idx
  induction 8 with
  | zero => exact ⟨fun _ => 0, fun _ _ _ => by simp only [Nat.zero_mul]; exact .nil⟩
  | succ r ih =>
    obtain ⟨ix, ih⟩ := ih
    obtain ⟨Z, hZ⟩ : ∃ Z, k.bit (7 - r) = (2 ^ k.b - 1) * (Z &&& k.U) := ⟨_, rfl⟩
    have z (i) : dig k.b (Z &&& k.U) i ≤ 1 := by rw [dig_and, dig_U hb]; exact Nat.le_trans Nat.and_le_right (by split <;> simp)
    have y := Has.mul (u := ⟨Z &&& k.U, 1⟩) (fun _ i => ⟨rfl, z i⟩) (2 ^ k.b - 1) (by have := Nat.two_pow_pos k.b; simp only [V.mul]; omega)
    refine ⟨fun i => 2 * ix i + dig k.b (Z &&& k.U) i, fun u x h => ?_⟩
    simp only [Nat.add_mul, Nat.mul_assoc]
    refine ((ih u x h).mul 2).add (v := ⟨u.x &&& k.bit (7 - r), u.c⟩) fun q i => ?_
    have := z i
    have y : dig k.b ((2 ^ k.b - 1) * (Z &&& k.U)) i = (2 ^ k.b - 1) * dig k.b (Z &&& k.U) i := (y i).1
    dsimp only
    rw [dig_and, hZ, y, ← (h q i).1]
    have l := (h q i).1 ▸ (h q i).2
    generalize dig k.b (Z &&& k.U) i = s at *
    rcases s with _ | _ | s
    · simp
    · rw [Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (dig_lt ..)]; exact ⟨rfl, l⟩
    · omega
end ShannonKEM.NoiseLaw
