import ArbitraryGates.Definitions
import Superlinear.Gates.Numbers

/-! # The parts of the explicit map

Reading and writing blocks is mere wiring, and each undoes the other. If the control string names a level that is short
enough, its blocks fill the part X of the input exactly, and their keys fit into the control string. -/

noncomputable section
namespace ArbitraryGates.Parts
open Complexity Finset Superlinear
variable {n T W k L j : ℕ}

/-! ## Reading and writing blocks -/

theorem position_lt (t : Fin T) (i : Fin W) (c : Fin k) : position t i c < T * W * k :=
  lt_of_eq_of_lt (by simp only [position, finProdFinEquiv_apply_val]; ring)
    (finProdFinEquiv (finProdFinEquiv (t, i), c)).2

theorem position_eq_iff {t t' : Fin T} {i i' : Fin W} {c c' : Fin k} :
    position t i c = position t' i' c' ↔ c = c' ∧ i = i' ∧ t = t' := by
  have digits {m a a' : ℕ} {b b' : Fin m} : a * m + b = a' * m + b' ↔ b = b' ∧ a = a' := by
    refine ⟨fun same => ?_, fun h => by rw [h.1, h.2]⟩
    obtain rfl : b = b' := Fin.ext (by rw [← Nat.mul_add_mod_of_lt (a := a) b.2, same, Nat.mul_add_mod_of_lt b'.2])
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right b.pos (Nat.add_right_cancel same)⟩
  rw [position, position, digits, digits, Fin.val_inj]

theorem writeBlocks_position (Y : Blocks T W k) (t : Fin T) (i : Fin W) (c : Fin k) :
    writeBlocks Y (position t i c) = Y t i c := by
  simp only [writeBlocks, position_eq_iff, ite_and, sum_ite_eq', mem_univ, ite_true]

/-- An inner product with written blocks is a sum over their bits. -/
theorem sum_writeBlocks_mul (room : T * W * k ≤ n) (Y : Blocks T W k) (g : ℕ → F2) :
    ∑ p : Fin n, writeBlocks Y p * g p = ∑ t, ∑ i, ∑ c, Y t i c * g (position t i c) := by
  rw [Fin.sum_univ_eq_sum_range fun p => writeBlocks Y p * g p]
  simp only [writeBlocks, sum_mul]
  refine sum_comm.trans (sum_congr rfl fun t _ => sum_comm.trans (sum_congr rfl fun i _ => ?_))
  refine sum_comm.trans (sum_congr rfl fun c _ => ?_)
  simp [(position_lt t i c).trans_le room]

theorem isProj_writeBlocks (p : ℕ) : IsProj fun Y : Blocks T W k => writeBlocks Y p := by
  by_cases inside : ∃ (t : Fin T) (i : Fin W) (c : Fin k), position t i c = p
  · obtain ⟨t, i, c, rfl⟩ := inside
    simp only [writeBlocks_position]
    fun_prop
  · simp only [not_exists] at inside
    simp only [writeBlocks, inside, ite_false]
    exact .const _

theorem isProj_bitAt (p : ℕ) : IsProj fun x : Word n => bitAt x p := by
  unfold bitAt
  split_ifs
  exacts [.apply _, .const _]

theorem isProj_readBlocks (start : ℕ) : IsProj fun x : Word n => (readBlocks x start : Blocks T W k) :=
  fun q => isProj_bitAt (start + position q.1 q.2.1 q.2.2.1) ()

/-! ## The levels that an input may name -/

/-- The paper's log ν, the number of bits on which log L and the level are written. -/
abbrev fieldLength (n : ℕ) : ℕ := Nat.log 2 (n / 3)

/-- The level is short enough for inputs of `n` bits. -/
abbrev Allowed (n L j : ℕ) : Prop := 2 ≤ L ∧ 1 ≤ j ∧ 4 * addressLength L j ≤ fieldLength n

/-- The number of blocks in the part X. -/
def blockCount (n L j : ℕ) : ℕ := partLength n / (blockLength L j * wordLength L j)

/-- What the explicit map does if its control string names this level. -/
def sortAtLevel (n L j : ℕ) (x : Word n) (p : Fin (partLength n)) : F2 :=
  if Allowed n L j then
    writeBlocks (sortBlocks L j (blockCount n L j) (readBlocks x (2 * fieldLength n), readBlocks x (partLength n))) p
  else 0

/-- The beginning of the control string: log L and the level, in binary. -/
def header (x : Word n) : Word (fieldLength n) × Word (fieldLength n) :=
  (fun i => bitAt x i, fun i => bitAt x (fieldLength n + i))

theorem sortingMap_eq (x : Word n) : sortingMap n x = sortAtLevel n (2 ^ num (header x).1) (num (header x).2) x := rfl

theorem three_le (pos : 0 < fieldLength n) : 3 ≤ n :=
  Nat.le_of_not_lt fun small => by simp [fieldLength, Nat.div_eq_of_lt small] at pos

theorem three_parts_le (large : 3 ≤ n) : 3 * partLength n ≤ n := by
  have : partLength n ≤ n / 3 := Nat.pow_log_le_self 2 (by omega)
  omega

theorem lt_addressLength (base : 2 ≤ L) : L ≤ addressLength L j ∧ 15 + j < addressLength L j :=
  ⟨Nat.le_self_pow (by omega) L, Nat.lt_pow_self base⟩

/-- The blocks fill ν bits exactly. -/
theorem Allowed.words_fill (h : Allowed n L j) (power : L.isPowerOfTwo) :
    blockCount n L j * blockLength L j * wordLength L j = partLength n := by
  obtain ⟨l, hL⟩ := power
  obtain ⟨e, hb⟩ : ∃ e, addressLength L j = 2 ^ e := ⟨l * (15 + j), by rw [addressLength, hL, pow_mul]⟩
  have size : blockLength L j * wordLength L j = 2 ^ (addressLength L j + 8 + l + e) := by
    rw [pow_add, pow_add, pow_add, ← hL, ← hb, blockLength, wordLength]
    ring
  have := lt_addressLength (j := j) h.1
  have := Nat.lt_two_pow_self (n := l)
  have := Nat.lt_two_pow_self (n := e)
  have short := h.2.2
  rw [mul_assoc, blockCount, size]
  exact Nat.div_mul_cancel (pow_dvd_pow 2 (show _ ≤ fieldLength n by omega))

/-- The control string has room for the two numbers and the keys. -/
theorem Allowed.keys_fit (h : Allowed n L j) (power : L.isPowerOfTwo) :
    2 * fieldLength n + blockCount n L j * blockLength L j * keyLength L j ≤ partLength n := by
  have keys : 4 * (blockCount n L j * blockLength L j * keyLength L j) ≤ partLength n := by
    rw [← h.words_fill power, mul_left_comm, keyLength, wordLength, ← mul_assoc 4]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have := lt_addressLength (j := j) h.1
  obtain ⟨m, hm⟩ : ∃ m, fieldLength n = m + 2 := ⟨fieldLength n - 2, by omega⟩
  have : partLength n = 2 ^ m * 4 := (congrArg (2 ^ ·) hm).trans (pow_add 2 m 2)
  have := Nat.lt_two_pow_self (n := m)
  omega

end ArbitraryGates.Parts
