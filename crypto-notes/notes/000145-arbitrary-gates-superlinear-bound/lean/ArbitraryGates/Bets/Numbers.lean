import ArbitraryGates.Bets.Restriction
import ArbitraryGates.Function.StableSort
import Shared.LinearAlgebra.Logb

/-! # Sorting numbers sorts blocks (proof of Corollary 1.2)

Write each word of a block as one number, with its key in the highest digits, its index below that, and the word itself
in the lowest digits. Sorting these numbers sorts the block. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Superlinear
variable {W k l w L j s : ℕ}

theorem num_of_append (x : Word w) (y : Word k) : num (Fin.append x y) = num x + 2 ^ w * num y := by
  simp only [num, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, mul_sum,
    pow_add, mul_left_comm]

/-- The words of a block as numbers, with `l` digits for the index. -/
def asNumbers (l : ℕ) (key : Fin W → Word k) (word : Fin W → Word w) (i : Fin W) : Word (w + (l + k)) :=
  Fin.append (word i) (Fin.append (bin l i) (key i))

theorem sortNumbers_asNumbers (fits : W ≤ 2 ^ l) (key : Fin W → Word k) (word : Fin W → Word w) (p : Fin W)
    (c : Fin w) : sortNumbers W _ (asNumbers l key word) p (Fin.castAdd _ c) = sortBlock key word p c := by
  have digits {a a' b b' n : ℕ} (low : a < n) (high : b < b') : a + n * b < a' + n * b' := by
    linarith [Nat.mul_le_mul_left n (Nat.succ_le_of_lt high), Nat.mul_succ n b]
  have increasing : StrictMono fun p => num (asNumbers l key word (Tuple.sort (num ∘ key) p)) := fun p q lt => by
    simp only [asNumbers, num_of_append, num_bin ((Fin.is_lt _).trans_le fits)]
    refine digits (num_lt _) ?_
    rcases stableKey_lt_iff.1 (strictMono_stableKey key lt) with smaller | ⟨same, earlier⟩
    · exact digits ((Fin.is_lt _).trans_le fits) smaller
    · exact same ▸ Nat.add_lt_add_right earlier _
  rw [sortNumbers, sortBlock_eq_of_strictMono increasing]
  exact Fin.append_left _ _ c

/-- One copy of the circuit for each block. -/
theorem HasWires.blocks_of_numbers (h : HasWires (sortNumbers (blockLength L j) k) s)
    (long : wordLength L j + (addressLength L j + 1 + keyLength L j) ≤ k) (T : ℕ) :
    HasWires (sortBlocks L j T) (T * s) := by
  obtain ⟨l, room, rfl⟩ : ∃ l > addressLength L j, k = wordLength L j + (l + keyLength L j) :=
    ⟨k - wordLength L j - keyLength L j, by omega, by omega⟩
  have fits : blockLength L j ≤ 2 ^ l := Nat.pow_succ'.ge.trans (Nat.pow_le_pow_right two_pos room)
  refine (h.side_by_side (input := fun (t : Fin T) (x : Keys L j T × Words L j T) => asNumbers l (x.1 t) (x.2 t))
    (output := fun Y t p c => Y t p (Fin.castAdd _ c)) (fun t => by unfold asNumbers; fun_prop) (by fun_prop)
    fun x => ?_).mono (by simp)
  funext t p c
  exact sortNumbers_asNumbers fits _ _ p c

/-- The numbers are only a few times as long as the words, so they need as many wires for each bit. -/
theorem NeedsManyWires.numbers {n T : ℕ} {c : ℝ} (h : NeedsManyWires (sortBlocks L j T) n c) (base : 0 < L)
    (blocks : 0 < T) (fits : 3 * len (Words L j T) ≤ n) : ∃ l > 0,
    let k := (128 * L + 4) * l
    2 ^ l * k ≤ n ∧ ∀ s, HasWires (sortNumbers (2 ^ l) k) s → (2 ^ l * k : ℕ) * Real.logb 2 n ^ c ≤ s := by
  refine ⟨addressLength L j + 1, by omega, ?_⟩
  intro k
  have address : 0 < addressLength L j := Nat.pow_pos base
  have ⟨long, short⟩ : wordLength L j + (addressLength L j + 1 + keyLength L j) ≤ k ∧ k ≤ 3 * wordLength L j := by
    unfold k wordLength keyLength
    constructor <;> linarith [Nat.mul_le_mul_left L address, Nat.mul_le_mul_right (addressLength L j) base]
  have total : T * (blockLength L j * k) ≤ n :=
    le_trans (by lengths; linarith [Nat.mul_le_mul_left (T * blockLength L j) short]) fits
  rw [show 2 ^ (addressLength L j + 1) = blockLength L j from Nat.pow_succ']
  refine ⟨(Nat.le_mul_of_pos_left _ blocks).trans total, fun s wires => ?_⟩
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 blocks)
  rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul]
  have := Real.logb_natCast_nonneg one_le_two n
  exact le_trans (by gcongr) (h _ (wires.blocks_of_numbers long T))

end ArbitraryGates
