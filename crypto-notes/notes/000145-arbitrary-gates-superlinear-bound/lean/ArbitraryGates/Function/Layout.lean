import ArbitraryGates.Function.Parts

/-! # Writing a level into the control string (start of Section 7)

If we write log L and a level into the control string, the explicit functions become the sorting map and the sorting
form of that level. This takes no gates: each input bit is a constant or a bit of the keys, of X or of Z. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Superlinear Parts
variable {n L l j T W k w : ℕ}

namespace Parts

/-- Bit `p` of the input whose control string holds the numbers `l` and `j` and then the keys. The other two parts are
X and Z. -/
def layout (n l j : ℕ) (x : Blocks T W k × Blocks T W w × Blocks T W w) (p : ℕ) : F2 :=
  if p < fieldLength n then binDigit l p
  else if p < 2 * fieldLength n then binDigit j (p - fieldLength n)
  else if p < partLength n then writeBlocks x.1 (p - 2 * fieldLength n)
  else if p < 2 * partLength n then writeBlocks x.2.1 (p - partLength n)
  else writeBlocks x.2.2 (p - 2 * partLength n)

theorem isProj_layout (n l j p : ℕ) : IsProj fun x : Blocks T W k × Blocks T W w × Blocks T W w => layout n l j x p :=
  .ite _ (.const _) <| .ite _ (.const _) <| .ite _ ((isProj_writeBlocks _).comp IsProj.id.fst) <|
    .ite _ ((isProj_writeBlocks _).comp IsProj.id.snd.fst) ((isProj_writeBlocks _).comp IsProj.id.snd.snd)

/-- If there is room for everything, it can all be read back. -/
theorem read_layout {s : Blocks T W k} {X Z : Blocks T W w} {x : Word n} (hx : ∀ p, x p = layout n l j (s, X, Z) p)
    (parts : 3 * partLength n ≤ n) (keys : 2 * fieldLength n + T * W * k ≤ partLength n)
    (words : T * W * w ≤ partLength n) :
    header x = (bin _ l, bin _ j) ∧ readBlocks x (2 * fieldLength n) = s ∧ readBlocks x (partLength n) = X ∧
      readBlocks x (2 * partLength n) = Z := by
  have read {p : ℕ} (inside : p < n) : bitAt x p = layout n l j (s, X, Z) p := (dite_eq_left inside).trans (hx _)
  refine ⟨Prod.ext (funext fun i => ?_) (funext fun i => ?_), ?_, ?_, ?_⟩
  · exact (read (by omega)).trans (ite_eq_left i.2)
  · refine (read (by omega)).trans ?_
    rw [layout, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    rfl
  all_goals
    funext t i c
    have := position_lt t i c
    simp (disch := omega) only [readBlocks, read, layout, ite_eq_right, ite_eq_left, Nat.add_sub_cancel_left, writeBlocks_position]

end Parts

/-- Every level that is short enough is a restriction of the explicit functions, with ν bits of words. -/
theorem exists_layout (power : L.isPowerOfTwo) (base : 2 ≤ L) (level : 1 ≤ j)
    (fits : 4 * addressLength L j ≤ Nat.log 2 (n / 3)) :
    ∃ T ≥ 1, len (Words L j T) = partLength n ∧
      ∃ input : Keys L j T × Words L j T × Words L j T → Word n, IsProj input ∧ ∀ s X Z,
        readBlocks (sortingMap n (input (s, X, Z))) 0 = sortBlocks L j T (s, X) ∧
        sortingParity n (input (s, X, Z)) = sortingForm L j T (s, X, Z) := by
  have allowed : Allowed n L j := ⟨base, level, fits⟩
  have words := allowed.words_fill power
  have keys := allowed.keys_fit power
  have short := lt_addressLength (j := j) base
  have field : fieldLength n < 2 ^ fieldLength n := Nat.lt_two_pow_self
  obtain ⟨l, hL⟩ := power
  have := Nat.lt_two_pow_self (n := l)
  refine ⟨blockCount n L j, Nat.pos_of_ne_zero fun zero => by simp only [zero, Nat.zero_mul] at words; omega,
    by rw [← words]; lengths; ring, fun x p => layout n l j x p, .pi fun p => isProj_layout n l j p, fun s X Z => ?_⟩
  dsimp only
  generalize hx : (fun p : Fin n => layout n l j (s, X, Z) p) = x
  obtain ⟨readHeader, readKeys, readX, readZ⟩ :=
    read_layout (congrFun hx.symm) (three_parts_le (three_le (by omega))) keys words.le
  have sorted (p) : sortingMap n x p = writeBlocks (sortBlocks L j _ (s, X)) p := by
    rw [sortingMap_eq, readHeader, num_bin (by omega), num_bin (by omega), ← hL, sortAtLevel, ite_eq_left allowed, readKeys,
      readX]
  constructor
  · funext t i c
    rw [readBlocks, Nat.zero_add, bitAt, dite_eq_left (words ▸ position_lt t i c), sorted, writeBlocks_position]
  · simp only [sortingParity, sortingForm, sorted, ← readZ]
    exact sum_writeBlocks_mul words.le _ fun p => bitAt x (2 * partLength n + p)

end ArbitraryGates
