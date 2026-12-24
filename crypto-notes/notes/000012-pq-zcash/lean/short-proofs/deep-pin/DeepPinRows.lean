import DeepPinRowBounds
/-! The parameter sets of the deep pin, named r_TARGET_BUDGET_ν: pin and projection errors at most 2^-129 or 2^-257, no grinding. The computable bound is looser than the full sum, so some sets carry a slightly larger t than the full sum needs. -/
namespace DeepPin
open LigeroProximity (ch)
set_option maxRecDepth 100000

/-- Binomials by the recurrence in k, which keeps the intermediate numbers small. -/
def chRec (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chRec n k * (n - k) / (k + 1)
lemma ch_eq_chRec : ch = chRec := by
  funext n k
  rw [ch_eq]
  induction k with
  | zero => exact n.choose_zero_right
  | succ k ih => rw [chRec, ← ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ k.succ_pos]
/-- Evaluates the hypothesis of row_of, one inequality at a time. -/
local macro "row_check" : tactic => `(tactic| (
  unfold HC LC SC NmC NcC wb
  rw [ch_eq_chRec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel))

theorem r_128_26_17 : RowU 129 129 1048576 24 2 75 114 37 99 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [5, 3, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_26_17
theorem r_128_26_20 : RowU 129 129 1048576 20 2 390 693 171 447 6 3 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [7, 5, 3, 1] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_26_20
theorem r_128_26_22 : RowU 129 129 524288 20 2 864 1173 302 841 6 3 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [6, 5, 3, 1] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_26_22
theorem r_128_26_25 : RowU 129 129 262144 18 2 3780 5551 897 2629 7 3 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [7, 5, 4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_26_25
theorem r_128_32_17 : RowU 129 129 134217728 28 2 80 135 53 129 4 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [5, 3, 1] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_17
theorem r_128_32_18 : RowU 129 129 16777216 24 2 100 170 64 157 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [6, 4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_18
theorem r_128_32_19 : RowU 129 129 33554432 25 2 180 336 106 259 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [5, 4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_19
theorem r_128_32_20 : RowU 129 129 33554432 25 2 210 336 122 302 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [5, 4, 2] (22 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_20
theorem r_128_32_21 : RowU 129 129 16777216 24 2 420 868 208 526 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [6, 4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_21
theorem r_128_32_22 : RowU 129 129 16777216 24 2 570 868 280 720 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [6, 4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_22
theorem r_128_32_23 : RowU 129 129 8388608 23 2 945 1487 412 1088 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [6, 4, 2] (18 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_23
theorem r_128_32_24 : RowU 129 129 16777216 24 2 1380 2973 564 1492 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [6, 4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_24
theorem r_128_32_25 : RowU 129 129 8388608 23 2 2030 3878 757 2052 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [6, 4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_25
theorem r_128_32_26 : RowU 129 129 4194304 22 2 2975 4068 1050 2923 5 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [6, 4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_26
theorem r_128_32_27 : RowU 129 129 4194304 22 2 4715 7761 1468 4149 6 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [6, 4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_32_27
theorem r_256_32_20 : RowU 257 257 67108864 27 2 405 859 205 524 9 4 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [9, 7, 6, 4, 2] (31 / 2 ^ 263) (1 / 2 ^ 263) (103 / 100) (by row_check)
#print axioms r_256_32_20
theorem r_256_32_22 : RowU 257 257 33554432 25 2 880 1752 408 1058 10 5 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [10, 8, 6, 5, 3, 1] (29 / 2 ^ 263) (1 / 2 ^ 263) (103 / 100) (by row_check)
#print axioms r_256_32_22
theorem r_256_32_24 : RowU 257 257 16777216 24 2 1800 2603 755 2028 10 5 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [10, 9, 7, 5, 3, 1] (21 / 2 ^ 263) (1 / 2 ^ 263) (103 / 100) (by row_check)
#print axioms r_256_32_24
theorem r_256_32_25 : RowU 257 257 16777216 25 2 2880 4148 1062 2944 10 5 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [10, 8, 6, 4, 3, 1] (31 / 2 ^ 263) (1 / 2 ^ 263) (103 / 100) (by row_check)
#print axioms r_256_32_25
theorem r_256_32_26 : RowU 257 257 8388608 23 2 4455 6435 1537 4302 11 5 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [11, 9, 7, 5, 4, 2] (31 / 2 ^ 263) (1 / 2 ^ 263) (103 / 100) (by row_check)
#print axioms r_256_32_26
theorem r_256_32_27 : RowU 257 257 8388608 23 2 6545 8788 2147 6097 11 5 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [11, 9, 7, 5, 4, 2] (27 / 2 ^ 263) (1 / 2 ^ 263) (103 / 100) (by row_check)
#print axioms r_256_32_27
theorem r_128_38_17 : RowU 129 129 1073741824 32 2 56 97 39 95 4 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [4, 2, 1] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_38_17
theorem r_128_38_20 : RowU 129 129 4294967296 35 2 225 377 127 318 3 1 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [4, 2] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_38_20
theorem r_128_38_22 : RowU 129 129 268435456 28 2 384 614 220 542 4 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [5, 3, 1] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_38_22
theorem r_128_38_25 : RowU 129 129 134217728 27 2 1512 2663 701 1819 4 2 :=
  row_of _ _ _ _ _ _ _ _ _ _ _ _ _ [5, 3, 1] (31 / 2 ^ 135) (1 / 2 ^ 135) (103 / 100) (by row_check)
#print axioms r_128_38_25
end DeepPin
