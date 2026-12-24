import Standards.Fips202.Lemmas
import Theorems.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! FIPS 202, sections 2.3 and 3.1 to 3.4: the examples, and the effects that the text states. -/
namespace Standards.Fips202
variable {b : ℕ}

/-! ## 2.3 -/

theorem example_index : ([1, 0, 1, 0, 0, 0] : Bits)[2] = 1 := rfl
theorem example_Trunc : Trunc 2 [1, 0, 1, 0, 0] = #v[1, 0] := rfl
theorem example_xor : (#v[1, 1, 0, 0] ^^^ #v[1, 0, 1, 0] : Vector Bool 4) = #v[0, 1, 1, 0] := by
  decide +kernel
theorem example_append : ([1, 1, 0, 0, 1] ++ [0, 1, 0] : Bits) = [1, 1, 0, 0, 1, 0, 1, 0] := rfl
theorem example_mod : 11 mod 5 = 1 ∧ -11 mod 5 = 4 := by decide
/-- `⌈3.2⌉ = 4` and `⌈6⌉ = 6`. No algorithm takes the ceiling of a negative number. -/
theorem example_ceil : ceilDiv 32 10 = 4 ∧ ceilDiv 6 1 = 6 := by decide
theorem example_min : min 9 33 = 9 := rfl
theorem zeros_eq (s : ℕ) : (zeros s).toList = List.replicate s false := Vector.toList_replicate

/-! ## 3.1 -/

/-- Table 1. -/
theorem table1_columns :
    (∀ b, Width b ↔ b ∈ [25, 50, 100, 200, 400, 800, 1600]) ∧
    [25, 50, 100, 200, 400, 800, 1600].map w = [1, 2, 4, 8, 16, 32, 64] ∧
    [25, 50, 100, 200, 400, 800, 1600].map l = [0, 1, 2, 3, 4, 5, 6] :=
  ⟨fun _ => ⟨fun h => h.mem, fun h => ⟨h⟩⟩, by decide, by decide⟩

variable [Width b]

/-- 3.1: `w = b / 25` and `l = log₂(b / 25)`, in the reals. -/
theorem w_l_real : (w b : ℝ) = b / 25 ∧ (l b : ℝ) = Real.logb 2 (b / 25) := by
  obtain ⟨h1, h2⟩ := table1 b
  have hw : (w b : ℝ) = b / 25 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast (by omega : w b * 25 = b)
  refine ⟨hw, ?_⟩
  rw [← hw, h2]; simp [Real.logb_pow]

/-- 3.1.2, the tables for `b = 1600`, by the first entry of each printed column. -/
theorem example_toStateArray (S : Vector Bool 1600) (z : Fin 64) :
    let A := toStateArray S
    (A[0, 0, z] = S[z.val] ∧ A[1, 0, z] = S[64 + z.val] ∧ A[4, 0, z] = S[256 + z.val]) ∧
    (A[0, 1, z] = S[320 + z.val] ∧ A[1, 1, z] = S[384 + z.val] ∧ A[4, 1, z] = S[576 + z.val]) ∧
    (A[0, 2, z] = S[640 + z.val] ∧ A[1, 2, z] = S[704 + z.val] ∧ A[4, 2, z] = S[896 + z.val]) := by
  simp only [toStateArray, get_array]; simp [w]

omit [Width b] in
/-- 3.1.3. -/
theorem Lane_eq (A : StateArray b) (i j) : (Lane A i j).toList = (List.finRange (w b)).map fun z => A[i, j, z] := by
  simp only [Lane, Vector.toList_ofFn, List.ofFn_eq_map]

/-- 3.1.3: the string lists the bits with `z` running fastest, then `x`, then `y`. -/
theorem toBitString_eq (A : StateArray b) : (toBitString A).toList =
    (List.finRange 5).flatMap fun y => (List.finRange 5).flatMap fun x =>
      (List.finRange (w b)).map fun z => A[x, y, z] := by
  simp only [toBitString, Plane, Lane, Vector.toList_cast, Vector.toList_append, Vector.toList_ofFn,
    List.ofFn_eq_map]
  simp [List.finRange_succ]

/-! ## 3.2 -/

/-- 2.1: the parts of the state array that no algorithm names. -/
def row (A : StateArray b) (y : Fin 5) (z : Fin (w b)) (x : Fin 5) : Bool := A[x, y, z]
def column (A : StateArray b) (x : Fin 5) (z : Fin (w b)) (y : Fin 5) : Bool := A[x, y, z]
def slice (A : StateArray b) (z : Fin (w b)) (x y : Fin 5) : Bool := A[x, y, z]
def sheet (A : StateArray b) (x y : Fin 5) (z : Fin (w b)) : Bool := A[x, y, z]

/-- The parity of a column: the sum of its five bits modulo 2. -/
def parity (A : StateArray b) (x : Fin 5) (z : Fin (w b)) : Bool := (∑ y, (column A x z y).toNat) % 2 = 1

omit [Width b] in
theorem parity_eq (A : StateArray b) (x z) :
    parity A x z = (A[x, 0, z] ^^ A[x, 1, z] ^^ A[x, 2, z] ^^ A[x, 3, z] ^^ A[x, 4, z]) := by
  simp only [parity, column, Fin.sum_univ_five]
  generalize A[x, 0, z] = a, A[x, 1, z] = b, A[x, 2, z] = c, A[x, 3, z] = d, A[x, 4, z] = e
  revert a b c d e; decide

/-- 3.2.1: θ adds to each bit the parities of two columns. -/
theorem get_θ (A : StateArray b) (x y) (z : Fin (w b)) :
    (θ A)[x, y, z] = (A[x, y, z] ^^ (parity A (x - 1) z ^^ parity A (x + 1) ((z - 1) mod w b))) := by
  have hx : ((x : ℤ) - 1) mod 5 = x - 1 ∧ ((x : ℤ) + 1) mod 5 = x + 1 := by revert x; decide
  simp only [θ, get_array, parity_eq, hx]

/-- 3.2.2: ρ adds the offset to the `z` coordinate of each bit, modulo the lane size. -/
theorem ρ_moves (A : StateArray b) (x y) (z : Fin (w b)) :
    (ρ A)[x, y, (z + offset x y) mod w b] = A[x, y, z] := by
  have : (((((z : ℤ) + offset x y) mod w b : Fin _) : ℤ) - offset x y) mod w b = z := by
    rw [mod_eq_iff, coe_mod, Int.emod_def]; exact ⟨-((z + offset x y) / w b), by ring⟩
  simp only [get_ρ, this]

/-- Table 2 lists the offsets of step 3a themselves, not only modulo `w`: lane `(x, y)` at turn `t` has the
offset `(t + 1)(t + 2)/2`, and the division is exact. -/
theorem table2_offsets : offset 0 0 = 0 ∧ ∀ t < 24,
    let (x, y) := (fun (x, y) => (y, 2 * x + 3 * y))^[t] ((1, 0) : Fin 5 × Fin 5)
    2 * offset x y = (t + 1) * (t + 2) := by decide +kernel

/-- Figure 4: ρ moves bits within their sheet. -/
theorem sheet_ρ (A A' : StateArray b) (x) (h : sheet A x = sheet A' x) : sheet (ρ A) x = sheet (ρ A') x := by
  funext y z; simp only [sheet, get_ρ]; exact congrFun₂ h _ _

/-- 3.2.2, for `w = 8`: lane (1, 0) has offset 1, so its last bit comes to the front, and lane (3, 2) has
offset `153 mod 8 = 1`. -/
theorem example_ρ (A : StateArray 200) :
    offset 1 0 = 1 ∧ (ρ A)[1, 0, 0] = A[1, 0, 7] ∧
    offset 3 2 = 153 ∧ ∀ z : Fin (w 200), (ρ A)[3, 2, (z + 1) mod w 200] = A[3, 2, z] := by
  refine ⟨by decide, ρ_moves A 1 0 7, by decide, fun z => ?_⟩
  have : ((z : ℤ) + 1) mod w 200 = ((z : ℤ) + offset 3 2) mod w 200 := by revert z; decide
  simp only [this, ρ_moves]

omit [Width b] in
/-- 3.2.3: π rearranges the lanes. Lane `(x, y)` moves to `(y, 2x + 3y)`. -/
theorem Lane_π (A : StateArray b) (x y) : Lane (π A) y (2 * x + 3 * y) = Lane A x y := by
  have : ((y : ℤ) + 3 * (2 * x + 3 * y : Fin 5)) mod 5 = x := by revert x y; decide
  simp only [Lane, π, get_array, this]

omit [Width b] in
/-- Figure 5: π acts on each slice alone, and on all alike. -/
theorem slice_π (A A' : StateArray b) (z z') (h : slice A z = slice A' z') : slice (π A) z = slice (π A') z' := by
  funext x y; simp only [slice, π, get_array]; exact congrFun₂ h _ _

omit [Width b] in
/-- Figure 6: χ acts on each row alone, and on all alike. -/
theorem row_χ (A A' : StateArray b) (y y' z z') (h : row A y z = row A' y' z') :
    row (χ A) y z = row (χ A') y' z' := by
  have (x : Fin 5) : A[x, y, z] = A'[x, y', z'] := congrFun h x
  funext x; simp only [row, χ, get_array, this]

omit [Width b] in
/-- 3.2.4: in integers modulo 2, with the dot as multiplication. -/
theorem get_χ (A : StateArray b) (x y z) : (χ A)[x, y, z].toNat =
    (A[x, y, z].toNat + ((A[x + 1, y, z].toNat + 1) % 2) * A[x + 2, y, z].toNat) % 2 := by
  have hx : ((x : ℤ) + 1) mod 5 = x + 1 ∧ ((x : ℤ) + 2) mod 5 = x + 2 := by revert x; decide
  simp only [χ, get_array, hx]
  generalize A[x, y, z] = a, A[x + 1, y, z] = c, A[x + 2, y, z] = d
  revert a c d; decide

/-- 3.2.5: ι leaves the other 24 lanes as they are. -/
theorem Lane_ι (A : StateArray b) (ir x y) (h : (x, y) ≠ (0, 0)) : Lane (ι A ir) x y = Lane A x y := by
  simp only [Lane, get_ι, ite_eq_right (by simpa using h : ¬(x = 0 ∧ y = 0))]

/-- 3.2.5: the round index determines the `l + 1` bits `2^j - 1` of the round constant, and the others
are 0. -/
theorem ι_lane (A : StateArray b) (ir : ℤ) (z) :
    (∀ j ≤ l b, z.val = 2 ^ j - 1 → (ι A ir)[0, 0, z] = (A[0, 0, z] ^^ rc (j + 7 * ir))) ∧
    ((∀ j ≤ l b, z.val ≠ 2 ^ j - 1) → (ι A ir)[0, 0, z] = A[0, 0, z]) := by
  simp only [get_ι, and_self, ite_true]
  refine ⟨fun j hj hz => ?_, fun h => ?_⟩
  · congr 1
    rw [Bool.eq_iff_iff]
    simp only [RC, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    refine ⟨fun ⟨i, _, hi, h⟩ => ?_, fun h => ⟨j, by omega, hz, h⟩⟩
    have := Nat.two_pow_pos i; have := Nat.two_pow_pos j
    rwa [← Nat.pow_right_injective le_rfl (show 2 ^ i = 2 ^ j by omega)]
  · have : RC b ir z = false := by
      simp only [RC, List.any_eq_false, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      exact fun j hj h' => h j (by omega) h'.1
    simp [this]

/-! ## Algorithm 5 -/

theorem rc_period (t : ℤ) : rc (t + 255) = rc t := by
  have : (t + 255) mod 255 = t mod 255 := Fin.ext (by simp)
  simp only [rc, this]

theorem rc_emod (t : ℤ) : rc t = rc (t % 255) := by
  have : (t % 255) mod 255 = t mod 255 := Fin.ext (by simp)
  simp only [rc, this]

theorem rc_first : (fromTo 0 7).map rc = [1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

/-- The shift register has the polynomial `x^8 + x^6 + x^5 + x^4 + 1`, for all integers `t`. -/
theorem rc_recurrence (t : ℤ) : rc (t + 8) = (rc (t + 6) ^^ rc (t + 5) ^^ rc (t + 4) ^^ rc t) := by
  have key : ∀ s : Fin 255, rc (s + 8) = (rc (s + 6) ^^ rc (s + 5) ^^ rc (s + 4) ^^ rc s) := by
    decide +kernel
  have shift (k : ℤ) : rc (t + k) = rc ((t mod 255 : Fin 255) + k) := by
    rw [rc_emod, rc_emod (_ + k), coe_mod]; simp
  simpa [shift 8, shift 6, shift 5, shift 4, ← (by simpa using shift 0 : rc t = _)] using key (t mod 255)

/-- 255 is the least period. -/
theorem rc_least_period (p : ℕ) (hp : 0 < p ∧ p < 255) : ∃ t : ℤ, rc (t + p) ≠ rc t := by
  have key : ∀ p : Fin 255, p ≠ 0 → ∃ t : Fin 8, rc (t + p) ≠ rc t := by decide +kernel
  obtain ⟨t, h⟩ := key ⟨p, hp.2⟩ (by simp; omega)
  exact ⟨t, h⟩

/-! ## 3.3 and 3.4 -/

/-- The text asks for `nr > 0`. No rounds leave the string as it is. -/
theorem KECCAK_p_zero (S : Vector Bool b) : KECCAK_p b 0 S = S := by
  simp [KECCAK_p_eq, fromTo, toBitString_toStateArray]

theorem KECCAK_f_1600 : KECCAK_f 1600 = KECCAK_p 1600 24 := rfl

/-- The rounds with the indices from `i` to `j`. -/
def rounds (i j : ℤ) (S : Vector Bool b) : Vector Bool b :=
  toBitString ((fromTo i j).foldl Rnd (toStateArray S))

/-- The rounds of KECCAK-f[b] are indexed from 0 to `11 + 2l`. -/
theorem KECCAK_f_eq_rounds : KECCAK_f b = rounds 0 (11 + 2 * l b) := by
  funext S; rw [KECCAK_f, KECCAK_p_eq, rounds]; congr 3 <;> (push_cast; ring)

/-- KECCAK-p[b, nr] is the last `nr` rounds of KECCAK-p[b, nr + k]. -/
theorem KECCAK_p_add (nr k : ℕ) : KECCAK_p b (nr + k) =
    KECCAK_p b nr ∘ rounds (12 + 2 * l b - nr - k) (12 + 2 * l b - nr - 1) := by
  funext S
  simp only [Function.comp, KECCAK_p_eq, rounds, toStateArray_toBitString, ← List.foldl_append]
  rw [fromTo_append (b := 12 + 2 * l b - nr - 1) (by push_cast; omega) (by omega)]
  congr 4 <;> (push_cast; ring)

theorem last_nineteen : KECCAK_f 1600 = KECCAK_p 1600 19 ∘ rounds 0 4 := KECCAK_p_add 19 5

theorem last_twenty_four : KECCAK_p 1600 30 = KECCAK_f 1600 ∘ rounds (-6) (-1) := KECCAK_p_add 24 6

end Standards.Fips202
