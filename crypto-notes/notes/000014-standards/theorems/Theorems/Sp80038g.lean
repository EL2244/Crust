import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Nat.Digits.Defs
import Standards.Sp80038g.Lemmas
import Theorems.Basic

/-! What SP 800-38G states with real numbers and counts, and the remarks on its steps. -/
namespace Standards.Sp80038g
variable {radix n : ℕ}

theorem LOG_examples : Real.logb 2 64 = 6 ∧ |Real.logb 2 10 - 3.32| < 0.005 := by
  refine ⟨by rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.logb_pow]; simp, ?_⟩
  have below : Real.logb 2 (2 ^ 63) < Real.logb 2 (10 ^ 19) := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have above : Real.logb 2 (10 ^ 40) < Real.logb 2 (2 ^ 133) := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at below above
  rw [abs_lt]; push_cast at *; constructor <;> linarith

theorem div_eq_floor (x m : ℕ) : ((x / m : ℕ) : ℤ) = ⌊(x / m : ℝ)⌋ := by
  rw [← Nat.floor_div_eq_div (K := ℝ), Int.natCast_floor_eq_floor (by positivity)]

theorem ceilDiv_eq_ceil (x m : ℕ) [NeZero m] : (ceilDiv x m : ℤ) = ⌈(x / m : ℝ)⌉ := by
  rw [ceilDiv_eq, Int.natCast_ceil_eq_ceil (by positivity), ← Rat.ceil_cast (α := ℝ)]; simp

theorem mod_eq_floor (x : ℤ) (m : ℕ) [NeZero m] : ((x mod m : Fin m) : ℤ) = x - m * ⌊(x / m : ℝ)⌋ := by
  rw [coe_mod, Int.floor_div_natCast, Int.floor_intCast, Int.emod_def]

theorem ceilLOG_eq (x h) : (ceilLOG x h : ℤ) = ⌈Real.logb 2 x⌉ := by
  have := Real.ceil_logb_natCast (b := 2) (r := x) (by positivity)
  rw [Nat.cast_ofNat] at this
  rw [this, Int.clog_natCast, ceilLOG, Nat.cast_inj]
  apply le_antisymm
  · by_contra! lt
    have := Nat.le_pow_clog Nat.one_lt_two x
    have := (Nat.le_log2 (n := 2 * x - 1) (by omega)).1 lt
    rw [pow_succ] at this; omega
  · have := Nat.lt_log2_self (n := 2 * x - 1)
    rw [pow_succ] at this
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 (by omega)

/-- Step 3 of Algorithms 7 and 8. -/
theorem ceilLOG_pow (v : ℕ) (h) : (ceilLOG (radix ^ v) h : ℤ) = ⌈v * Real.logb 2 radix⌉ := by
  rw [ceilLOG_eq, Nat.cast_pow, Real.logb_pow]

theorem NUM_radix_eq_ofDigits (X : Numerals radix n) :
    NUM_radix X = Nat.ofDigits radix (X.toList.reverse.map (·.val)) := by
  simp only [NUM_radix, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have := foldl_between (a := 1) (b := n) (fun i x => x = Nat.ofDigits radix ((X.toList.take (i - 1)).reverse.map (·.val)))
    (fun x i => x * radix + (Sp80038a.term X i.val i.2).val) (s := 0) (by omega) rfl fun i hi x hx => by
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hx, Nat.add_sub_cancel, Nat.add_sub_cancel, List.take_succ_eq_append_getElem (by simp; omega)]
      simp [Nat.ofDigits_cons, Sp80038a.term, add_comm, mul_comm]
  rwa [List.take_of_length_le (by simp)] at this

/-- In FF3 the numerals are in increasing order of significance. -/
theorem NUM_radix_REV (X : Numerals radix n) : NUM_radix (REV X) = Nat.ofDigits radix (X.toList.map (·.val)) := by
  simp [NUM_radix_eq_ofDigits, REV_eq_reverse]

theorem card_Numerals [Base radix] (m : ℕ) : Nat.card (Numerals radix m) = radix ^ m :=
  Nat.card_eq_of_equiv_fin
    { toFun X := ⟨NUM_radix X, NUM_radix_lt X le_rfl⟩
      invFun x := STR radix m x x.isLt
      left_inv X := STR_NUM_radix X _
      right_inv x := Fin.ext (NUM_radix_STR m x _) }

theorem FF3.floorLog_eq (radix : ℕ) [Base radix] (x h) : (FF3.floorLog radix x h : ℤ) = ⌊Real.logb radix x⌋ := by
  rw [Real.floor_logb_natCast (by positivity), Int.log_natCast, Nat.cast_inj]
  fun_induction FF3.floorLog radix x h with
  | case1 x _ h => rw [Nat.log_of_lt h]
  | case2 x _ h ih => rw [ih, Nat.log_of_one_lt_of_le Base.ge (not_lt.1 h)]

/-- The lengths of `A` and `B` after step 2, as `eq_Feistel` has them. -/
theorem FF1.lengths (n : ℕ) : n / 2 + (if Even n then 0 else 1) = n - n / 2 := by
  simp only [Nat.even_iff]; split <;> omega

theorem FF3.lengths (n : ℕ) : ceilDiv n 2 = n - ceilDiv n 2 + if Even n then 0 else 1 := by
  simp only [Nat.even_iff, ceilDiv]; split <;> omega

end Standards.Sp80038g
