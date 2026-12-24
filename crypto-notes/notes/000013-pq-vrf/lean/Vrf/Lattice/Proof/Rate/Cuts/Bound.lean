import Vrf.Lattice.Proof.Rate.Plan
/-! # The charge of a call and the loss of its hint, from the block of its argument -/
noncomputable section
namespace Vrf.Lattice.Rate.CutSums
open Common Finset

/-- The costs of the hints 0 and 1, in units of 2^-16 bits, rounded up. -/
def zeros : List ℕ := [60938, 52426, 44792, 37988, 31968, 26682, 22079, 18104, 14701, 11820, 9405, 7401, 5758, 4429, 3365, 2524, 1870,
  1368, 987, 703, 494, 342, 233, 156, 104, 68, 44, 28, 18, 11, 8, 5]
def ones : List ℕ := [70370, 80763, 92150, 104573, 118062, 132644, 148348, 165199, 183232, 202452, 222874, 244545, 267462, 291618, 317079,
  343854, 371897, 401209, 431923, 463875, 497181, 531980, 568138, 605888, 644224, 684551, 726999, 770184, 813632, 864594, 896407, 944704]
theorem lists : ∀ b < 32, let f := hintOnes.getD b 0; 0 < f ∧ f < 2 ^ 16 ∧ zeros.getD b 0 ≤ ones.getD b 0 ∧ ones.getD b 0 ≤ 2 ^ 20 ∧
    (2 ^ 16) ^ 65536 ≤ 2 ^ zeros.getD b 0 * (2 ^ 16 - f) ^ 65536 ∧ (2 ^ 16) ^ 65536 ≤ 2 ^ ones.getD b 0 * f ^ 65536 := by decide +kernel
theorem logb_le {f n m : ℕ} (hf : 0 < f) (h1 : f ≤ 2 ^ 16) (hm : 0 < m) (h : (2 ^ 16) ^ m ≤ 2 ^ n * f ^ m) :
    0 ≤ Real.logb 2 (2 ^ 16 / f) ∧ Real.logb 2 (2 ^ 16 / f) ≤ n / m := by
  have f0 : (0 : ℝ) < f := by exact_mod_cast hf
  have h' : ((2 : ℝ) ^ 16) ^ m ≤ 2 ^ n * f ^ m := by exact_mod_cast h
  refine ⟨Real.logb_nonneg one_lt_two ((one_le_div f0).2 (by exact_mod_cast h1)), ?_⟩
  rw [le_div_iff₀' (by exact_mod_cast hm), ← Real.logb_pow, Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast,
    div_pow, div_le_iff₀ (by positivity)]
  exact h'
theorem cost_le {b : ℕ} (hb : b < 32) (s : ℕ) : 0 ≤ (hintTable b).cost s ∧
    (hintTable b).cost s ≤ (if s = 0 then zeros.getD b 0 else ones.getD b 0 : ℕ) / 2 ^ 16 := by
  obtain ⟨a, c, -, -, d, e⟩ := lists b hb
  match s with
  | 0 => simpa only [Table.cost, hintTable, List.getD_cons_zero, if_pos, show ((65536 : ℕ) : ℝ) = 2 ^ 16 by norm_num] using logb_le (by omega) (by omega) (by omega) d
  | 1 => simpa only [Table.cost, hintTable, List.getD_cons_zero, List.getD_cons_succ, if_neg one_ne_zero, show ((65536 : ℕ) : ℝ) = 2 ^ 16 by norm_num] using logb_le a c.le (by omega) e
  | s + 2 => simp [Table.cost, hintTable]; positivity

/-- Block s of the 2n blocks below W = 8n: its distance from the nearer end, and whether the mask can push an argument over that end. -/
def far (n s : ℕ) : ℕ := if s < n then s else 2 * n - 1 - s
def Push (n s : ℕ) (a : ℤ) : Prop := if s < n then 4 * far n s + 1 ≤ a else 4 * far n s + 1 ≤ -a
variable {n s t j : ℕ} {a : ℤ}
theorem bucket_eq (hs : s < 2 * n) (hj : j < 4) : bucket (4 * t) (8 * n) (4 * s + j) = far n s / t := by
  have e : min (4 * s + j : ℤ) (8 * n - 1 - (4 * s + j)) / 4 = far n s := by unfold far; split_ifs <;> omega
  rw [bucket, Int.emod_eq_of_lt (by omega) (by omega), Nat.cast_mul, Nat.cast_ofNat, ← Int.ediv_ediv_of_nonneg (by omega), e,
    ← Int.natCast_ediv, Int.toNat_natCast]
theorem hint_cases (hs : s < 2 * n) (hj : j < 4) : let h := hint (8 * n) (4 * s + j) a
    (0 < h → Push n s a) ∧ (h < 0 ∨ 1 < h → 4 * n ≤ |a|) := by
  have W : (0 : ℤ) < 8 * n := by omega
  have e := Int.mul_ediv_add_emod (4 * s + j - a) (8 * n)
  have e0 := Int.emod_nonneg (4 * s + j - a) W.ne'
  have e1 := Int.emod_lt_of_pos (4 * s + j - a) W
  simp only [hint, way, Push, far]
  rw [Int.emod_eq_of_lt (a := 4 * s + j) (by omega) (by omega), Int.ediv_eq_zero_of_lt (a := 4 * s + j) (by omega) (by omega)]
  generalize (4 * s + j - a) / (8 * n) = k at *
  generalize (4 * s + j - a) % (8 * n) = ρ at *
  have p1 : 1 ≤ k → 8 * n ≤ 8 * n * k := fun h => le_mul_of_one_le_right W.le h
  have p2 : 2 ≤ k → 8 * n * 2 ≤ 8 * n * k := fun h => mul_le_mul_of_nonneg_left h W.le
  have p3 : k ≤ -1 → 8 * n * k ≤ 8 * n * -1 := fun h => mul_le_mul_of_nonneg_left h W.le
  have p4 : k ≤ -2 → 8 * n * k ≤ 8 * n * -2 := fun h => mul_le_mul_of_nonneg_left h W.le
  generalize 8 * n * k = x at *
  rw [le_abs]
  split_ifs <;> omega
/-- The lower and upper charge at the distance r, to the power e, and the weight of a push. -/
def lo (t e r : ℕ) : ℕ := if r / t < 32 then zeros.getD (r / t) 0 ^ e else 0
def wt (t e r : ℕ) : ℕ := if r / t < 32 then ones.getD (r / t) 0 ^ e - zeros.getD (r / t) 0 ^ e else 0
def beyond (t r : ℕ) : ℕ := if r / t < 32 then 0 else 1
open Classical in
theorem hintCost_le (hs : s < 2 * n) (hj : j < 4) : 0 ≤ hintCost (4 * t) (8 * n) (4 * s + j) a ∧
    hintCost (4 * t) (8 * n) (4 * s + j) a ≤ (if far n s / t < 32 then
      if Push n s a then ones.getD (far n s / t) 0 else zeros.getD (far n s / t) 0 else 0 : ℕ) / 2 ^ 16 := by
  rw [hintCost, bucket_eq hs hj]
  split_ifs with b p
  · refine ⟨(cost_le b _).1, (cost_le b _).2.trans ?_⟩
    have := (lists _ b).2.2.1
    gcongr; split_ifs <;> omega
  · have := mt (hint_cases (a := a) hs hj).1 p
    rw [Int.toNat_eq_zero.2 (not_lt.1 this)]; simpa using cost_le b 0
  · simp
theorem lost_cases (hs : s < 2 * n) (hj : j < 4) (h : ¬ HintExists (4 * t) (8 * n) (4 * s + j) a) :
    (32 ≤ far n s / t ∧ Push n s a) ∨ 4 * n ≤ |a| := by
  have := hint_cases (a := a) hs hj
  simp only [HintExists, bucket_eq hs hj] at h this
  by_cases p : Push n s a <;> simp only [p, and_true, and_false, false_or, imp_false, implies_true] at this ⊢ <;> omega
end Vrf.Lattice.Rate.CutSums
