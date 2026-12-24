import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
/-! Gadgets: Add, Less, Step, Gate, on bits of F2. A lane is a map from bit positions to F2. -/
open Finset
set_option linter.deprecated false
namespace FlatLedger.Gate
abbrev F := ZMod 2
abbrev Lane := ℕ → F

theorem bit01 (a : F) : a = 0 ∨ a = 1 := by revert a; decide
theorem add_self' (a : F) : a + a = 0 := by revert a; decide

/-- XOR of the lower bits. -/
def pre (z : Lane) (i : ℕ) : F := ∑ j ∈ range i, z j
/-- The little-endian integer of the first n bits. -/
def val (n : ℕ) (u : Lane) : ℕ := ∑ i ∈ range n, (u i).val * 2 ^ i
/-- The bits of an integer. -/
def bits (m : ℕ) : Lane := fun i => if m.testBit i then 1 else 0
/-- Bits k .. n-1 are zero. -/
def Fill (k n : ℕ) (u : Lane) : Prop := ∀ i, k ≤ i → i < n → u i = 0

theorem pre_succ (z : Lane) (i : ℕ) : pre z (i + 1) = pre z i + z i := sum_range_succ _ _
theorem val_succ (n : ℕ) (u : Lane) : val (n + 1) u = val n u + (u n).val * 2 ^ n := sum_range_succ _ _
theorem val_le_one (a : F) : a.val ≤ 1 := by revert a; decide
theorem val_lt (n : ℕ) (u : Lane) : val n u < 2 ^ n := by
  induction n with
  | zero => simp [val]
  | succ n ih => have := Nat.mul_le_mul_right (2 ^ n) (val_le_one (u n)); rw [val_succ, pow_succ]; omega
theorem val_congr {n : ℕ} {u v : Lane} (h : ∀ i < n, u i = v i) : val n u = val n v :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem val_inj {n : ℕ} {u v : Lane} (h : val n u = val n v) : ∀ i < n, u i = v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := val_lt n u; have b := val_lt n v
    rw [val_succ, val_succ] at h
    have e : u n = v n := by
      rcases bit01 (u n) with x | x <;> rcases bit01 (v n) with y | y <;> rw [x, y] at h <;> simp [ZMod.val_one] at h <;>
        first | omega | exact x.trans y.symm
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih (by rw [e] at h; omega) i hi
    · exact e
theorem val_bits (n m : ℕ) : val n (bits m) = m % 2 ^ n := by
  induction n with
  | zero => simp [val, Nat.mod_one]
  | succ n ih =>
    rw [val_succ, ih, Nat.mod_pow_succ, bits, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> simp [h, ZMod.val_one]
theorem val_bits_lt {n m : ℕ} (h : m < 2 ^ n) : val n (bits m) = m := by rw [val_bits, Nat.mod_eq_of_lt h]
theorem val_fill {k n : ℕ} {u : Lane} (hk : k ≤ n) (h : Fill k n u) : val n u = val k u := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [val_succ, h n hn n.lt_succ_self, ih fun i a b => h i a (by omega)]; simp
theorem fill_iff {k n : ℕ} {u : Lane} (hk : k ≤ n) : Fill k n u ↔ val n u < 2 ^ k := by
  refine ⟨fun h => val_fill hk h ▸ val_lt k u, fun h i a b => ?_⟩
  rw [val_inj (val_bits_lt (val_lt n u)).symm i b, bits,
    Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) a))]; simp
theorem fill_bits {k n m : ℕ} (h : m < 2 ^ k) : Fill k n (bits m) := fun i a _ => by
  rw [bits, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) a))]; simp

/-! ### Rows x y = z with prefix sums -/
/-- Any rule z_i = φ(i, pre z i) has exactly one solution. -/
def carry (φ : ℕ → F → F) : ℕ → F
  | 0 => 0
  | i+1 => carry φ i + φ i (carry φ i)
theorem pre_carry (φ : ℕ → F → F) (i : ℕ) : pre (fun i => φ i (carry φ i)) i = carry φ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pre_succ, ih]; rfl
theorem solve (φ : ℕ → F → F) : ∃ z : Lane, ∀ i, φ i (pre z i) = z i :=
  ⟨fun i => φ i (carry φ i), fun i => by rw [pre_carry]⟩
theorem solve_unique (φ : ℕ → F → F) {n : ℕ} {z z' : Lane} (h : ∀ i < n, φ i (pre z i) = z i)
    (h' : ∀ i < n, φ i (pre z' i) = z' i) : ∀ i < n, z i = z' i := by
  have : ∀ i ≤ n, pre z i = pre z' i := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [pre_succ, pre_succ, ← h i hi, ← h' i hi, ih (by omega)]
  intro i hi; rw [← h i hi, ← h' i hi, this i hi.le]

/-- The AND row of an adder. -/
def AddRow (n : ℕ) (u u' z : Lane) : Prop := ∀ i < n, (u i + pre z i) * (u' i + pre z i) = z i
/-- Add on n bits: the AND row, and the sum lane tied on all n bits. -/
def Adder (n : ℕ) (u u' s : Lane) : Prop := ∃ z, AddRow n u u' z ∧ ∀ i < n, s i = u i + u' i + pre z i
/-- Less on n bits. -/
def Less (n : ℕ) (u u' : Lane) : Prop :=
  ∃ z : Lane, (∀ i < n, (u i + pre z i + 1) * (u' i + pre z i) = z i) ∧ pre z n = 1

theorem carry_step (a b c : F) : a.val + b.val + c.val = (a + b + c).val + 2 * (c + (a + c) * (b + c)).val := by
  revert a b c; decide
theorem borrow_step (a b c : F) :
    a.val + 2 * (c + (a + c + 1) * (b + c)).val = (a + b + c).val + b.val + c.val := by revert a b c; decide

theorem add_carry {n : ℕ} {u u' z : Lane} (h : AddRow n u u' z) :
    val n u + val n u' = val n (fun i => u i + u' i + pre z i) + (pre z n).val * 2 ^ n := by
  induction n with
  | zero => simp [val, pre]
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have c := congrArg (· * 2 ^ n) (carry_step (u n) (u' n) (pre z n))
    simp only [val_succ, pre_succ, ← h n n.lt_succ_self, pow_succ]
    simp only [add_mul] at c ⊢
    linarith
theorem sub_borrow {n : ℕ} {u u' z : Lane} (h : ∀ i < n, (u i + pre z i + 1) * (u' i + pre z i) = z i) :
    val n u + (pre z n).val * 2 ^ n = val n (fun i => u i + u' i + pre z i) + val n u' := by
  induction n with
  | zero => simp [val, pre]
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have c := congrArg (· * 2 ^ n) (borrow_step (u n) (u' n) (pre z n))
    simp only [val_succ, pre_succ, ← h n n.lt_succ_self, pow_succ]
    simp only [add_mul] at c ⊢
    linarith

/-- Add says: sum modulo 2^n. -/
theorem add_mod_iff (n : ℕ) (u u' s : Lane) : Adder n u u' s ↔ val n s = (val n u + val n u') % 2 ^ n := by
  have key : ∀ z, AddRow n u u' z → val n (fun i => u i + u' i + pre z i) = (val n u + val n u') % 2 ^ n := fun z h => by
    rw [add_carry h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (val_lt _ _)]
  constructor
  · rintro ⟨z, h, t⟩; rw [val_congr t, key z h]
  · intro e
    obtain ⟨z, hz⟩ := solve fun i c => (u i + c) * (u' i + c)
    exact ⟨z, fun i _ => hz i, val_inj (e.trans (key z fun i _ => hz i).symm)⟩
/-- With no overflow it says: sum in the integers. -/
theorem add_iff {n : ℕ} {u u' : Lane} (s : Lane) (h : val n u + val n u' < 2 ^ n) :
    Adder n u u' s ↔ val n s = val n u + val n u' := by rw [add_mod_iff, Nat.mod_eq_of_lt h]
/-- Add on 64-bit lanes, operands below 2^56. -/
def Add64 (u u' s : Lane) : Prop := Fill 56 64 u ∧ Fill 56 64 u' ∧ Adder 64 u u' s
theorem add64_iff (u u' s : Lane) :
    Add64 u u' s ↔ val 64 u < 2 ^ 56 ∧ val 64 u' < 2 ^ 56 ∧ val 64 s = val 64 u + val 64 u' := by
  unfold Add64
  rw [fill_iff (by norm_num), fill_iff (by norm_num)]
  exact and_congr_right fun a => and_congr_right fun b => add_iff s (by omega)
/-- Comparison by an adder with a free operand. -/
theorem le_iff (u s : Lane) (hs : val 64 s < 2 ^ 56) : (∃ d, Add64 u d s) ↔ val 64 u ≤ val 64 s := by
  simp only [add64_iff]
  refine ⟨fun ⟨d, _, _, e⟩ => by omega, fun h => ⟨bits (val 64 s - val 64 u), ?_⟩⟩
  rw [val_bits_lt (by omega)]; omega
theorem le_of_add {u d s : Lane} (h : Add64 u d s) : val 64 u ≤ val 64 s := by rw [add64_iff] at h; omega
theorem less_iff (n : ℕ) (u u' : Lane) : Less n u u' ↔ val n u < val n u' := by
  constructor
  · rintro ⟨z, h, e⟩
    have := sub_borrow h; have b := val_lt n fun i => u i + u' i + pre z i
    rw [e, ZMod.val_one] at this; omega
  · intro lt
    obtain ⟨z, hz⟩ := solve fun i c => (u i + c + 1) * (u' i + c)
    refine ⟨z, fun i _ => hz i, (bit01 _).resolve_left fun e => ?_⟩
    have := sub_borrow (n := n) fun i _ => hz i
    rw [e] at this; simp at this; omega

/-- A running sum of m operands onto a start value, by m adders. -/
def Sum64 (m : ℕ) (x : ℕ → Lane) (a s : Lane) : Prop :=
  ∃ acc : ℕ → Lane, acc 0 = a ∧ acc m = s ∧ ∀ j < m, Add64 (acc j) (x j) (acc (j + 1))
theorem sum64_sound {m : ℕ} {x : ℕ → Lane} {a s : Lane} (h : Sum64 m x a s) :
    val 64 s = val 64 a + ∑ j ∈ range m, val 64 (x j) := by
  obtain ⟨acc, rfl, rfl, h⟩ := h
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ((add64_iff _ _ _).mp (h m m.lt_succ_self)).2.2, ih fun j hj => h j (by omega)]; omega
theorem sum64_complete {m : ℕ} (m0 : 0 < m) {x : ℕ → Lane} {a s : Lane}
    (e : val 64 s = val 64 a + ∑ j ∈ range m, val 64 (x j)) (lt : val 64 s < 2 ^ 56) : Sum64 m x a s := by
  have mono : ∀ j ≤ m, ∑ i ∈ range j, val 64 (x i) ≤ ∑ i ∈ range m, val 64 (x i) := fun j hj =>
    sum_le_sum_of_subset (range_mono hj)
  let acc : ℕ → Lane := fun j => if j = 0 then a else if j = m then s else bits (val 64 a + ∑ i ∈ range j, val 64 (x i))
  have v : ∀ j ≤ m, val 64 (acc j) = val 64 a + ∑ i ∈ range j, val 64 (x i) := fun j hj => by
    have := mono j hj
    simp only [acc]; split_ifs with h1 h2
    · simp [h1]
    · rw [h2, e]
    · exact val_bits_lt (by omega)
  refine ⟨acc, by simp [acc], by simp [acc, m0.ne'], fun j hj => (add64_iff _ _ _).mpr ?_⟩
  have := mono (j + 1) hj
  rw [v j hj.le, v (j + 1) hj, sum_range_succ]; rw [sum_range_succ] at this; omega

/-- Balance: n adders a side meet in one lane iff the integer sums agree (n ≤ 16, values below 2^51). -/
theorem balance_iff {n : ℕ} (n0 : 0 < n) (hn : n ≤ 16) (v v' : ℕ → Lane) (neg pos : Lane)
    (hv : ∀ j < n, Fill 51 64 (v j)) (hneg : Fill 51 64 neg) :
    (∃ s, Sum64 n v neg s ∧ Sum64 n v' pos s) ↔
      val 64 neg + ∑ j ∈ range n, val 64 (v j) = val 64 pos + ∑ j ∈ range n, val 64 (v' j) := by
  refine ⟨fun ⟨s, a, b⟩ => (sum64_sound a).symm.trans (sum64_sound b), fun e => ?_⟩
  have b : ∑ j ∈ range n, val 64 (v j) ≤ n * 2 ^ 51 := by
    have := sum_le_card_nsmul (range n) (fun j => val 64 (v j)) (2 ^ 51) fun j hj =>
      ((fill_iff (by norm_num)).mp (hv j (mem_range.mp hj))).le
    rwa [card_range, smul_eq_mul] at this
  have c : val 64 neg < 2 ^ 51 := (fill_iff (by norm_num)).mp hneg
  have lt : val 64 neg + ∑ j ∈ range n, val 64 (v j) < 2 ^ 56 := by omega
  obtain ⟨s, w⟩ : ∃ s, val 64 s = val 64 neg + ∑ j ∈ range n, val 64 (v j) := ⟨bits _, val_bits_lt (by omega)⟩
  exact ⟨s, sum64_complete n0 w (by omega), sum64_complete n0 (w.trans e) (by omega)⟩

/-! ### Gates, selectors -/
section Mod
variable {V : Type} [AddCommGroup V] [Module F V]
theorem two_zero (x : V) : x + x = 0 := by
  rw [← one_smul F x, ← add_smul, show (1 + 1 : F) = 0 from by decide, zero_smul]
theorem add_eq_zero' {x y : V} : x + y = 0 ↔ x = y :=
  ⟨fun h => by rw [← add_zero x, ← two_zero y, ← add_assoc, h, zero_add], fun h => h ▸ two_zero x⟩
/-- u + s (u + u'): the word that the selector picks. -/
def mux (s : F) (u u' : V) : V := u + s • (u + u')
@[simp] theorem mux_zero (u u' : V) : mux 0 u u' = u := by simp [mux]
@[simp] theorem mux_one (u u' : V) : mux 1 u u' = u' := by rw [mux, one_smul, ← add_assoc, two_zero, zero_add]
/-- A gate kills x + y: the words agree when the bit is 1. -/
theorem kill_iff (g : F) (x y : V) : g • (x + y) = 0 ↔ (g = 1 → x = y) := by
  rcases bit01 g with rfl | rfl <;> simp [add_eq_zero']
theorem kill_not_iff (g : F) (x : V) : (1 + g) • x = 0 ↔ (g = 0 → x = 0) := by
  rcases bit01 g with rfl | rfl
  · simp
  · simp [show (1 + 1 : F) = 0 from by decide]
/-- Two selectors of product 0 pick one of three windows. -/
theorem window_iff (a b c x : V) :
    (∃ s s' : F, s * s' = 0 ∧ x = a + s • (a + b) + s' • (a + c)) ↔ x = a ∨ x = b ∨ x = c := by
  have e : ∀ y : V, a + (a + y) = y := fun y => by rw [← add_assoc, two_zero, zero_add]
  constructor
  · rintro ⟨s, s', h, rfl⟩
    rcases bit01 s with rfl | rfl <;> rcases bit01 s' with rfl | rfl <;> simp_all
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, 0, by simp⟩, ⟨1, 0, by simp [e]⟩, ⟨0, 1, by simp [e]⟩]
end Mod
/-- A gate on an AND row: the lane x broadcasts the bit g, so z = g y. -/
theorem gate_iff {ι : Type} (g : F) (y z : ι → F) :
    (∃ x : ι → F, (∀ i, x i = g) ∧ ∀ i, x i * y i = z i) ↔ z = g • y :=
  ⟨fun ⟨x, a, b⟩ => funext fun i => by rw [← b, a]; rfl, fun h => ⟨fun _ => g, fun _ => rfl, fun i => by rw [h]; rfl⟩⟩

/-! ### Step -/
/-- g_i (1 + g_(i+1)) = 0. -/
def Mono (n : ℕ) (g : Lane) : Prop := ∀ i, i + 1 < n → g i * (1 + g (i + 1)) = 0
/-- ext n g i = g_(i-1), with g_(-1) = 0 and g_n = 1. -/
def ext (n : ℕ) (g : Lane) : Lane
  | 0 => 0
  | i+1 => if i < n then g i else 1
/-- The value: XOR of (g_i + g_(i-1)) e_i, i ≤ n; affine in the bits g. -/
def stepVal {V : Type} [AddCommGroup V] [Module F V] (n : ℕ) (g : Lane) (e : ℕ → V) : V :=
  ∑ i ∈ range (n + 1), (ext n g (i + 1) + ext n g i) • e i
def thr (d : ℕ) : Lane := fun i => if d ≤ i then 1 else 0

theorem mono_iff (n : ℕ) (g : Lane) : Mono n g ↔ ∃ d ≤ n, ∀ i < n, g i = thr d i := by
  constructor
  · intro h
    induction n with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd, e⟩ := ih fun i hi => h i (by omega)
      rcases bit01 (g n) with x | x
      · have : d = n := by
          by_contra ne
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          have := h k (by omega)
          rw [e k (by omega), x, thr, if_pos (by omega)] at this; exact absurd this (by decide)
        refine ⟨n + 1, le_rfl, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [e i hi, thr, thr, if_neg (by omega), if_neg (by omega)]
        · rw [x, thr, if_neg (by omega)]
      · refine ⟨d, by omega, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact e i hi
        · rw [x, thr, if_pos hd]
  · rintro ⟨d, -, e⟩ i hi
    rw [e i (by omega), e _ hi]; unfold thr
    split_ifs <;> first | omega | decide
theorem stepVal_thr {V : Type} [AddCommGroup V] [Module F V] {n d : ℕ} (hd : d ≤ n) {g : Lane}
    (h : ∀ i < n, g i = thr d i) (e : ℕ → V) : stepVal n g e = e d := by
  have x : ∀ i ≤ n + 1, ext n g i = if d < i then 1 else 0 := by
    rintro (_ | i) hi
    · simp [ext]
    · simp only [ext]
      by_cases c : i < n
      · rw [if_pos c, h i c, thr]; simp only [Nat.lt_succ_iff]
      · rw [if_neg c, if_pos (by omega)]
  rw [stepVal, sum_eq_single d]
  · rw [x _ (by omega), x _ (by omega)]; simp
  · intro i hi ne
    have := mem_range.mp hi
    rw [x _ (by omega), x _ (by omega)]
    split_ifs <;> first | omega | simp [add_self']
  · intro hh; exact absurd (mem_range.mpr (by omega)) hh
/-- Step, both ways: monotone bits whose value reads d on w bits are the threshold at d. -/
theorem step_iff {n w : ℕ} (hn : n < 2 ^ w) (g x : Lane) :
    (Mono n g ∧ ∀ k < w, stepVal n g bits k = x k) ↔ val w x ≤ n ∧ ∀ i < n, g i = thr (val w x) i := by
  constructor
  · rintro ⟨m, t⟩
    obtain ⟨d, hd, e⟩ := (mono_iff n g).mp m
    rw [stepVal_thr hd e] at t
    rw [← val_congr t, val_bits_lt (by omega)]; exact ⟨hd, e⟩
  · rintro ⟨hd, e⟩
    refine ⟨(mono_iff n g).mpr ⟨_, hd, e⟩, ?_⟩
    rw [stepVal_thr hd e]; exact val_inj (val_bits_lt (val_lt _ _))

/-- The step is affine in the bits; at n = 15 the sum is the lane nd = 15 xor d. -/
theorem stepVal_affine {V : Type} [AddCommGroup V] [Module F V] (n : ℕ) (g : Lane) (e : ℕ → V) :
    stepVal n g e = e n + ∑ i ∈ range n, g i • (e i + e (i + 1)) := by
  have x : ∀ i ∈ range n, ext n g (i + 1) = g i := fun i hi => if_pos (mem_range.mp hi)
  simp only [stepVal, add_smul, smul_add, sum_add_distrib]
  rw [sum_range_succ, sum_range_succ' _ n, sum_congr rfl fun i hi => by rw [x i hi],
    sum_congr (s₁ := range n) (f := fun i => ext n g (i + 1) • e (i + 1)) rfl fun i hi => by rw [x i hi]]
  simp [ext, add_comm, add_assoc]

/-- Age: the lanes of Less on 64 bits with no test; the value is lv = u 63 + pre z 63 + 1. -/
def Age (u u' : Lane) (lv : F) : Prop :=
  ∃ z : Lane, (∀ i < 64, (u i + pre z i + 1) * (u' i + pre z i) = z i) ∧ lv = u 63 + pre z 63 + 1
theorem age_iff {u u' : Lane} (h : val 64 u < 2 ^ 63) (h' : val 64 u' < 2 ^ 63) (lv : F) :
    Age u u' lv ↔ lv = thr (val 64 u') (val 64 u) := by
  have f := (fill_iff (k := 63) (by norm_num)).mpr h; have f' := (fill_iff (k := 63) (by norm_num)).mpr h'
  have key : ∀ z : Lane, (∀ i < 64, (u i + pre z i + 1) * (u' i + pre z i) = z i) →
      u 63 + pre z 63 + 1 = thr (val 64 u') (val 64 u) := fun z hz => by
    have a := sub_borrow (n := 63) fun i hi => hz i (by omega)
    have b := val_lt 63 fun i => u i + u' i + pre z i
    rw [val_fill (by norm_num) f, val_fill (by norm_num) f', f 63 le_rfl (by norm_num), zero_add, thr]
    rcases bit01 (pre z 63) with e | e <;> rw [e] at a ⊢
    · rw [ZMod.val_zero] at a; rw [if_pos (by omega), zero_add]
    · rw [ZMod.val_one] at a; rw [if_neg (by omega), add_self']
  constructor
  · rintro ⟨z, hz, e⟩; exact e.trans (key z hz)
  · intro e
    obtain ⟨z, hz⟩ := solve fun i c => (u i + c + 1) * (u' i + c)
    exact ⟨z, fun i _ => hz i, e.trans (key z fun i _ => hz i).symm⟩
end FlatLedger.Gate
