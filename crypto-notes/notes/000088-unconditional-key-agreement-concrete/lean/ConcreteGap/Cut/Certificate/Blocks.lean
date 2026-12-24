import ConcreteGap.Cut.Certificate.Digits

/-!
# Blocks are lower bounds

A block of radius `C` keeps the weight of the integer `n` in the slot `n + C`. Rounding and filtering turn lower bounds into
lower bounds.
-/

noncomputable section
namespace ConcreteGap.Certificate.Format
open Finset
open scoped ENNReal

variable (F : Format)

/-- The weighted sum of `g`, for a block of radius `C`. -/
def weigh (C x : ℕ) (g : ℤ → ℝ≥0∞) : ℝ≥0∞ := (digits F.width x).sum fun i => if i ≤ 2 * C then g (i - C) else 0

/-- `x` is a rounded block of radius `C`, and a lower bound for the weights `E`. -/
structure IsBlock (C x : ℕ) (E : (ℤ → ℝ≥0∞) → ℝ≥0∞) : Prop where
  light : Light F.width F.bits x
  short : x < 2 ^ (F.width * (2 * C + 1))
  le : ∀ g, F.weigh C x g ≤ 2 ^ F.scale * E g

/-- The list consists of safe lower bounds for the coefficients `a`. -/
structure AreTaps (taps : List ℕ) (a : ℕ → ℝ≥0∞) : Prop where
  small : ∑ t ∈ range taps.length, nth 0 taps t ≤ 2 ^ F.room
  le : ∀ t, (nth 0 taps t : ℕ) ≤ 2 ^ F.tapScale * a t

variable {F} {C x y n shift : ℕ} {E E' : (ℤ → ℝ≥0∞) → ℝ≥0∞}

theorem has_room : F.bits + F.room < F.width := Nat.lt_succ_self _

theorem one_lt_base : 1 < 2 ^ F.width := Nat.one_lt_two_pow (Nat.succ_ne_zero _)

/-! ## Rounding -/

theorem ones_eq (n : ℕ) : F.ones n = ∑ k ∈ range n, 2 ^ (F.width * k) := by
  simp only [ones, Nat.one_shiftLeft, pow_mul, Nat.geomSum_eq F.one_lt_base]

theorem slot_ones {c : ℕ} (small : c < 2 ^ F.width) (n i : ℕ) : slot F.width (c * F.ones n) i = if i < n then c else 0 := by
  simpa only [ones_eq, mul_sum, Nat.shiftLeft_eq] using slot_pack (n := n) (fun _ _ => small) i

theorem round_eq (shift n x : ℕ) : F.round shift n x = x >>> shift &&& (2 ^ F.bits - 1) * F.ones n := by
  cases shift <;> rfl

theorem nth_roundAll (shift n : ℕ) (l : List ℕ) (i : ℕ) : nth 0 (F.roundAll shift n l) i = F.round shift n (nth 0 l i) :=
  nth_map (f := F.round shift n) (by simp [round_eq]) l i

theorem bits_le_base : 2 ^ F.bits ≤ 2 ^ F.width := Nat.pow_le_pow_right two_pos (by unfold width; omega)

theorem slot_round (shift n x i : ℕ) :
    slot F.width (F.round shift n x) i = if i < n then slot F.width (x >>> shift) i % 2 ^ F.bits else 0 := by
  rw [round_eq, slot_and, slot_ones ((Nat.sub_lt (Nat.two_pow_pos _) one_pos).trans_le bits_le_base)]
  split <;> simp

/-- The bits that a short shift brings in from the next slot are masked away. -/
theorem slot_shiftRight_mod (fits : shift ≤ F.room + 1) (x i : ℕ) :
    slot F.width (x >>> shift) i % 2 ^ F.bits = slot F.width x i >>> shift % 2 ^ F.bits := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  have := F.has_room
  by_cases small : b < F.bits
  · simp [testBit_slot, show b < F.width by omega, show shift + b < F.width by omega, add_left_comm]
  · simp [small]

theorem light_round (shift n x : ℕ) : Light F.width F.bits (F.round shift n x) := fun i => by
  rw [slot_round]
  split
  exacts [Nat.mod_lt _ (Nat.two_pow_pos _), Nat.two_pow_pos _]

theorem round_lt (shift n x : ℕ) : F.round shift n x < 2 ^ (F.width * n) := by
  rw [round_eq, ones, Nat.one_shiftLeft, Nat.one_shiftLeft]
  refine (Nat.and_le_right.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right bits_le_base 1))).trans_lt ?_
  exact (Nat.mul_div_le _ _).trans_lt (Nat.sub_one_lt (NeZero.ne _))

/-- Rounding divides every weight by `2 ^ shift`, or by more. -/
theorem digits_round_le (fits : shift ≤ F.room + 1) {f : ℕ → ℝ≥0∞} {bound : ℝ≥0∞}
    (le : ((digits F.width x).sum fun i => if i < n then f i else 0) ≤ 2 ^ shift * bound) :
    (digits F.width (F.round shift n x)).sum f ≤ bound := by
  refine (ENNReal.mul_le_mul_iff_right (a := 2 ^ shift) (by simp) (by simp)).1 (le_trans ?_ le)
  rw [← Weighting.sum_const_mul]
  refine ENNReal.tsum_le_tsum fun i => ?_
  simp only [slot_round, slot_shiftRight_mod fits]
  split
  · rw [← mul_assoc, Nat.shiftRight_eq_div_pow]
    refine mul_le_mul' ?_ le_rfl
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mod_le _ (2 ^ F.bits))).trans (Nat.div_mul_le_self (slot F.width x i) (2 ^ shift))
  · simp

theorem digits_round_le' (fits : shift ≤ F.room + 1) {f : ℕ → ℝ≥0∞} {bound : ℝ≥0∞}
    (le : (digits F.width x).sum f ≤ 2 ^ shift * bound) : (digits F.width (F.round shift n x)).sum f ≤ bound :=
  digits_round_le fits (le_trans (Weighting.sum_mono _ fun i => by split <;> simp) le)

/-- **Rounding.** A lower bound in finer units becomes a block. -/
theorem isBlock_round (fits : shift ≤ F.room + 1) (le : ∀ g, F.weigh C x g ≤ 2 ^ shift * (2 ^ F.scale * E g)) :
    F.IsBlock C (F.round shift (2 * C + 1) x) E where
  light := light_round _ _ _
  short := round_lt ..
  le g := digits_round_le' fits (le g)

theorem IsBlock.zero : F.IsBlock C 0 E := ⟨.zero, Nat.two_pow_pos _, fun g => by simp [weigh]⟩

theorem isBlock_nth_cons {l : List ℕ} (later : ∀ c, n = c + 1 → F.IsBlock C (nth 0 l c) E) :
    F.IsBlock C (nth 0 (0 :: l) n) E := by
  cases n with
  | zero => exact .zero
  | succ c => rw [nth_cons_succ]; exact later c rfl

theorem IsBlock.below (block : F.IsBlock C x E) :
    Below F.width x (fun (n : ℤ) i => i = n + C ∧ i ≤ 2 * C) fun g => 2 ^ F.scale * E g := by
  refine fun f g le => le_trans (ENNReal.tsum_le_tsum fun i => ?_) (block.le g)
  by_cases inside : i ≤ 2 * C
  · exact mul_le_mul' le_rfl ((le (i - C) i ⟨by omega, inside⟩).trans_eq (ite_eq_left inside).symm)
  · simp [slot_eq_zero block.short (not_le.1 inside)]

/-! ## Filtering -/

theorem areTaps_safe {count : ℕ} {f : ℕ → ℕ} {a : ℕ → ℝ≥0∞} (le : ∀ t, f t ≤ 2 ^ F.tapScale * a t) :
    F.AreTaps (F.safe (tabulate count f)) a := by
  unfold safe
  cases small : Nat.ble (total (tabulate count f)) (2 ^ F.room)
  · exact ⟨by simp, by simp⟩
  · refine ⟨total_eq _ ▸ Nat.le_of_ble_eq_true small, fun t => ?_⟩
    rw [Bool.cond_true, nth_tabulate]
    split
    exacts [le t, by simp]

theorem AreTaps.nil {a : ℕ → ℝ≥0∞} : F.AreTaps [] a := ⟨by simp, by simp⟩

theorem AreTaps.sum_le {taps : List ℕ} {a : ℕ → ℝ≥0∞} (are : F.AreTaps taps a) {u v : ℕ → ℝ≥0∞} (c : ℝ≥0∞)
    (le : ∀ t, u t ≤ c * v t) : ∑ t ∈ range taps.length, (nth 0 taps t : ℕ) * u t ≤ 2 ^ F.tapScale * (c * ∑' t, a t * v t) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact (ENNReal.sum_le_tsum _).trans (ENNReal.tsum_le_tsum fun t => (mul_le_mul' (are.le t) (le t)).trans_eq (by ring))

/-- **Filtering.** A combination of lower bounds is a lower bound for the combination. -/
theorem AreTaps.dot {taps blocks : List ℕ} {a : ℕ → ℝ≥0∞} (are : F.AreTaps taps a)
    (light : ∀ t, Light F.width F.bits (nth 0 blocks t)) : Light F.width (F.bits + F.room) (dot taps blocks) ∧
      ∀ f v : ℕ → ℝ≥0∞, (∀ t, (digits F.width (nth 0 blocks t)).sum f ≤ 2 ^ F.scale * v t) →
        (digits F.width (dot taps blocks)).sum f ≤ 2 ^ F.tapScale * (2 ^ F.scale * ∑' t, a t * v t) := by
  obtain ⟨light, slots⟩ := Light.linear light are.small has_room.le
  rw [dot_eq]
  exact ⟨light, fun f v each => (digits_linear slots f).trans_le (are.sum_le _ each)⟩

theorem weigh_add (hx : Light F.width (F.bits + F.room) x) (hy : Light F.width (F.bits + F.room) y) (g : ℤ → ℝ≥0∞) :
    F.weigh C (x + y) g = F.weigh C x g + F.weigh C y g := (hx.add hy le_rfl).2 _

/-- Casting out nines: modulo the base minus one, a number is the sum of its digits. -/
theorem modest_of_check (light : Light F.width F.bits x) (check : F.isModest x = true) : Modest F.width F.room x := by
  obtain ⟨short, small⟩ := Bool.and_eq_true_iff.1 check
  replace short := lt_of_shiftRight_eq_zero short
  have few := min_le_left (2 ^ F.room) 10000000
  generalize min (2 ^ F.room) 10000000 = m at short few
  have crude : ∑ i ∈ range m, slot F.width x i < 2 ^ F.width - 1 := calc
    _ ≤ m * (2 ^ F.bits - 1) := by simpa using sum_le_sum (s := range m) fun i _ => Nat.le_sub_one_of_lt (light i)
    _ < 2 ^ F.room * 2 ^ F.bits := Nat.mul_lt_mul_of_le_of_lt few (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.two_pow_pos _)
    _ ≤ _ := by rw [← pow_add, add_comm]; exact Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right one_lt_two has_room)
  have total := Nat.ModEq.sum (s := range m) fun i _ => ((Nat.modEq_sub F.one_lt_base.le).pow i).mul_left (slot F.width x i)
  simp only [one_pow, mul_one] at total
  rw [sum_slots, Nat.mod_eq_of_lt short, Nat.ModEq, Nat.mod_eq_of_lt crude] at total
  refine fun n => le_trans ?_ (total ▸ Nat.le_of_ble_eq_true small)
  calc _ ≤ ∑ i ∈ range (n + m), slot F.width x i := by rw [sum_range_add]; exact Nat.le_add_right _ _
    _ = _ := by simp [add_comm n, sum_range_add, slot_eq_zero short]

end ConcreteGap.Certificate.Format
