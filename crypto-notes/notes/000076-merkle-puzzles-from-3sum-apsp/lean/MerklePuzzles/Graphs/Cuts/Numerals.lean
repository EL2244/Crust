import MerklePuzzles.Graphs.Cuts.Scaling
import MerklePuzzles.Cost.Sums

/-!
# Computing with long numbers

The weights of a cut problem do not fit in a word. Only two things are ever done with them: taking a remainder, and
carrying to obtain the bits of the final answer.
-/

noncomputable section
namespace MerklePuzzles.Cuts
open Finset

section
variable {h K Q : ℕ}

/-- The remainder of `v` modulo `r + 1`. -/
def remainder (r : Fin Q) (v : ℕ) : Fin Q := ⟨v % (r + 1), (Nat.mod_lt _ r.val.succ_pos).trans_le r.2⟩

/-- The value of the place `i` modulo `r + 1`. -/
def placeValue (r : Fin Q) (i : ℕ) : ℕ := remainder r (2 ^ i)

/-- The digit at the place `i`, which is zero beyond the last place. -/
def digit (d : Numeral h K) (i : ℕ) : ℕ := ∑ l : Fin h, if l.val = i then (d l).val else 0

theorem digit_le (d : Numeral h K) (i : ℕ) : digit d i ≤ K := by
  by_cases lt : i < h
  · rw [digit, Fintype.sum_eq_single (⟨i, lt⟩ : Fin h) fun l ne => ite_eq_right (Fin.val_ne_of_ne ne), ite_eq_left rfl]
    exact Fin.is_le _
  · exact (sum_eq_zero fun l _ => ite_eq_right (by omega)).trans_le K.zero_le

/-- What is carried into the place `i`, when the numeral is turned into bits. -/
def carry (d : Numeral h K) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (carry d i + digit d i) / 2

theorem carry_le (d : Numeral h K) (i : ℕ) : carry d i ≤ K := by
  induction i with
  | zero => exact K.zero_le
  | succ i ih => have := digit_le d i; rw [carry]; omega

/-- The digits from the place `i` on, as a number. -/
def high (d : Numeral h K) (i : ℕ) : ℕ := ∑ l : Fin h, if i ≤ l.val then d l * 2 ^ (l.val - i) else 0

theorem high_eq (d : Numeral h K) (i : ℕ) : high d i = digit d i + 2 * high d (i + 1) := by
  simp only [high, digit, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  obtain lt | rfl | gt := lt_trichotomy i l.val
  · rw [ite_eq_left lt.le, ite_eq_right lt.ne', ite_eq_left (Nat.add_one_le_of_lt lt), show l.val - i = l.val - (i + 1) + 1 by omega]
    ring
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right gt.ne, ite_eq_right (by omega), mul_zero, add_zero]

theorem value_div (d : Numeral h K) (i : ℕ) : value d / 2 ^ i = carry d i + high d i := by
  induction i with
  | zero => simp [value, carry, high]
  | succ i ih => rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, high_eq d i, carry]; omega

/-- Carrying gives the bits of the number. -/
theorem testBit_value (d : Numeral h K) (i : ℕ) :
    (value d).testBit i = decide ((carry d i + digit d i) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, value_div, high_eq, ← add_assoc, Nat.add_mul_mod_self_left]

end

/-! ## Their cost -/

variable [Scale] [Model] {h K Q b : ℕ → ℕ} [Param h] [Small h] {a : ℝ}

/-- If each term of a sequence of short numbers follows locally from the one before, then any of the first `n ^ o(1)`
terms is local. -/
theorem local_recursion {X : ℕ → Type} [∀ N, Stored (X N)] (sized : Sized X 0) (s : ∀ N, X N → ℕ → ℕ)
    (next : ∀ N, X N × ℕ × ℕ → ℕ) (succ : ∀ N x i, next N (x, i, s N x i) = s N x (i + 1))
    (poly : Poly b) (short : ∀ N x i, s N x i ≤ b N) (start : Local fun N x => s N x 0) (step : Local next) :
    Local fun N (p : X N × Fin (h N)) => s N p.1 p.2.val := by
  -- The loop stands still once it has reached the term that is wanted.
  refine (Fast.loop_of_bound (a := 0) h (fun N (p : X N × Fin (h N)) t => s N p.1 (min t p.2.val))
    (next := fun N p => if p.2.1 < p.1.2.val then next N (p.1.1, p.2) else p.2.2)
    (.of_local (by simp only [Nat.zero_min]; locality)) .of_local (fun N p t _ => ?_) poly
    fun N p t _ i => ?_).toLocal.of_eq fun N p => by rw [min_eq_right p.2.2.le]
  · dsimp only
    split_ifs with lt
    · rw [min_eq_left lt.le, min_eq_left (Nat.add_one_le_of_lt lt), succ]
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
  · show ite _ _ _ ≤ _
    split_ifs
    exacts [short .., Nat.zero_le _]

theorem local_placeValue [Grows Q a] : Local fun N (p : Fin (Q N) × Fin (h N)) => placeValue p.1 p.2.val :=
  local_recursion .infer (fun N (r : Fin (Q N)) => placeValue r) (fun _ p => remainder p.1 (p.2.2 * 2))
    (fun _ _ _ => by simp [placeValue, remainder, pow_succ]) (.infer Q) (fun _ _ _ => Fin.is_le')
    (by simp only [placeValue, pow_zero]; locality) (by locality)

/-- The remainder of a long number is found from its digits and the remainders of their place values. -/
theorem local_remainder [Grows Q a] :
    Local fun N (p : Fin (Q N) × Numeral (h N) (K N)) => remainder p.1 (value p.2) := by
  have := local_placeValue (Q := Q) (h := h)
  refine .formula (fun N p => remainder p.1 (∑ l : Fin (h N), (p.2 l).val * placeValue p.1 l.val)) fun N p => ?_
  exact Fin.ext ((ZMod.natCast_eq_natCast_iff' ..).1 (by simp [placeValue, remainder, value]))

theorem local_carry [Param b] [Small b] [Small K] :
    Local fun N (p : Numeral (h N) (K N) × Fin (b N)) => carry p.1 p.2.val :=
  local_recursion .infer (fun N (d : Numeral (h N) (K N)) => carry d) (fun _ p => (p.2.2 + digit p.1 p.2.1) / 2)
    (fun _ _ _ => rfl) (.infer K) (fun _ => carry_le) (.param fun _ => 0) (by locality)

theorem local_testBit [Param b] [Small b] [Small K] :
    Local fun N (p : Numeral (h N) (K N) × Fin (b N)) => (value p.1).testBit p.2.val := by
  have := local_carry (h := h) (K := K) (b := b)
  simp only [testBit_value]
  locality

/-- What is carried out of the last place. -/
theorem local_overflow [Small K] : Local fun N (d : Numeral (h N) (K N)) => value d / 2 ^ h N :=
  ((local_carry (h := h) (K := K) (b := fun N => h N + 1)).comp
    (f := fun N d => (d, ⟨h N, Nat.lt_add_one _⟩)) (by locality)).of_eq fun N d => by
      rw [value_div, high, sum_eq_zero fun l _ => ite_eq_right (not_le.2 l.2), add_zero]

end MerklePuzzles.Cuts
