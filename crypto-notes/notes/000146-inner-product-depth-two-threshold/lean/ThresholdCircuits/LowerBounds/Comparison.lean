import ThresholdCircuits.Definitions
import ThresholdCircuits.LowerBounds.LowRank
import Shared.Probability.Basic

/-!
# A bottom gate is nearly a matrix of low rank

A bottom gate compares a number that depends on `x` with a number that depends on `y`. A comparison is a sum of `n + 1`
tests of equality, and after hashing each test has low rank. This is the reduction of Alman and Williams.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset

variable {n : ℕ}

/-- `f` compares a real function of `x` with a real function of `y`. -/
def IsComparison (f : Bits n → Bits n → Bool) : Prop := ∃ a b : Bits n → ℝ, ∀ x y, f x y ↔ b y ≤ a x

theorem isComparison_gate (g : ThresholdGate (Fin n ⊕ Fin n)) : IsComparison fun x y => g.eval (Sum.elim x y) :=
  ⟨fun x => ∑ i, if x i then g.weight (.inl i) else 0, fun y => g.threshold - ∑ i, if y i then g.weight (.inr i) else 0,
    fun x y => by dsimp only; rw [ThresholdGate.eval, decide_eq_true_eq, Fintype.sum_sum_type, sub_le_iff_le_add]; rfl⟩

theorem isComparison_input : ∀ i : Fin n ⊕ Fin n, IsComparison fun x y => Sum.elim x y i
  | .inl i => ⟨fun x => if x i then 1 else 0, fun _ => 1, fun x y => by cases h : x i <;> simp [h]⟩
  | .inr i => ⟨fun _ => 0, fun y => if y i then 0 else 1, fun x y => by cases h : y i <;> simp [h]⟩

/-- Only the order of the values matters. -/
theorem IsComparison.exists_nat {f : Bits n → Bits n → Bool} (h : IsComparison f) :
    ∃ a b : Bits n → ℕ, (∀ x, a x ≤ 2 ^ n) ∧ (∀ y, b y ≤ 2 ^ n) ∧ ∀ x y, f x y ↔ b y < a x := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨fun x => #{z | b z ≤ a x}, fun y => #{z | b z < b y}, fun _ => (card_le_univ _).trans (by simp),
    fun _ => (card_le_univ _).trans (by simp), fun x y => (h x y).trans ⟨fun le => card_lt_card ?_, fun lt => ?_⟩⟩
  · exact ⟨fun z hz => mem_filter.2 ⟨mem_univ z, (mem_filter.1 hz).2.le.trans le⟩,
      fun sub => lt_irrefl _ (mem_filter.1 (sub (mem_filter.2 ⟨mem_univ y, le⟩))).2⟩
  · exact le_of_not_gt fun gt =>
      lt.not_ge (card_le_card fun z hz => mem_filter.2 ⟨mem_univ z, (mem_filter.1 hz).2.trans_lt gt⟩)

/-- `b < a` if and only if, at some binary place `j`, the digit of `b` is 0, that of `a` is 1, and all higher digits are
equal. -/
theorem compare_eq_sum {a b k : ℕ} (h : a < 2 ^ k) :
    ∑ j ∈ range k, (if a / 2 ^ j = b / 2 ^ j + 1 ∧ b / 2 ^ j % 2 = 0 then 1 else 0 : ℤ) = if b < a then 1 else 0 := by
  have (k : ℕ) : ∑ j ∈ range k, (if a / 2 ^ j = b / 2 ^ j + 1 ∧ b / 2 ^ j % 2 = 0 then 1 else 0 : ℤ) +
      (if b / 2 ^ k < a / 2 ^ k then 1 else 0) = if b < a then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, sum_range_succ, add_assoc, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1
      split_ifs <;> omega
  rw [← this k, Nat.div_eq_of_lt h, ite_eq_right (Nat.not_lt_zero _), add_zero]

/-- Two different values rarely have the same hash. -/
theorem pr_collision_le {α : Type} [Fintype α] [DecidableEq α] (q : ℕ) [NeZero q] (u v : α) :
    ((unif (α → ZMod q)).pr fun hash => u ≠ v ∧ hash u = hash v) ≤ 1 / q := by
  by_cases h : u = v
  · simp [h]
  let difference := AddMonoidHom.mk' (fun hash : α → ZMod q => hash u - hash v) fun _ _ => add_sub_add_comm _ _ _ _
  have uniform := law_of_surjective difference fun z => ⟨fun t => if t = v then 0 else z, by simp [difference, h]⟩
  simpa [difference, h, sub_eq_zero] using (pr_eq_of_unif uniform 0).le

/-- Hashing to `q` values turns a comparison into a random integer matrix of low rank that is rarely wrong at any
entry. -/
theorem IsComparison.exists_hashed {f : Bits n → Bits n → Bool} (h : IsComparison f) (q : ℕ) [NeZero q] :
    ∃ T : (ZMod (2 ^ n + 2) → ZMod q) → Bits n → Bits n → ℤ,
      (∀ hash, LowRank ℤ (T hash) ((n + 1) * q) ∧ ∀ x y, |T hash x y| ≤ n + 1) ∧
      ∀ x y, ((unif _).pr fun hash => T hash x y ≠ if f x y then 1 else 0) ≤ (n + 1) / q := by
  obtain ⟨a, b, ha, hb, eq⟩ := h.exists_nat
  let u (x : Bits n) (j : ℕ) : ZMod (2 ^ n + 2) := (a x / 2 ^ j : ℕ)
  let v (y : Bits n) (j : ℕ) : ZMod (2 ^ n + 2) := (b y / 2 ^ j + 1 : ℕ)
  have same (x y j) : u x j = v y j ↔ a x / 2 ^ j = b y / 2 ^ j + 1 := by
    have := (Nat.div_le_self (a x) (2 ^ j)).trans (ha x)
    have := (Nat.div_le_self (b y) (2 ^ j)).trans (hb y)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  clear_value u v
  refine ⟨fun hash x y => ∑ j ∈ range (n + 1), if hash (u x j) = hash (v y j) ∧ b y / 2 ^ j % 2 = 0 then 1 else 0,
    fun hash => ⟨(LowRank.sum (R := q) _ fun j => ?_).mono (by simp), fun x y => ?_⟩, fun x y => ?_⟩
  · exact ⟨ZMod q, inferInstance, fun z x => if hash (u x j) = z then 1 else 0,
      fun z y => if z = hash (v y j) ∧ b y / 2 ^ j % 2 = 0 then 1 else 0, by simp, fun x y => by
        simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]⟩
  · exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun _ => 1) fun j _ => by split_ifs <;> simp).trans (by simp))
  refine le_trans (Law.pr_mono _ fun hash wrong => ?_) ((Law.pr_exists_mem_le_card_mul _ (range (n + 1)) (p := 1 / q)
    (E := fun j (hash : ZMod (2 ^ n + 2) → ZMod q) => u x j ≠ v y j ∧ hash (u x j) = hash (v y j)) fun j _ => ?_).trans
    (by simp [div_eq_mul_inv]))
  · by_contra none
    refine wrong (Eq.trans (sum_congr rfl fun j hj => if_congr (and_congr_left' ?_) rfl rfl)
      ((compare_eq_sum ((ha x).trans_lt (Nat.pow_lt_pow_succ one_lt_two))).trans (if_congr (eq x y).symm rfl rfl)))
    exact Iff.trans ⟨fun h => by_contra fun ne => none ⟨j, hj, ne, h⟩, congrArg hash⟩ (same x y j)
  exact pr_collision_le q _ _

end ThresholdCircuits.LowerBounds
