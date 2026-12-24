import ThresholdCircuits.Expansions.Defs

/-!
# Arithmetic of counters and prices

Routine facts about the exponents, bounds and excesses of counters that are added up or put one after the other.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {α : Type} {n n' r B B' : ℕ} {κ κ' : Counters}

namespace Counters

@[simp] theorem exponent_zero : exponent r n 0 = 0 := by simp [exponent]

theorem exponent_add : exponent r n (κ + κ') = exponent r n κ + exponent r n κ' := by
  simp only [exponent, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> rfl

theorem exponent_sum (I : Finset α) (κ : α → Counters) : exponent r n (∑ a ∈ I, κ a) = ∑ a ∈ I, exponent r n (κ a) := by
  induction I using Finset.cons_induction <;> simp [exponent_add, *]

@[simp] theorem exponent_only_weight (x : ℤ) : exponent r n (only .weight x) = 0 := by simp [exponent, only]

theorem exponent_congr (h : ∀ i < n, κ i = κ' i) : exponent r n κ = exponent r n κ' :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem exponent_split (h : r ≤ n) : exponent 0 n κ = exponent 0 r κ + exponent r n κ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [exponent, sum_range_add]
  rw [sum_eq_zero (f := fun i => if r ≤ i then _ else _) fun i hi => ite_eq_right (not_le.2 (mem_range.1 hi))]
  simp

theorem append_of_lt (h : r < n) : append n κ κ' r = κ r := ite_eq_left h

@[simp] theorem append_add : append n κ κ' (n + r) = κ' r := by simp [append]

theorem sum_append (I : Finset α) (κ κ' : α → Counters) :
    ∑ a ∈ I, append n (κ a) (κ' a) = append n (∑ a ∈ I, κ a) (∑ a ∈ I, κ' a) := by
  funext r
  simp only [Finset.sum_apply, append]
  split_ifs <;> rfl

theorem exponent_append (h : r ≤ n) : exponent r (n + n') (append n κ κ') = exponent r n κ + exponent 0 n' κ' := by
  rw [exponent, sum_range_add]
  congr 1
  · exact exponent_congr fun _ => append_of_lt
  · exact sum_congr rfl fun i _ => by simp [show r ≤ n + i by omega]

theorem exponent_append_add : exponent (n + r) (n + n') (append n κ κ') = exponent r n' κ' := by
  rw [exponent, sum_range_add, sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.1 hi; omega)]
  simp [exponent]

theorem Bounded.mono (h : κ.Bounded B) (hB : B ≤ B') : κ.Bounded B' := fun r k => (h r k).trans (mod_cast hB)

theorem bounded_zero : Bounded 0 B := fun _ _ => by simp

theorem bounded_only {k : Counter} {x : ℤ} (h : |x| ≤ B) : (only k x).Bounded B := fun _ _ => by
  unfold only; split_ifs <;> simp [h]

theorem Bounded.add (h : κ.Bounded B) (h' : κ'.Bounded B') : (κ + κ').Bounded (B + B') := fun r k =>
  (abs_add_le _ _).trans (add_le_add (h r k) (h' r k))

theorem Bounded.sum (I : Finset α) {κ : α → Counters} (h : ∀ a, (κ a).Bounded B) : (∑ a ∈ I, κ a).Bounded (#I * B) := by
  induction I using Finset.cons_induction with
  | empty => exact bounded_zero
  | cons a I _ ih => rw [sum_cons]; exact ((h a).add ih).mono (by rw [card_cons, add_one_mul]; omega)

theorem Bounded.append (h : κ.Bounded B) (h' : κ'.Bounded B) : (append n κ κ').Bounded B := fun r k => by
  unfold Counters.append; split_ifs; exacts [h _ k, h' _ k]

theorem KnownAt.add_right {ks} {φ : Counters → α} (h : KnownAt r ks φ) (κ₀ : Counters) :
    KnownAt r ks fun κ => φ (κ + κ₀) :=
  fun κ κ' h₁ h₂ => h _ _ (fun i hi => by simp [h₁ i hi]) fun k hk => by simp [h₂ k hk]

theorem KnownAt.add_left {ks} {φ : Counters → α} (h : KnownAt r ks φ) (κ₀ : Counters) :
    KnownAt r ks fun κ => φ (κ₀ + κ) := by
  simpa only [add_comm] using h.add_right κ₀

theorem KnownAt.append {ks} {φ : Counters → α} (h : KnownAt (n + r) ks φ) (κ₀ : Counters) :
    KnownAt r ks fun κ => φ (append n κ₀ κ) := by
  refine fun κ κ' h₁ h₂ => h _ _ (fun i hi => ?_) (by simpa using h₂)
  unfold Counters.append
  split_ifs
  exacts [rfl, h₁ _ (by omega)]

end Counters

namespace Rounds

open Counters

variable (R R' : Rounds) {c : ℝ} (hc : 0 ≤ c)

theorem total_nonneg : 0 ≤ R.total := sum_nonneg fun r _ => R.price_nonneg r

@[simp] theorem excess_zero : R.excess 0 = 0 := by simp [excess]

@[simp] theorem excess_add : R.excess (κ + κ') = R.excess κ + R.excess κ' := by simp [excess, mul_add, sum_add_distrib]

theorem excess_sum (I : Finset α) (κ : α → Counters) : R.excess (∑ a ∈ I, κ a) = ∑ a ∈ I, R.excess (κ a) := by
  induction I using Finset.cons_induction <;> simp [*]

theorem excess_congr (h : ∀ i < R.count, κ i = κ' i) : R.excess κ = R.excess κ' :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

@[simp] theorem excess_only_weight (x : ℤ) : R.excess (only .weight x) = R.total * x := by
  simp [excess, total, only, sum_mul]

/-- An accepted term has a small excess. -/
theorem excess_le {X P : ℤ} (h : Accepted R.count X P κ) : R.excess κ ≤ R.total * P := by
  rw [total, sum_mul]
  exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (mod_cast (h r (mem_range.1 hr)).2) (R.price_nonneg r)

theorem abs_excess_le (h : κ.Bounded B) : |R.excess κ| ≤ R.total * B := by
  rw [total, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [abs_mul, abs_of_nonneg (R.price_nonneg r)]
  exact mul_le_mul_of_nonneg_left (mod_cast h r _) (R.price_nonneg r)

@[simp] theorem free_count : (free n).count = n := rfl
@[simp] theorem free_excess : (free n).excess κ = 0 := by simp [excess, free]
@[simp] theorem free_total : (free n).total = 0 := by simp [total, free]

@[simp] theorem append_count : (R.append R').count = R.count + R'.count := rfl

@[simp] theorem append_excess : (R.append R').excess (Counters.append R.count κ κ') = R.excess κ + R'.excess κ' := by
  rw [excess, append_count, sum_range_add]
  congr 1 <;> exact sum_congr rfl fun i hi => by simp [append, Counters.append, mem_range.1 hi]

@[simp] theorem append_total : (R.append R').total = R.total + R'.total := by
  rw [total, append_count, sum_range_add]
  congr 1 <;> exact sum_congr rfl fun i hi => by simp [append, mem_range.1 hi]

@[simp] theorem scale_count : (R.scale c hc).count = R.count := rfl
@[simp] theorem scale_excess : (R.scale c hc).excess κ = c * R.excess κ := by simp [excess, scale, mul_sum, mul_assoc]
@[simp] theorem scale_total : (R.scale c hc).total = c * R.total := by simp [total, scale, mul_sum]

end Rounds

end ThresholdCircuits
