import CliqueCounting.Definitions

/-! # The arithmetic of exponents in `O(n ^ a)`

These are Mathlib's rules for `=O`, in the form in which the costs need them: the bound is a power of `n`, and what is bounded is
usually a natural number. -/

namespace CliqueCounting.IsBigOPow

open Asymptotics Filter

variable {f g : ℕ → ℝ} {N N' : ℕ → ℕ} {a b : ℝ}

theorem of_le (h : IsBigOPow g a) (le : ∀ n, f n ≤ g n) (nonneg : ∀ n, 0 ≤ f n := by intro; positivity) : IsBigOPow f a :=
  (IsBigO.of_norm_le fun n => (Real.norm_of_nonneg (nonneg n)).trans_le (le n)).trans h

theorem of_le_mul (h : IsBigOPow g a) (c : ℝ) (le : ∀ n, f n ≤ c * g n) (nonneg : ∀ n, 0 ≤ f n := by intro; positivity) :
    IsBigOPow f a :=
  of_le (IsBigO.const_mul_left h c) le nonneg

theorem of_nat_le (h : IsBigOPow (fun n => N' n) a) (le : ∀ n, N n ≤ N' n) : IsBigOPow (fun n => N n) a :=
  h.of_le fun n => Nat.cast_le.2 (le n)

theorem real_mul (h : IsBigOPow f a) (h' : IsBigOPow g b) : IsBigOPow (fun n => f n * g n) (a + b) :=
  IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow a b _ h h' le_rfl

theorem mono (h : IsBigOPow f a) (le : a ≤ b) : IsBigOPow f b :=
  IsBigO.trans h <| Eventually.isBigO <| (eventually_ge_atTop 1).mono fun n pos =>
    (Real.norm_of_nonneg (by positivity)).trans_le (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) le)

theorem const (c : ℕ) (ha : 0 ≤ a) : IsBigOPow (fun _ => c) a :=
  mono ((isBigO_const_one ℝ (c : ℝ) atTop).congr_right fun _ => (Real.rpow_zero _).symm) ha

theorem self : IsBigOPow (fun n => n) 1 := (isBigO_refl _ _).congr_right fun _ => (Real.rpow_one _).symm

theorem add (h : IsBigOPow (fun n => N n) a) (h' : IsBigOPow (fun n => N' n) a) : IsBigOPow (fun n => (N n + N' n : ℕ)) a :=
  (IsBigO.add h h').congr_left fun _ => (Nat.cast_add ..).symm

protected theorem min (h : IsBigOPow (fun n => N n) a) (h' : IsBigOPow (fun n => N' n) b) :
    IsBigOPow (fun n => (min (N n) (N' n) : ℕ)) (min a b) :=
  min_rec' _ (h.of_nat_le fun _ => min_le_left ..) (h'.of_nat_le fun _ => min_le_right ..)

theorem mul (h : IsBigOPow (fun n => N n) a) (h' : IsBigOPow (fun n => N' n) b) :
    IsBigOPow (fun n => (N n * N' n : ℕ)) (a + b) := by
  simpa only [Nat.cast_mul] using h.real_mul h'

theorem const_mul (h : IsBigOPow (fun n => N n) a) (c : ℕ) : IsBigOPow (fun n => (c * N n : ℕ)) a :=
  h.of_le_mul c fun _ => (Nat.cast_mul ..).le

theorem rpow (h : IsBigOPow f a) (hb : 0 ≤ b) : IsBigOPow (fun n => f n ^ b) (a * b) :=
  (IsBigO.rpow hb (.of_forall fun n => Real.rpow_nonneg n.cast_nonneg a) h).congr_right fun n =>
    (Real.rpow_mul n.cast_nonneg a b).symm

theorem pow (h : IsBigOPow (fun n => N n) a) (k : ℕ) : IsBigOPow (fun n => (N n ^ k : ℕ)) (a * k) := by
  simpa only [Real.rpow_natCast, Nat.cast_pow] using h.rpow k.cast_nonneg

theorem ceil (ha : 0 ≤ a) : IsBigOPow (fun n => ⌈(n : ℝ) ^ a⌉₊) a :=
  of_le ((isBigO_refl _ _).add (const 1 ha)) fun n => by simpa using (Nat.ceil_lt_add_one (Real.rpow_nonneg n.cast_nonneg a)).le

/-- The constant can be made to serve all `n > 0`. -/
theorem exists_le (h : IsBigOPow (fun n => N n) a) : ∃ C > 0, ∀ n, 0 < n → N n ≤ C * (n : ℝ) ^ a := by
  obtain ⟨C, hC, bound⟩ := bound_of_isBigO_nat_atTop h
  refine ⟨C, hC, fun n pos => ?_⟩
  have power : 0 < (n : ℝ) ^ a := by positivity
  simpa only [Real.norm_natCast, Real.norm_of_nonneg power.le] using bound power.ne'

/-- A function that is `Ω(n ^ a)` is not `O(n ^ b)` for any smaller `b`. -/
theorem le_exponent (h : IsBigOPow (fun n => N n) b) (c : ℕ) (lower : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ (c * N n : ℕ)) : a ≤ b := by
  obtain ⟨C, -, upper⟩ := (h.const_mul c).exists_le
  refine le_of_not_gt fun lt => ?_
  have large := ((tendsto_rpow_atTop (sub_pos.2 lt)).eventually_gt_atTop C).natCast_atTop
  obtain ⟨n, large, pos, lower⟩ := (large.and ((eventually_gt_atTop 0).and lower)).exists
  rw [Real.rpow_sub (by positivity), lt_div_iff₀ (by positivity)] at large
  exact large.not_ge (lower.trans (upper n pos))

end CliqueCounting.IsBigOPow
