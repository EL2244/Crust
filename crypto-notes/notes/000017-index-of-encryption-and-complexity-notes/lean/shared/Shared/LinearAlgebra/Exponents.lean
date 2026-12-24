import Shared.LinearAlgebra.Limits

/-! # Bounds of the form `n ^ (α + o(1))`

The exponent of a sum is the larger exponent, exponents add in a product and multiply in a composition, and constants and
logarithms have exponent zero. -/

open Filter

namespace Shared.ExponentAtMost

variable {f g : ℕ → ℕ} {α β : ℝ}

theorem eventually_le (hf : ExponentAtMost f α) (h : α < β) : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ β := by
  simpa using hf (β - α) (sub_pos.2 h)

theorem mono (hf : ExponentAtMost f α) (h : α ≤ β) : ExponentAtMost f β := fun _ _ => hf.eventually_le (by linarith)

theorem of_le (hg : ExponentAtMost g α) (h : ∀ n, f n ≤ g n) : ExponentAtMost f α := fun δ hδ =>
  (hg δ hδ).mono fun n le => (Nat.cast_le.2 (h n)).trans le

theorem of_forall_pos (h : ∀ δ > 0, ExponentAtMost f (α + δ)) : ExponentAtMost f α := fun δ hδ =>
  (h (δ / 2) (half_pos hδ)).eventually_le (by linarith)

private theorem eventually_const_le (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

/-- Constant factors make no difference. -/
theorem of_le_mul (C : ℝ) (h : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ C * (n : ℝ) ^ (α + δ)) :
    ExponentAtMost f α := fun δ hδ => by
  filter_upwards [h _ (half_pos hδ), eventually_const_le C (half_pos hδ), eventually_gt_atTop 0] with n le hC pos
  calc (f n : ℝ) ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (α + δ / 2) := le.trans (by gcongr)
    _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.2 pos)]; congr 1; ring

theorem const (c : ℕ) : ExponentAtMost (fun _ => c) 0 := fun δ hδ => by simpa using eventually_const_le c hδ

protected theorem id : ExponentAtMost (fun n => n) 1 := fun δ hδ => by
  filter_upwards [eventually_ge_atTop 1] with n pos
  simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) (by linarith : 1 ≤ 1 + δ)

theorem add (hf : ExponentAtMost f α) (hg : ExponentAtMost g α) : ExponentAtMost (fun n => f n + g n) α :=
  of_le_mul 2 fun δ hδ => by
    filter_upwards [hf δ hδ, hg δ hδ] with n _ _
    push_cast
    linarith

theorem add_const (hf : ExponentAtMost f α) (hα : 0 ≤ α) (c : ℕ) : ExponentAtMost (fun n => f n + c) α :=
  hf.add ((const c).mono hα)

theorem mul (hf : ExponentAtMost f α) (hg : ExponentAtMost g β) : ExponentAtMost (fun n => f n * g n) (α + β) :=
  fun δ hδ => by
    filter_upwards [hf _ (half_pos hδ), hg _ (half_pos hδ), eventually_gt_atTop 0] with n _ _ pos
    calc ((f n * g n : ℕ) : ℝ) ≤ (n : ℝ) ^ (α + δ / 2) * (n : ℝ) ^ (β + δ / 2) := by push_cast; gcongr
      _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.2 pos)]; congr 1; ring

/-- A factor `n ^ o(1)` leaves the exponent as it is. -/
theorem mul_small (hf : ExponentAtMost f α) (hg : ExponentAtMost g 0) : ExponentAtMost (fun n => f n * g n) α :=
  (hf.mul hg).mono (add_zero α).le

theorem const_mul (c : ℕ) (hf : ExponentAtMost f α) : ExponentAtMost (fun n => c * f n) α :=
  ((const c).mul hf).mono (zero_add α).le

theorem pow (hf : ExponentAtMost f α) (k : ℕ) : ExponentAtMost (fun n => f n ^ k) (k * α) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => exact (ih.mul hf).mono (by push_cast; linarith)

theorem pow_small (hf : ExponentAtMost f 0) (k : ℕ) : ExponentAtMost (fun n => f n ^ k) 0 :=
  (hf.pow k).mono (mul_zero _).le

theorem ceil_rpow (hf : ExponentAtMost f α) (hα : 0 ≤ α) {a : ℝ} (ha : 0 < a) :
    ExponentAtMost (fun n => ⌈(f n : ℝ) ^ a⌉₊) (a * α) :=
  of_le_mul 2 fun δ hδ => by
    filter_upwards [hf (δ / a) (by positivity), eventually_ge_atTop 1] with n le pos
    have power : (f n : ℝ) ^ a ≤ (n : ℝ) ^ (a * α + δ) :=
      calc (f n : ℝ) ^ a ≤ ((n : ℝ) ^ (α + δ / a)) ^ a := Real.rpow_le_rpow (Nat.cast_nonneg _) le ha.le
        _ = _ := by rw [← Real.rpow_mul (Nat.cast_nonneg n), add_mul, div_mul_cancel₀ _ ha.ne', mul_comm]
    have one : 1 ≤ (n : ℝ) ^ (a * α + δ) := Real.one_le_rpow (Nat.one_le_cast.2 pos) (by positivity)
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (f n)) a)]

/-- With a larger exponent and a constant added, the bound holds for all `n`. -/
theorem exists_le (hf : ExponentAtMost f α) (h : α < β) : ∃ c, ∀ n, f n ≤ ⌈(n : ℝ) ^ β⌉₊ + c := by
  obtain ⟨N, large⟩ := eventually_atTop.1 (hf.eventually_le h)
  refine ⟨∑ i ∈ Finset.range N, f i, fun n => ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (Nat.cast_le.1 ((large n hn).trans (Nat.le_ceil _))).trans (Nat.le_add_right ..)
  · exact (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left ..)

theorem comp (hf : ExponentAtMost f α) (hg : ExponentAtMost g β) (hα : 0 ≤ α) (hβ : 0 < β) :
    ExponentAtMost (fun n => f (g n)) (α * β) :=
  of_forall_pos fun δ hδ => by
    have pos : 0 < δ / β := by positivity
    obtain ⟨c, le⟩ := hf.exists_le (lt_add_of_pos_right α pos)
    refine (((hg.ceil_rpow hβ.le (by linarith)).add_const (by positivity) c).of_le fun n => le (g n)).mono ?_
    rw [add_mul, div_mul_cancel₀ _ hβ.ne']

/-- A function that is `n ^ o(1)` is still so at an argument that is polynomial in `n`. -/
theorem comp_small (hf : ExponentAtMost f 0) (hg : ExponentAtMost g β) : ExponentAtMost (fun n => f (g n)) 0 :=
  (hf.comp (hg.mono (le_max_left β 1)) le_rfl (zero_lt_one.trans_le (le_max_right ..))).mono (zero_mul _).le

/-- Taking a root divides the exponent. -/
theorem of_pow {k : ℕ} (hf : ExponentAtMost (fun n => f n ^ k) α) (hk : 0 < k) : ExponentAtMost f (α / k) :=
  fun δ hδ => by
    have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    filter_upwards [hf (δ * k) (by positivity)] with n le
    refine le_of_pow_le_pow_left₀ hk.ne' (Real.rpow_nonneg (Nat.cast_nonneg n) _) ?_
    rwa [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n), add_mul, div_mul_cancel₀ _ pos.ne',
      ← Nat.cast_pow]

/-- A power of two that is close to the `k`-th root of `n`. -/
theorem two_pow_log_div {k : ℕ} (hk : 0 < k) : ExponentAtMost (fun n => 2 ^ (Nat.log 2 n / k)) (1 / k) :=
  of_pow (hk := hk) <| (ExponentAtMost.id.add_const zero_le_one 1).of_le fun n => by
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right Nat.two_pos (Nat.div_mul_le_self ..)).trans ?_
    rcases eq_or_ne n 0 with rfl | pos
    · simp
    · exact (Nat.pow_log_le_self 2 pos).trans n.le_succ

theorem log (hf : ExponentAtMost f α) : ExponentAtMost (fun n => Nat.log 2 (f n)) 0 := by
  refine comp_small (f := Nat.log 2) (of_forall_pos fun δ hδ => ?_) hf
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine (((two_pow_log_div k.succ_pos).const_mul (k + 1)).of_le fun n => ?_).mono (by simpa using hk.le)
  exact (Nat.lt_mul_div_succ _ k.succ_pos).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)

end Shared.ExponentAtMost
