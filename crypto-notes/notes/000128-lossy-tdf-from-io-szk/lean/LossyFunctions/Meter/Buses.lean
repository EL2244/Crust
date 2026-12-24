import Shared.Cryptography.OneWay.Losses
import Shared.Probability.Coupling
import Shared.Probability.Concentration.Binomial

/-!
# The wait for the first bus

The paper's weights are exponentially distributed. Here they are the finite version of the same thing: `D` buses arrive
at independent uniform times below `M`, and the weight is the time of the first. So no logarithms have to be computed.

Equation (9.1) becomes `firstBus_min`. To learn the wait, as long as it is below `A`, first draw the number `j` of buses
that come before `A`, which is binomial, and then draw the first of `j` times below `A`. The second stage does not
involve `M`.
-/

noncomputable section
namespace LossyFunctions.Meter
open Finset

/-- A uniform number below `M`. -/
def below (M : ℕ) : Law ℕ := unifOn (range (max M 1)) (nonempty_range_iff.2 (by omega))

/-- The least of `j` uniform numbers below `M`, or `M` if there are none. -/
def firstBus (M : ℕ) : ℕ → Law ℕ
  | 0 => .pure M
  | j + 1 => (firstBus M j).bind fun x => (below M).map (min x)

variable {A M N : ℕ}

theorem ex_below (pos : 0 < M) (φ : ℕ → ℝ) : (below M).ex φ = (∑ x ∈ range M, φ x) / M := by
  rw [below, ex_unifOn, max_eq_left pos, card_range]

theorem lt_of_mem_below (pos : 0 < M) {x : ℕ} (h : x ∈ (below M).support) : x < M := by
  rw [below, support_unifOn, mem_range] at h
  omega

theorem ex_firstBus_succ (M j : ℕ) (φ : ℕ → ℝ) :
    (firstBus M (j + 1)).ex φ = (firstBus M j).ex fun x => (below M).ex fun y => φ (min x y) := rfl

theorem le_of_mem_firstBus {j x : ℕ} (h : x ∈ (firstBus M j).support) : x ≤ M := by
  induction j generalizing x with
  | zero => exact le_of_eq (by simpa [firstBus] using h)
  | succ j ih =>
    obtain ⟨y, hy, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨z, -, rfl⟩ := Law.mem_support_map.1 h
    exact (min_le_left _ _).trans (ih hy)

/-! ## Changing the unit of time -/

theorem below_div (hN : 0 < N) (hM : 0 < M) (φ : ℕ → ℝ) : ((below (N * M)).ex fun x => φ (x / N)) = (below M).ex φ := by
  have sum (M : ℕ) : ∑ x ∈ range (N * M), φ (x / N) = N * ∑ x ∈ range M, φ x := by
    induction M with
    | zero => simp
    | succ M ih =>
      have block : ∀ x ∈ range N, φ ((N * M + x) / N) = φ M := fun x hx => by
        rw [Nat.mul_add_div hN, Nat.div_eq_of_lt (mem_range.1 hx), add_zero]
      rw [Nat.mul_succ, sum_range_add, ih, sum_congr rfl block, sum_range_succ]
      simp [mul_add]
  rw [ex_below (Nat.mul_pos hN hM), ex_below hM, sum, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hN.ne')]

theorem firstBus_div (hN : 0 < N) (hM : 0 < M) (j : ℕ) (φ : ℕ → ℝ) :
    ((firstBus (N * M) j).ex fun x => φ (x / N)) = (firstBus M j).ex φ := by
  have min_div (x y : ℕ) : min x y / N = min (x / N) (y / N) :=
    Monotone.map_min (f := (· / N)) fun _ _ => Nat.div_le_div_right
  induction j generalizing φ with
  | zero => exact congrArg φ (Nat.mul_div_cancel_left M hN)
  | succ j ih =>
    rw [ex_firstBus_succ, ex_firstBus_succ, ← ih]
    refine Law.ex_congr _ fun x => ?_
    simp only [min_div]
    exact below_div hN hM fun y => φ (min (x / N) y)

/-! ## Watching only until the time `A` -/

theorem below_min (pos : 0 < A) (le : A ≤ M) (φ : ℕ → ℝ) :
    ((below M).ex fun y => φ (min y A)) = A / M * (below A).ex φ + (1 - A / M) * φ A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have early : ∀ y ∈ range A, φ (min y A) = φ y := fun y hy => by rw [min_eq_left (mem_range.1 hy).le]
  have late : ∀ y ∈ range d, φ (min (A + y) A) = φ A := fun y _ => by rw [min_eq_right (Nat.le_add_right _ _)]
  have : (0 : ℝ) < A := Nat.cast_pos.2 pos
  rw [ex_below (by omega), ex_below pos, sum_range_add, sum_congr rfl early, sum_congr rfl late, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add]
  field_simp
  ring

theorem pr_below_lt (pos : 0 < M) (le : A ≤ M) : (below M).pr (· < A) = A / M := by
  have : (range M).filter (· < A) = range A := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [below, pr_unifOn, max_eq_left pos, this, card_range, card_range]

/-- **Two ways to draw the same wait.** -/
theorem firstBus_min (pos : 0 < A) (le : A ≤ M) (D : ℕ) (φ : ℕ → ℝ) :
    ((firstBus M D).ex fun x => φ (min x A)) = (binomial D (A / M)).ex fun j => (firstBus A j).ex φ := by
  induction D generalizing φ with
  | zero => simp [binomial_zero, firstBus, le]
  | succ D ih =>
    have one : (A / M : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.2 (by omega))).2 (Nat.cast_le.2 le)
    let ψ (z : ℕ) : ℝ := A / M * ((below A).ex fun y => φ (min z y)) + (1 - A / M) * φ z
    calc _ = (firstBus M D).ex fun x => ψ (min x A) := by
          rw [ex_firstBus_succ]
          refine Law.ex_congr _ fun x => ?_
          have := below_min pos le fun y => φ (min (min x A) y)
          rw [show min (min x A) A = min x A by omega] at this
          exact (Law.ex_congr _ fun y => congrArg φ (by omega)).trans this
      _ = _ := by
          rw [ih, binomial_succ, Law.ex_bind, ex_coin (by positivity) one]
          simp [ψ, Law.ex_add, Law.ex_const_mul, Nat.add_comm 1, ex_firstBus_succ]

/-- The chance that no bus has come by then. -/
theorem pr_le_firstBus (pos : 0 < M) (le : A ≤ M) (j : ℕ) : (firstBus M j).pr (A ≤ ·) = (1 - A / M) ^ j := by
  have one : (below M).pr (A ≤ ·) = 1 - A / M := by
    rw [← pr_below_lt pos le, ← Law.pr_not]
    exact Law.pr_congr _ fun _ => by omega
  induction j with
  | zero => simp [firstBus, Law.pr_pure, le]
  | succ j ih =>
    rw [firstBus, Law.pr_bind, pow_succ, ← ih, Law.pr_eq (firstBus M j), ← Law.ex_mul_const]
    refine Law.ex_congr _ fun x => ?_
    by_cases h : A ≤ x <;> simp [h, one]

/-- An event of probability `1 / M` is not missed for much longer than `M` trials. -/
theorem pow_le_inv_two_pow {p : ℝ} {k R : ℕ} (one : p ≤ 1) (often : 1 ≤ M * p) (many : M * k ≤ R) :
    (1 - p) ^ R ≤ 1 / 2 ^ k := by
  have pos : 0 < p := pos_of_mul_pos_right (one_pos.trans_le often) M.cast_nonneg
  refine (Real.one_sub_pow_le_exp_neg_mul one R).trans (Cryptography.exp_neg_le_one_div_two_pow ?_)
  calc (k : ℝ) ≤ M * p * k := le_mul_of_one_le_left k.cast_nonneg often
    _ = (M * k : ℕ) * p := by push_cast; ring
    _ ≤ R * p := by gcongr

/-- Close chances give close numbers of buses. -/
theorem close_binomial {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (D : ℕ) :
    Close (D * |p - q|) (binomial D p) (binomial D q) := by
  have one : Close |p - q| (coin p) (coin q) := statDist_coin p0 p1 q0 q1 ▸ close_statDist _ _
  exact (((one.iid (Fin D)).map _).map _).mono (by simp)

end LossyFunctions.Meter
