import NumberPartitioning.Parameters.Bias
import Shared.LinearAlgebra.Growth
import Shared.Complexity.PolyTime.Rules
import Shared.LinearAlgebra.GrowthTactic

/-!
# Choosing the parameters (Section 5.6)

In both parts of Theorem 4.2, `k` is the largest power of two for which `m ^ k` stays within a budget `2 ^ ℓ`. By inequality
(4.1) the parties then need `m ^ Θ(m / ℓ²)` copies. For `m = a ℓ²` that is polynomial in `ℓ`, which is part (a). For `m` of
order `ℓ³ / log ℓ` it is still within the budget, which is part (b).
-/

noncomputable section
namespace NumberPartitioning
open Complexity Filter Real

/-- Every polynomial is within the budget from some point on. -/
theorem eventually_within_budget (f : ℕ → ℕ) (h : Shared.PolyBounded f := by fun_prop) :
    ∀ᶠ ℓ in atTop, f ℓ ≤ 2 ^ ℓ := by growth

/-! ## The choice of `k` -/

/-- The largest power of two `k` with `m ^ k ≤ 2 ^ ℓ`. -/
def largestK (m ℓ : ℕ) : ℕ := 2 ^ Nat.log 2 (Nat.log m (2 ^ ℓ))

theorem pow_largestK_le {m ℓ : ℕ} (hm : 1 < m) (long : m ≤ 2 ^ ℓ) : m ^ largestK m ℓ ≤ 2 ^ ℓ :=
  Nat.pow_le_of_le_log (Nat.two_pow_pos ℓ).ne' (Nat.pow_log_le_self 2 (Nat.log_pos hm long).ne')

theorem lt_pow_two_mul_largestK {m : ℕ} (hm : 1 < m) (ℓ : ℕ) : 2 ^ ℓ < m ^ (2 * largestK m ℓ) :=
  Nat.lt_pow_of_log_lt hm (by rw [largestK, ← pow_succ']; exact Nat.lt_pow_succ_log_self one_lt_two _)

/-- With that `k`, the numbers `m` and `R` are parameters of the scheme if they meet these conditions. -/
structure Feasible (m R ℓ : ℕ) : Prop where
  m_large : 1000 ≤ m
  ℓ_le : ℓ ≤ m
  long : m ^ 256 ≤ 2 ^ ℓ
  copies : 2 * m * (m : ℝ) ^ (57.2 * (m / ℓ ^ 2) : ℝ) ≤ R

namespace Feasible
variable {m R ℓ : ℕ}

theorem pow_le (h : Feasible m R ℓ) : m ^ largestK m ℓ ≤ 2 ^ ℓ :=
  pow_largestK_le (by have := h.m_large; omega) ((Nat.le_self_pow (by decide) m).trans h.long)

def parameters (h : Feasible m R ℓ) : Parameters where
  m := m
  k := largestK m ℓ
  R := R
  m_large := h.m_large
  k_power := ⟨_, rfl⟩
  k_le := by
    have two : 2 ^ largestK m ℓ ≤ m ^ largestK m ℓ := Nat.pow_le_pow_left (by have := h.m_large; omega) _
    exact ((Nat.pow_le_pow_iff_right one_lt_two).1 (two.trans h.pow_le)).trans h.ℓ_le
  R_large := by
    have needed := (inv_bias_sq_mem h.m_large h.long h.pow_le (lt_pow_two_mul_largestK (by have := h.m_large; omega) ℓ)).2
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left needed (by positivity)).trans h.copies

end Feasible

/-- Numbers that are computed in polynomial time, and are feasible from some point on, give a family of parameters. -/
theorem exists_parameters {m R ℓ : ℕ → ℕ} (hm : PolyTime m) (hR : PolyTime R) (hℓ : PolyTime ℓ)
    (feasible : ∀ᶠ n in atTop, Feasible (m n) (R n) (ℓ n)) (few : ∀ᶠ n in atTop, R n ≤ 2 ^ ℓ n) :
    ∃ P : ℕ → Parameters, PolyTime P ∧ ∀ᶠ n in atTop, (P n).m = m n ∧ max (P n).R ((P n).m ^ (P n).k) ≤ 2 ^ ℓ n := by
  obtain ⟨n₀, feasible⟩ := eventually_atTop.1 feasible
  let P (n : ℕ) : Parameters := (feasible (max n n₀) (le_max_right _ _)).parameters
  refine ⟨P, ?_, ?_⟩
  · have index : PTime enc fun n : ℕ => max n n₀ := by ptime
    have bits := hm.ptime.pull _ index
    have k : BTime enc fun n => (P n).k := (BTime.const 2).powNat
      (BTime.log (.const 2) (BTime.log bits.btime ((BTime.const 2).powNat (hℓ.ptime.pull _ index))).btime)
    exact PTime.polyTime (f := P)
      (bits.pair ((k.ptime (bits.pbound.of_le fun n => (P n).k_le)).pair (hR.ptime.pull _ index)))
  · filter_upwards [eventually_ge_atTop n₀, few] with n large few
    simp only [P, Feasible.parameters, max_eq_left large, true_and]
    exact max_le few (feasible n large).pow_le

/-! ## Part (a) -/

/-- **The parameters of part (a).** With `m = a ℓ²`, polynomially many copies are enough. -/
theorem parameters_for_part_a {a : ℕ} (ha : 1 ≤ a) : ∃ P : ℕ → Parameters, PolyTime P ∧
    ∀ᶠ ℓ in atTop, (P ℓ).m = a * ℓ ^ 2 ∧ max (P ℓ).R ((P ℓ).m ^ (P ℓ).k) ≤ 2 ^ ℓ := by
  refine exists_parameters (m := fun ℓ => a * ℓ ^ 2) (R := fun ℓ => 2 * (a * ℓ ^ 2) * (a * ℓ ^ 2) ^ (58 * a))
    (ℓ := fun ℓ => ℓ) (by polytime) (by polytime) (by polytime) ?_ (eventually_within_budget _)
  filter_upwards [eventually_ge_atTop 1000, eventually_within_budget fun ℓ => (a * ℓ ^ 2) ^ 256] with ℓ large long
  have le : ℓ ≤ a * ℓ ^ 2 := (Nat.le_self_pow two_ne_zero ℓ).trans (Nat.le_mul_of_pos_left _ ha)
  have ratio : ((a * ℓ ^ 2 : ℕ) / ℓ ^ 2 : ℝ) = a := by
    push_cast
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.2 (by omega)))
  generalize a * ℓ ^ 2 = m at *
  refine ⟨large.trans le, le, long, ?_⟩
  rw [ratio, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ← rpow_natCast]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) ?_) (by positivity)
  push_cast
  linarith [a.cast_nonneg (α := ℝ)]

/-! ## Part (b) -/

/-- The length `m` of the modulus in part (b), for a security parameter of `L` bits. -/
def lengthForPartB (L : ℕ) : ℕ := L ^ 3 / (400 * Nat.clog 2 L)

theorem lengthForPartB_le (L : ℕ) : lengthForPartB L ≤ L ^ 3 := Nat.div_le_self _ _

theorem le_lengthForPartB : ∀ᶠ L : ℕ in atTop, (L : ℝ) ^ 3 / logb 2 L / 1000 ≤ lengthForPartB L / 2 := by
  unfold lengthForPartB
  growth

theorem mul_le_lengthForPartB (c : ℕ) : ∀ᶠ L : ℕ in atTop, c * L ≤ lengthForPartB L := by
  unfold lengthForPartB
  growth

theorem feasible_part_b : ∀ᶠ L : ℕ in atTop, Feasible (lengthForPartB L) (2 ^ L) L := by
  filter_upwards [eventually_ge_atTop 1000, mul_le_lengthForPartB 1, eventually_within_budget fun L => (L ^ 3) ^ 256,
    (by growth : ∀ᶠ L : ℕ in atTop, 2 * (L : ℝ) ^ 3 * 2 ^ (L / 2 : ℝ) ≤ 2 ^ L)] with L large le long room
  have cube := lengthForPartB_le L
  have product : (lengthForPartB L * (400 * Nat.clog 2 L) : ℝ) ≤ L ^ 3 := by exact_mod_cast Nat.div_mul_le_self _ _
  generalize lengthForPartB L = m at *
  refine ⟨by omega, by omega, (Nat.pow_le_pow_left cube _).trans long, ?_⟩
  have m_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have L_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  replace cube : (m : ℝ) ≤ L ^ 3 := by exact_mod_cast cube
  have log_le : logb 2 m ≤ 3 * Nat.clog 2 L := by
    have := logb_le_logb_of_le one_lt_two m_pos cube
    rw [logb_pow] at this
    push_cast at this
    linarith [logb_le_clog_two L]
  have exponent : logb 2 m * (57.2 * (m / L ^ 2)) ≤ L / 2 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left log_le m_pos.le, pow_pos L_pos 3]
  have copies : (m : ℝ) ^ (57.2 * (m / L ^ 2) : ℝ) ≤ 2 ^ (L / 2 : ℝ) := by
    have := rpow_le_rpow_of_exponent_le one_le_two exponent
    rwa [rpow_mul zero_le_two, two_rpow_logb m_pos] at this
  push_cast
  exact (mul_le_mul (by linarith) copies (by positivity) (by positivity)).trans room

/-- **The parameters of part (b).** The number of copies, and `m ^ k`, are about the security parameter `n`. -/
theorem parameters_for_part_b : ∃ P : ℕ → Parameters, PolyTime P ∧
    ∀ᶠ n in atTop, (P n).m = lengthForPartB (Nat.clog 2 n) ∧ max (P n).R ((P n).m ^ (P n).k) ≤ 2 ^ Nat.clog 2 n := by
  have copies : PTime enc fun n : ℕ => 2 ^ Nat.clog 2 n := by
    refine ((BTime.const 2).powNat (by ptime)).ptime ((PTime.pbound (n := fun n => 2 * n + 1) (by ptime)).of_le fun n => ?_)
    rcases le_or_gt n 1 with small | large
    · simp [Nat.clog_of_right_le_one small]
    · exact (Nat.pow_clog_lt_mul one_lt_two (by omega)).le.trans (Nat.le_succ _)
  exact exists_parameters (by unfold lengthForPartB; polytime) copies.polyTime (by polytime)
    ((Nat.tendsto_clog_atTop one_lt_two).eventually feasible_part_b) (.of_forall fun _ => le_rfl)

theorem tendsto_two_pow_mul {c : ℕ} (hc : 1 ≤ c) : Tendsto (fun ℓ : ℕ => 2 ^ (c * ℓ)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_id.const_mul_atTop' hc)

/-- On lists of `N = 2 ^ (c L)` numbers, cancelling `m / 2` bits beats every `g = o(log³ N / log log N)`. -/
theorem le_half_lengthForPartB {g : ℕ → ℝ} (hg : g =o[atTop] fun N => logb 2 N ^ 3 / logb 2 (logb 2 N)) {c : ℕ}
    (hc : 1 ≤ c) : ∀ᶠ L : ℕ in atTop, g (2 ^ (c * L)) ≤ lengthForPartB L / 2 := by
  have one_le : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have c_pos : (0 : ℝ) < c := one_pos.trans_le one_le
  filter_upwards [(tendsto_two_pow_mul hc).eventually (hg.def (by positivity : (0 : ℝ) < 1 / (1000 * c ^ 3))),
    le_lengthForPartB, eventually_gt_atTop 1] with L small enough large
  have one_lt : (1 : ℝ) < L := by exact_mod_cast large
  have log_pos := logb_pos one_lt_two one_lt
  have log_le : logb 2 L ≤ logb 2 (c * L) :=
    logb_le_logb_of_le one_lt_two (by linarith) (le_mul_of_one_le_left L.cast_nonneg one_le)
  rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow, Nat.cast_mul, norm_eq_abs, norm_eq_abs,
    abs_of_nonneg (div_nonneg (by positivity) (log_pos.le.trans log_le))] at small
  generalize logb 2 L = l at *
  calc g (2 ^ (c * L)) ≤ 1 / (1000 * c ^ 3) * ((c * L) ^ 3 / logb 2 (c * L)) := (le_abs_self _).trans small
    _ ≤ 1 / (1000 * c ^ 3) * ((c * L) ^ 3 / l) := by gcongr
    _ = L ^ 3 / l / 1000 := by field_simp
    _ ≤ _ := enough

end NumberPartitioning
