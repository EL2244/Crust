import ShannonKEM.Quantum.Solver.Tails
/-!
# The solver's constants

The test accepts uniform inputs with probability `α`, and the solver looks for inputs that raise this
by more than `τ`. Such a change shows after about `K` runs. The walks of the search balance just below
`α + τ`, and the counts that locate the errors have a threshold about half way between `α` and that.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Real

/-- A plan, with the relations between its numbers. -/
structure Tuning extends Plan where
  (α τ K : ℝ)
  /-- The price of a run. -/
  price : ℝ
  /-- A selection gets about `1 + ρ` walks. -/
  ρ : ℝ
  α_nonneg : 0 ≤ α
  τ_pos : 0 < τ
  ρ_nonneg : 0 ≤ ρ
  batch_pos : 0 < batch
  le_one : α + τ ≤ 1
  visible : α * (1 - α) + 2 * (1 - α) * τ ≤ K * τ ^ 2
  balance : α + 997 / 1000 * τ ≤ walk.balance ∧ walk.balance ≤ α + 9975 / 10000 * τ
  length_mem : 2 ^ 16 * K ≤ length ∧ length ≤ 65537 * K
  quit_eq : quit = 1 / (1 + ρ * (1 - walk.balance))
  counts_ge : 214 * K ≤ (counts * batch : ℕ)
  threshold_eq : threshold = ⌈(α + 4427 / 10000 * τ) * (counts * batch : ℕ)⌉₊
  /-- One selection takes only a tiny part of the search. -/
  cheap : price * K ≤ 1 / 2 ^ 28 * (3 / 2) ∧ ρ * (price * K * τ) ≤ 1 / 2 ^ 27 ∧ price * batch ≤ 1 / 2500
  /-- The chance that a hopeless walk survives, 2^-420, is negligible. -/
  dear : (1 / 2) ^ 400 ≤ price * K * τ

theorem exp_le_half_pow {x : ℝ} (n : ℕ) (h : x ≤ -(6938 / 10000 * n)) : exp x ≤ (1 / 2) ^ n := by
  rw [← exp_log (show (0 : ℝ) < (1 / 2) ^ n by positivity), exp_le_exp, log_pow, one_div, log_inv]
  have n0 := Nat.cast_nonneg (α := ℝ) n
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le n0]

/-- Even without any variance, a change by `τ` takes `1 / τ` runs to show. -/
theorem one_le_of_visible {α τ K : ℝ} (τ0 : 0 < τ) (α0 : 0 ≤ α) (le_one : α + τ ≤ 1)
    (visible : α * (1 - α) + 2 * (1 - α) * τ ≤ K * τ ^ 2) : 1 ≤ K * τ ∧ 1 ≤ K := by
  have first : 1 ≤ K * τ := le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left le_one α0, mul_le_mul_of_nonneg_left le_one τ0.le,
      sq_nonneg τ]) τ0
  exact ⟨first, le_of_mul_le_mul_right (by linarith) τ0⟩

namespace Tuning
variable (T : Tuning)

theorem one_le : 1 ≤ T.K * T.τ := (one_le_of_visible T.τ_pos T.α_nonneg T.le_one T.visible).1

theorem K_pos : 0 < T.K := pos_of_mul_pos_left (one_pos.trans_le T.one_le) T.τ_pos.le

/-- The price of `K τ` runs, which is twice what it takes to reject a wrong guess. -/
def toll : ℝ := T.price * T.K * T.τ

theorem toll_pos : 0 < T.toll := (pow_pos one_half_pos _).trans_le T.dear

theorem toll_le : T.toll ≤ T.τ / 2 ^ 27 := by
  rw [toll]
  linarith [mul_le_mul_of_nonneg_right T.cheap.1 T.τ_pos.le, T.τ_pos]

theorem price_pos : 0 < T.price :=
  pos_of_mul_pos_left (pos_of_mul_pos_left T.toll_pos T.τ_pos.le) T.K_pos.le

theorem variance_le {r s : ℝ} (s0 : 0 ≤ s) (low : T.α + s ≤ r) (high : r ≤ T.α + T.τ) :
    r * (1 - r) + s ≤ T.K * T.τ ^ 2 := by
  linarith [T.visible, sq_nonneg (r - T.α),
    mul_le_mul_of_nonneg_left high (show 0 ≤ 1 - T.α by linarith [T.le_one])]

/-- The count tells a rate near `α` from one near `α + τ`. -/
theorem count_is_right {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (r ≤ T.α + 162 / 10000 * T.τ → 1 - fewer r (T.counts * T.batch) T.threshold ≤ (1 / 2) ^ 28) ∧
    (T.α + 8692 / 10000 * T.τ ≤ r → fewer r (T.counts * T.batch) T.threshold ≤ (1 / 2) ^ 28) := by
  have τ0 := T.τ_pos
  have K0 := T.K_pos
  have α0 := T.α_nonneg
  have many := T.counts_ge
  have ζ := T.variance_le (r := T.α + 4427 / 10000 * T.τ) (s := 4265 / 10000 * T.τ) (by positivity)
    (by linarith) (by linarith)
  rw [T.threshold_eq]
  generalize T.counts * T.batch = n at many
  have small : exp (-(n * ((4265 / 10000 * T.τ) ^ 2 / (2 * (T.K * T.τ ^ 2))))) ≤ (1 / 2) ^ 28 := by
    refine exp_le_half_pow _ (neg_le_neg ?_)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    push_cast
    linarith [mul_le_mul_of_nonneg_right many (sq_nonneg T.τ), mul_nonneg K0.le (sq_nonneg T.τ)]
  exact ⟨fun h => (one_sub_fewer_le h0 (by linarith [T.le_one]) (by positivity) (by linarith) ζ
      (Nat.le_ceil _)).trans small,
    fun h => (fewer_le h1 (by positivity) (by positivity) (by linarith) ζ
      (Nat.ceil_lt_add_one (by positivity)).le).trans small⟩

end Tuning

/-- There is a walk that balances where it should, with steps that are not too long. -/
theorem exists_walk {α τ K : ℝ} (α0 : 0 ≤ α) (τ0 : 0 < τ) (le_one : α + τ ≤ 1) (hK : 1 ≤ K * τ ∧ 1 ≤ K) :
    ∃ w : Walk, (α + 997 / 1000 * τ ≤ w.balance ∧ w.balance ≤ α + 9975 / 10000 * τ) ∧
      w.unit ≤ 2001 * K := by
  obtain ⟨Kτ, K1⟩ := hK
  have round {x : ℝ} (h : 0 ≤ x) : ∃ n : ℕ, x ≤ n ∧ n < x + 1 :=
    ⟨⌈x⌉₊, Nat.le_ceil x, Nat.ceil_lt_add_one h⟩
  obtain ⟨unit, u0, u1⟩ := round (show 0 ≤ 2000 * K by linarith)
  have pos : (0 : ℝ) < unit := by linarith
  have fine : 2000 ≤ unit * τ := by linarith [mul_le_mul_of_nonneg_right u0 τ0.le]
  obtain ⟨down, d0, d1⟩ := round (show 0 ≤ (α + 997 / 1000 * τ) * unit by positivity)
  have lt : down < unit := Nat.cast_lt (α := ℝ).1
    (by linarith [mul_le_mul_of_nonneg_right le_one pos.le])
  let w : Walk := ⟨unit - down, down, Nat.sub_pos_of_lt lt⟩
  have hw : w.unit = unit := by simp [w, Walk.unit, Nat.cast_sub lt.le]
  have hb : w.balance = down / unit := by rw [Walk.balance, hw]
  refine ⟨w, ?_, hw.trans_le (by linarith)⟩
  rw [hb, le_div_iff₀ pos, div_le_iff₀ pos]
  exact ⟨d0, by linarith⟩

end ShannonKEM.KEM.Solver
