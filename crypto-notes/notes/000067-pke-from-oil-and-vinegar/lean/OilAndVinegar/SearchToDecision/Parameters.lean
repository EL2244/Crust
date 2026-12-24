import OilAndVinegar.SearchToDecision.Guess
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# The numbers in Step 1 (Section 6.2)

First, how often the solver has to repeat its calls. Second, the size of the oil-and-vinegar instances that the
reduction solves, when it is given a distinguisher at side `s`. We take `n = ⌊s ^ (1 - c)⌋` variables, slightly fewer
than the paper.
-/

noncomputable section
namespace OilAndVinegar.Search
open Filter Real Shared
open Fintype (card)

variable (F : Type) [Field F] [Fintype F]

/-! ## The number of repetitions -/

/-- The number `m` of attempts, and of calls for each guess, when all the other sizes and `Q` are at most `N`. -/
def repetitions (N : ℕ) : ℕ := 16 * card F * N ^ 5

/-- The solver then fails with probability at most this number times `q ^ (n - v)`. -/
def failureFactor (N : ℕ) : ℕ := N ^ 2 * card F * (16 * N ^ 4 + 2) + 1

/-- The solver's bound on its failure rate, for the tolerance `η = 1 / (4 N²)`. -/
theorem failure_le {n o v N : ℕ} (positive : 0 < N) (hn : n ≤ N) (ho : o ≤ N) (hv : v ≤ N) :
    o * n * (card F * voteError F n v (repetitions F N) (1 / (4 * N ^ 2))) + (3 / 4) ^ repetitions F N ≤
      failureFactor F N * (card F : ℝ) ^ ((n : ℝ) - v) := by
  have one_le_N : (1 : ℝ) ≤ N := Nat.one_le_cast.2 positive
  have one_le_q : (1 : ℝ) ≤ card F := Nat.one_le_cast.2 Fintype.card_pos
  have m_eq : (repetitions F N : ℝ) = 16 * card F * N ^ 5 := by simp [repetitions]
  rw [rpow_sub (by linarith), rpow_natCast, rpow_natCast, voteError, failureFactor]
  generalize repetitions F N = m at m_eq ⊢
  push_cast
  generalize (card F : ℝ) = q at *
  -- Both exponentially small terms are at most `q ^ (n - v)`.
  have tail {x : ℝ} (large : N * q ≤ x) : exp (-x) ≤ q ^ n / q ^ v := by
    have : q ^ v ≤ exp x := calc
      _ ≤ q ^ N := pow_le_pow_right₀ one_le_q hv
      _ ≤ exp q ^ N := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp q]) N
      _ ≤ exp x := by rwa [← exp_nat_mul, exp_le_exp]
    rw [exp_neg, ← one_div]
    gcongr
    exact one_le_pow₀ one_le_q
  have calls : exp (-(2 * m * (1 / (4 * N ^ 2)) ^ 2)) ≤ q ^ n / q ^ v := tail <| calc
    N * q ≤ 2 * (N * q) := le_mul_of_one_le_left (by positivity) one_le_two
    _ = _ := by rw [m_eq]; field_simp; ring
  have attempts : (3 / 4 : ℝ) ^ m ≤ q ^ n / q ^ v := calc
    _ = (1 - 1 / 4 : ℝ) ^ m := by norm_num
    _ ≤ exp (-(m * (1 / 4))) := one_sub_pow_le_exp_neg_mul (by norm_num) m
    _ ≤ _ := tail <| calc
      N * q ≤ 4 * N ^ 4 * (N * q) := le_mul_of_one_le_left (by positivity) (by linarith [one_le_pow₀ (n := 4) one_le_N])
      _ = _ := by rw [m_eq]; ring
  calc _ ≤ N * N * (q * (q ^ n / q ^ v / (1 / (4 * N ^ 2)) ^ 2 + 2 * (q ^ n / q ^ v))) + q ^ n / q ^ v := by gcongr
    _ = _ := by field_simp; ring

/-! ## The instances that are solved at side `s` -/

/-- The number `n` of variables. The reduction adds `v = s - n` more. -/
def variablesAt (c : ℝ) (s : ℕ) : ℕ := ⌊(s : ℝ) ^ (1 - c)⌋₊

variable {c g : ℝ} (c_pos : 0 < c) (c_small : c ≤ 1 / 10)

include c_small in
theorem tendsto_variablesAt : Tendsto (variablesAt c) atTop atTop := by
  unfold variablesAt
  growth

include c_small in
/-- A size that is polynomial in `s` is polynomial in `n`. -/
theorem exists_le_variablesAt_pow {f : ℕ → ℕ} (polynomial : PolyBounded f) :
    ∃ C : ℕ, ∀ᶠ s in atTop, f s ≤ variablesAt c s ^ C := by
  obtain ⟨C, bound⟩ := polyBounded_iff_eventually.1 polynomial
  have square : ∀ᶠ s in atTop, s ≤ variablesAt c s ^ 2 := by growth
  refine ⟨2 * C, ?_⟩
  filter_upwards [bound, square] with s bound square
  exact bound.trans (pow_mul (variablesAt c s) 2 C ▸ Nat.pow_le_pow_left square C)

include c_pos c_small

theorem variablesAt_lt : ∀ᶠ s in atTop, variablesAt c s < s := by growth

theorem polyBounded_variablesAt : PolyBounded (variablesAt c) :=
  PolyBounded.id.of_eventually_le ((variablesAt_lt c_pos c_small).mono fun _ => le_of_lt)

/-- The oil space is large enough for outputs of side `s ^ (1 - 3 c)`, and the forms are enough for `s ^ (g / 2)`
samples. -/
theorem enough_room (g_pos : 0 < g) {r : ℕ → ℝ} {K : ℕ → ℕ} (range : InRange g c r K) :
    ∀ᶠ s : ℕ in atTop, ∀ t k : ℕ, t ≤ (s : ℝ) ^ (1 - 3 * c) → k ≤ (s : ℝ) ^ (g / 2) →
      let n := variablesAt c s
      2 * t ≤ oilDimension (r n) n ∧ oilDimension (r n) n ≤ n ∧ 2 * k ≤ K n := by
  have oil : ∀ᶠ s : ℕ in atTop, 2 * (s : ℝ) ^ (1 - 3 * c) * (variablesAt c s : ℝ) ^ c ≤ variablesAt c s := by
    have : (1 - c) * c < 2 * c := mul_lt_mul_of_pos_right (by linarith) c_pos
    growth
  have forms : ∀ᶠ s : ℕ in atTop, 2 * (s : ℝ) ^ (g / 2) ≤ (variablesAt c s : ℝ) ^ g := by
    have : 1 / 2 * g < (1 - c) * g := mul_lt_mul_of_pos_right (by linarith) g_pos
    growth
  filter_upwards [oil, forms, (tendsto_variablesAt c_small).eventually range.2]
    with s oil forms ⟨r_large, r_small, K_large⟩ t k t_small k_small
  refine ⟨Nat.le_floor ((le_div_iff₀ (by linarith)).2 (le_trans ?_ oil)), oilDimension_le (by linarith) _,
    Nat.cast_le (α := ℝ).1 ?_⟩
  · push_cast
    gcongr
  · push_cast
    linarith

/-- The solver's failure probability `b q ^ (n - v)` is below the threshold of the assumption. -/
theorem failure_below_threshold {b : ℕ → ℕ} (polynomial : PolyBounded b) : ∀ᶠ s : ℕ in atTop,
    b s * (card F : ℝ) ^ (2 * (variablesAt c s : ℝ) - s) ≤ (card F : ℝ) ^ (-(variablesAt c s : ℝ) ^ (1 + c)) := by
  have two_le_q : (2 : ℝ) ≤ card F := by exact_mod_cast Fintype.one_lt_card
  generalize (card F : ℝ) = q at *
  have factor : ∀ᶠ s : ℕ in atTop, b s ≤ (2 : ℝ) ^ (s / 2 : ℝ) := by growth
  have exponent : ∀ᶠ s : ℕ in atTop, 2 * (variablesAt c s : ℝ) + (variablesAt c s : ℝ) ^ (1 + c) ≤ s / 2 := by
    have : (1 - c) * (1 + c) < 1 := by nlinarith only [c_pos]
    growth
  filter_upwards [factor, exponent] with s factor exponent
  calc _ ≤ q ^ (s / 2 : ℝ) * q ^ (2 * (variablesAt c s : ℝ) - s) := by
        gcongr
        exact factor.trans (rpow_le_rpow zero_le_two two_le_q (by positivity))
    _ ≤ _ := by
      rw [← rpow_add (by linarith)]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end OilAndVinegar.Search
