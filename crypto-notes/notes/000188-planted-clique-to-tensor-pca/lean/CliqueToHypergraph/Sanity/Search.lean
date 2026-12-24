import CliqueToHypergraph.Sanity.Numerals
import Shared.LinearAlgebra.GrowthTactic

/-!
# Exhaustive search solves tensor PCA far below the strength `n ^ (P / 4)`

A circuit of unbounded size finds the signal at the strength `C √(n ln n)`. For `P ≥ 3` this is `o(n ^ (P / 4))`, so
Theorem 1.3 is about cost. The circuit tries every vector that it can write, and outputs the one that fits best.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset MeasureTheory

variable {P n w : ℕ}

namespace Pca

/-- The unit vector in the direction of `z`, or 0. -/
def direction (z : Fin n → ℝ) (v : Fin n) : ℝ := z v / √(z ⬝ᵥ z)

theorem dotProduct_direction (x z : Fin n → ℝ) : x ⬝ᵥ direction z = x ⬝ᵥ z / √(z ⬝ᵥ z) := by
  simp only [direction, dotProduct, sum_div, mul_div_assoc]

theorem direction_dotProduct_self_le (z : Fin n → ℝ) : direction z ⬝ᵥ direction z ≤ 1 := by
  rw [dotProduct_direction, dotProduct_comm, dotProduct_direction, div_div,
    Real.mul_self_sqrt (show 0 ≤ z ⬝ᵥ z from sum_nonneg fun _ _ => mul_self_nonneg _)]
  exact div_self_le_one _

theorem overlaps_of_direction {x z : Fin n → ℝ} (h : 0.9 ≤ |x ⬝ᵥ direction z|) : Overlaps x z := by
  rw [dotProduct_direction, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have pos : 0 < √(z ⬝ᵥ z) := (Real.sqrt_nonneg _).lt_of_ne fun zero => by
    rw [← zero, div_zero] at h
    norm_num at h
  exact (overlaps_iff x z).2 ⟨Real.sqrt_pos.1 pos, (le_div_iff₀ pos).1 h⟩

/-- A vector that is close to the unit vector `x` in every entry points in nearly the same direction. -/
theorem le_direction_of_close {x z : Fin n → ℝ} {e : ℝ} (unit : x ⬝ᵥ x = 1) (close : ∀ v, |z v - x v| ≤ e)
    (small : n * e ≤ 0.01) (le_one : e ≤ 1) : 0.95 ≤ x ⬝ᵥ direction z := by
  have bounded (v) : |x v| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 ((single_le_sum (fun u _ => mul_self_nonneg (x u)) (mem_univ v)).trans_eq unit)
  have error {y : Fin n → ℝ} (hy : ∀ v, |y v| ≤ 1) : |y ⬝ᵥ (z - x)| ≤ 0.01 :=
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum (g := fun _ => e) fun v _ => (abs_mul _ _).trans_le <|
      (mul_le_of_le_one_left (abs_nonneg _) (hy v)).trans (close v)).trans (by simpa using small)
  have h₁ := abs_le.1 (error bounded)
  have h₂ := abs_le.1 (error fun v => (close v).trans le_one)
  rw [dotProduct_sub] at h₁
  change _ ≤ (z - x) ⬝ᵥ (z - x) ∧ (z - x) ⬝ᵥ (z - x) ≤ _ at h₂
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm z x] at h₂
  have short : √(z ⬝ᵥ z) ≤ 1.02 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [h₁.2, h₂.2]⟩
  rw [dotProduct_direction, le_div_iff₀ (Real.sqrt_pos.2 (by linarith [h₁.1, h₂.1]))]
  linarith [h₁.1]

/-- The tensor power of the direction of `z`. -/
def probe (P : ℕ) (z : Fin n → ℝ) : Tensor P n ℝ := fun I => ∏ l, direction z (I l)

theorem probe_dotProduct_self_le (z : Fin n → ℝ) : probe P z ⬝ᵥ probe P z ≤ 1 :=
  (sum_prod_mul_prod (fun _ => direction z) fun _ => direction z).trans_le <|
    prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) fun _ _ => direction_dotProduct_self_le z

theorem probe_dotProduct_spiked (z x : Fin n → ℝ) (strength : ℝ) (noise : Tensor P n ℝ) :
    probe P z ⬝ᵥ spiked strength x noise = strength * (x ⬝ᵥ direction z) ^ P + probe P z ⬝ᵥ noise := by
  rw [show spiked strength x noise = strength • (fun I => ∏ l, x (I l)) + noise from rfl, dotProduct_add,
    dotProduct_smul, dotProduct_comm x]
  exact congrArg (strength * · + _)
    ((sum_prod_mul_prod (fun _ => direction z) fun _ => x).trans (by rw [prod_const, card_univ, Fintype.card_fin]))

/-- How well the vector written as `b` fits the tensor written as `T`. -/
def fit (T : Tensor P n (Numeral w)) (b : Fin n → Numeral w) : ℝ :=
  probe P (fun v => (b v).value) ⬝ᵥ fun I => (T I).value

/-- The vector that fits best is an acceptable answer, if the noise fits no vector well. -/
theorem overlaps_of_best_fit {strength M : ℝ} {x : Fin n → ℝ} (unit : x ⬝ᵥ x = 1) {noise : Tensor P n ℝ}
    (hn : 100 ≤ n) (hP : 1 ≤ P) (fine : 2 * (n : ℝ) ^ (P + 1) ≤ 2 ^ w) (nonneg : 0 ≤ strength)
    (range : strength ≤ n ^ P) (quiet : ∀ I, |noise I| ≤ n)
    (unfit : ∀ b : Fin n → Numeral w, |probe P (fun v => (b v).value) ⬝ᵥ noise| ≤ M)
    (strong : 2 * (M + 1) < strength * (0.95 ^ P - 0.9 ^ P)) {b : Fin n → Numeral w}
    (best : ∀ b', fit (fun I => .of w (spiked strength x noise I)) b'
      ≤ fit (fun I => .of w (spiked strength x noise I)) b) :
    Overlaps x fun v => (b v).value := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have linear : (n : ℝ) ≤ n ^ P := le_self_pow₀ (by linarith) (by omega)
  have more : 100 * (n : ℝ) ^ P ≤ n ^ (P + 1) := by rw [pow_succ']; gcongr
  have unit_pos : (0 : ℝ) < 2 ^ w := by positivity
  have tiny : (n : ℝ) ^ P * (1 / 2 ^ w) ≤ 0.01 := by rw [mul_one_div, div_le_iff₀ unit_pos]; linarith
  have bounded (v) : |x v| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 ((single_le_sum (fun u _ => mul_self_nonneg (x u)) (mem_univ v)).trans_eq unit)
  have written (I) : |(Numeral.of w (spiked strength x noise I)).value - spiked strength x noise I| ≤ 1 / 2 ^ w := by
    refine (Numeral.abs_value_of_sub_lt ((abs_add_le _ _).trans_lt ?_)).le
    have : |strength * ∏ l, x (I l)| ≤ strength := by
      rw [abs_mul, abs_of_nonneg nonneg, abs_prod]
      exact mul_le_of_le_one_right nonneg (prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => bounded _)
    linarith [quiet I]
  have near (b : Fin n → Numeral w) : |fit (fun I => .of w (spiked strength x noise I)) b
      - strength * (x ⬝ᵥ direction fun v => (b v).value) ^ P| ≤ M + 1 := by
    have entry (I) : |probe P (fun v => (b v).value) I| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 <|
      (single_le_sum (fun _ _ => mul_self_nonneg _) (mem_univ I)).trans (probe_dotProduct_self_le _)
    have rounding : |probe P (fun v => (b v).value) ⬝ᵥ
        ((fun I => (Numeral.of w (spiked strength x noise I)).value) - spiked strength x noise)| ≤ 0.01 :=
      (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum (g := fun _ => 1 / 2 ^ w) fun I _ => (abs_mul _ _).trans_le <|
        (mul_le_of_le_one_left (abs_nonneg _) (entry I)).trans (written I)).trans (by simpa using tiny)
    rw [dotProduct_sub, probe_dotProduct_spiked, abs_le] at rounding
    have := abs_le.1 (unfit b)
    rw [fit, abs_le]
    exact ⟨by linarith [rounding.1, this.1], by linarith [rounding.2, this.2]⟩
  have good : 0.95 ≤ x ⬝ᵥ direction fun v => (Numeral.of w (x v)).value :=
    le_direction_of_close unit (fun v => (Numeral.abs_value_of_sub_lt ((bounded v).trans_lt (by linarith))).le)
      (le_trans (by gcongr) tiny) (div_le_one_of_le₀ (by linarith) unit_pos.le)
  refine overlaps_of_direction (not_lt.1 fun poor => ?_)
  have low := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) good P) nonneg
  have high := mul_le_mul_of_nonneg_left
    (((le_abs_self _).trans_eq (abs_pow _ P)).trans (pow_le_pow_left₀ (abs_nonneg _) poor.le P)) nonneg
  linarith [(abs_le.1 (near b)).2, (abs_le.1 (near fun v => .of w (x v))).1, best fun v => .of w (x v)]

end Pca

open Pca Filter in
/-- Exhaustive search solves tensor PCA of order `P` at every strength from `C √(n ln n)` to `n ^ P`. -/
theorem weak_signals_found_by_search (P : ℕ) (hP : 1 ≤ P) : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ strength : ℝ,
    C * √(n * Real.log n) ≤ strength → strength ≤ n ^ P → ∃ W, PcaSolvable P n strength W 0.95 := by
  classical
  have gap : (0 : ℝ) < 0.95 ^ P - 0.9 ^ P := sub_pos.2 (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  obtain ⟨C, hC⟩ := exists_nat_gt (2 * (P + 11) / (0.95 ^ P - 0.9 ^ P) : ℝ)
  rw [div_lt_iff₀ gap] at hC
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 100,
    show ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P * Real.exp (-(n : ℝ) ^ 2 / 2) ≤ 0.025 by growth,
    show ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ Real.exp (-(n * Real.log n)) ≤ 0.025 by growth]
    with n hn tail ⟨log, tail'⟩ strength strong range
  have : NeZero n := ⟨by omega⟩
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have large : 1 ≤ n * Real.log n := one_le_mul_of_one_le_of_one_le (by linarith) log
  have root := Real.one_le_sqrt.2 large
  -- About `(P + 2) lg n` digits are enough, so there are `exp (O(n ln n))` vectors to try.
  obtain ⟨w, fine, coarse⟩ : ∃ w : ℕ, 2 * (n : ℝ) ^ (P + 1) ≤ 2 ^ w ∧ (2 : ℝ) ^ w ≤ n ^ (P + 3) := by
    obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := 2 * (n : ℝ) ^ (P + 1))
      (by linarith [one_le_pow₀ (n := P + 1) (show (1 : ℝ) ≤ n by linarith)]) one_lt_two
    refine ⟨k + 1, high.le, ?_⟩
    rw [pow_succ 2, show P + 3 = P + 1 + 2 from rfl, pow_add _ (P + 1)]
    linarith [mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ n ^ 2 by nlinarith) (pow_nonneg n.cast_nonneg (P + 1))]
  have few : (Fintype.card (Fin n → Numeral w) : ℝ) ≤ Real.exp ((2 * P + 7) * (n * Real.log n)) := by
    rw [show (2 * P + 7) * (n * Real.log n) = ((2 * P + 7) * n : ℕ) * Real.log n by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by linarith), pow_mul]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [show 2 * P + 7 = 1 + (P + 3) * 2 by ring, pow_add, pow_mul', pow_mul, pow_one]
    gcongr
    linarith
  choose best is_best using fun T : Tensor P n (Numeral w) => Finite.exists_max (fit T)
  have hA := measurable_answer best
  refine ⟨_, pcaSolvable_of_fewer_digits (le_max_left _ _) ((HasCirc.table best).mono (le_max_right _ _))
    (le_of_le_of_eq ?_ (pr_overlaps_eq hA _).symm)⟩
  refine le_of_eq_of_le (by simp) (integral_mono_ae (integrable_const 0.95) (isTest_success hA _).integrable
    (uniformSphere_ae_unit.mono fun x unit => ?_))
  have event : MeasurableSet {noise | Overlaps x (answer best (spiked strength x noise))} :=
    ((measurable_finds hA strength).fun_comp (measurable_const.prodMk measurable_id)).setOf
  have loud := stdGaussian_exists_abs_ge_le (ι := Fin P → Fin n) n.cast_nonneg
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at loud
  have fits : (stdGaussian (Fin P → Fin n)).real {noise | ∃ b : Fin n → Numeral w,
      (P + 10) * √(n * Real.log n) * 1 ≤ |probe P (fun v => (b v).value) ⬝ᵥ noise|} ≤ 0.025 := by
    refine (measureReal_exists_le _).trans <| (sum_le_sum fun b _ => stdGaussian_abs_dotProduct_ge_le one_pos
      ((probe_dotProduct_self_le _).trans_eq (one_pow 2).symm) (by positivity)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right few (Real.exp_nonneg _)).trans (le_trans ?_ tail')
    rw [← Real.exp_add, Real.exp_le_exp, mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (P : ℝ)) (show 0 ≤ n * Real.log n by linarith),
      mul_nonneg P.cast_nonneg (show 0 ≤ n * Real.log n by linarith)]
  dsimp only
  rw [success, integral_ite_one event, ← sub_le_sub_iff_left 1, ← probReal_compl_eq_one_sub event]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans ((add_le_add (loud.trans tail) fits).trans
    (by norm_num)))
  intro noise fails
  by_contra quiet
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at quiet
  refine fails (overlaps_of_best_fit (by simpa only [sq, dotProduct] using unit) hn hP fine
    (le_trans (by positivity) strong) range (fun I => (quiet.1 I).le) (fun b => (quiet.2 b).le) ?_ (is_best _))
  nlinarith [mul_le_mul_of_nonneg_right strong gap.le, mul_lt_mul_of_pos_right hC (one_pos.trans_le root)]

end CliqueToHypergraph
