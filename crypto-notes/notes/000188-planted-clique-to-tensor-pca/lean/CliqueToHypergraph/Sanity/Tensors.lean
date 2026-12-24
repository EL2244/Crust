import CliqueToHypergraph.Sanity.Numerals
import CliqueToHypergraph.Tensor.Digits
import Shared.LinearAlgebra.GrowthTactic

/-!
# The definition of tensor PCA is neither hard nor easy for a silly reason

A strong enough signal is found by a circuit of polynomial size. The circuit looks for an entry `T (v, u, …, u)` that is
far larger than the noise, and outputs all the entries `T (·, u, …, u)`. Without a signal, no circuit succeeds.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset MeasureTheory

variable {P n W : ℕ}

namespace Pca

/-- A large multiple of `x`, with small errors in its entries, is an acceptable answer. -/
theorem overlaps_of_close {x z : Fin n → ℝ} {a e : ℝ} (unit : x ⬝ᵥ x = 1) (close : ∀ v, |z v - a * x v| ≤ e)
    (large : 400 * (n * e ^ 2) < a ^ 2) : Overlaps x z := by
  have distance : z ⬝ᵥ z - 2 * a * x ⬝ᵥ z + a ^ 2 * x ⬝ᵥ x ≤ n * e ^ 2 :=
    calc _ = ∑ v, |z v - a * x v| ^ 2 := by
          simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sq_abs]
          exact sum_congr rfl fun v _ => by ring
      _ ≤ _ := (sum_le_sum fun v _ => pow_le_pow_left₀ (abs_nonneg _) (close v) 2).trans_eq (by simp)
  have schwarz : (x ⬝ᵥ z) ^ 2 ≤ x ⬝ᵥ x * z ⬝ᵥ z := by
    simpa only [dotProduct, ← sq] using sum_mul_sq_le_sq_mul_sq univ x z
  have nonneg : 0 ≤ n * e ^ 2 := by positivity
  rw [unit] at distance schwarz
  have square := sq_nonneg (2 * x ⬝ᵥ z - a)
  have square' := sq_nonneg (x ⬝ᵥ z - a)
  refine (overlaps_iff x z).2 ⟨by linarith, (le_div_iff₀' (by norm_num)).1 (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)⟩
  rw [div_pow, sq_abs, le_div_iff₀ (by norm_num)]
  linarith

open Classical in
/-- Output the first of the vectors `T (·, u, …, u)` that has an entry of size at least `R`. -/
def firstLargeFiber (R : ℝ) (T : Tensor (P + 1) n (Numeral W)) (v : Fin n) : Numeral W :=
  let entry (v u : Fin n) := T (Fin.cons v fun _ => u)
  let large (u : Fin n) := ∃ v, R ≤ |(entry v u).value|
  let first (u : Fin n) := large u ∧ ∀ u', u' < u → ¬ large u'
  (∃ u, first u ∧ (entry v u).1 = true, fun j => ∃ u, first u ∧ (entry v u).2 j = true)

theorem firstLargeFiber_eq {R : ℝ} {T : Tensor (P + 1) n (Numeral W)}
    (some : ∃ u v, R ≤ |(T (Fin.cons v fun _ => u)).value|) :
    ∃ u, (∃ v, R ≤ |(T (Fin.cons v fun _ => u)).value|) ∧ ∀ v, firstLargeFiber R T v = T (Fin.cons v fun _ => u) := by
  obtain ⟨u, large, least⟩ := wellFounded_lt.has_min {u | ∃ v, R ≤ |(T (Fin.cons v fun _ => u)).value|} some
  have first (w : Fin n) : ((∃ v, R ≤ |(T (Fin.cons v fun _ => w)).value|) ∧
      ∀ w', w' < w → ¬ ∃ v, R ≤ |(T (Fin.cons v fun _ => w')).value|) ↔ w = u :=
    ⟨fun h => le_antisymm (not_lt.1 fun lt => h.2 u lt large) (not_lt.1 (least w h.1)),
      fun e => e ▸ ⟨large, fun w' lt h => least w' h lt⟩⟩
  exact ⟨u, large, fun v => by simp only [firstLargeFiber, first, exists_eq_left, Bool.decide_eq_true]⟩

theorem localCirc_firstLargeFiber : ∃ K : ℕ, ∀ P n W Z : ℕ, 2 ≤ Z → n ≤ Z → W ≤ Z → ∀ R,
    LocalCirc (firstLargeFiber (P := P) (n := n) (W := W) R) (Z ^ K) := by
  apply Exists.intro
  intro P n W Z hZ hn hW R
  unfold firstLargeFiber
  dsimp only
  easy [EasyReal.value]

theorem exists_large_coordinate {x : Fin n → ℝ} (unit : x ⬝ᵥ x = 1) (small : ∀ v, |x v| ≤ 1) : ∃ u, 1 ≤ n * |x u| := by
  obtain ⟨u, -, top⟩ := exists_max_image univ (fun v => |x v|) (nonempty_of_sum_ne_zero (unit.trans_ne one_ne_zero))
  refine ⟨u, unit.ge.trans ((sum_le_sum (g := fun _ => |x u|) fun v hv => ?_).trans_eq (by simp))⟩
  exact (abs_mul_abs_self _).ge.trans ((mul_le_of_le_one_right (abs_nonneg _) (small v)).trans (top v hv))

/-- The circuit succeeds if no entry of the noise exceeds `n`. -/
theorem overlaps_firstLargeFiber (large : (45 : ℝ) ≤ n) (range : (n : ℝ) ^ (P + 4) + n < 2 ^ W) {x : Fin n → ℝ}
    (unit : x ⬝ᵥ x = 1) {noise : Tensor (P + 1) n ℝ} (quiet : ∀ I, |noise I| ≤ n) :
    Overlaps x (answer (firstLargeFiber (W := W) (43 * n ^ 2)) (spiked (n ^ (P + 4)) x noise)) := by
  have small (v) : |x v| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 ((single_le_sum (fun u _ => mul_self_nonneg (x u)) (mem_univ v)).trans_eq unit)
  have square : (45 * n : ℝ) ≤ n ^ 2 := sq (n : ℝ) ▸ mul_le_mul_of_nonneg_right large n.cast_nonneg
  have read (u v : Fin n) : |(Numeral.of W (spiked (n ^ (P + 4)) x noise (Fin.cons v fun _ => u))).value
      - n ^ (P + 4) * x u ^ P * x v| ≤ 2 * n := by
    have signal : |n ^ (P + 4) * x u ^ P * x v| ≤ n ^ (P + 4) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, mul_assoc]
      exact mul_le_of_le_one_right (by positivity)
        (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (small u)) (abs_nonneg _) (small v))
    rw [show spiked (n ^ (P + 4)) x noise (Fin.cons v fun _ => u)
      = n ^ (P + 4) * x u ^ P * x v + noise (Fin.cons v fun _ => u) by simp [spiked, Fin.prod_univ_succ]; ring]
    have quiet := quiet (Fin.cons v fun _ => u)
    have fits := ((abs_add_le _ _).trans (add_le_add signal quiet)).trans_lt range
    have written := (Numeral.abs_value_of_sub_lt fits).le.trans (div_le_self zero_le_one (one_le_pow₀ one_le_two))
    rw [abs_le] at written quiet ⊢
    exact ⟨by linarith [written.1, quiet.1], by linarith [written.2, quiet.2]⟩
  have size (u v : Fin n) := abs_le.1 ((abs_abs_sub_abs_le_abs_sub _ _).trans (read u v))
  obtain ⟨w, hw⟩ := exists_large_coordinate unit small
  have peak : (45 * n ^ 2 : ℝ) ≤ |n ^ (P + 4) * x w ^ P * x w| :=
    calc (45 * n ^ 2 : ℝ) ≤ n * n ^ 2 * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right large (sq_nonneg _)
      _ ≤ n * n ^ 2 * (n * |x w|) ^ (P + 1) := mul_le_mul_of_nonneg_left (one_le_pow₀ hw) (by positivity)
      _ = _ := by simp only [abs_mul, abs_pow, Nat.abs_cast]; ring
  obtain ⟨u, ⟨v, hv⟩, output⟩ := firstLargeFiber_eq (R := 43 * n ^ 2)
    (T := fun I => .of W (spiked (n ^ (P + 4)) x noise I)) ⟨w, w, by linarith [(size w w).1]⟩
  refine overlaps_of_close unit (fun v => by rw [answer, output]; exact read u v) ?_
  have strong : (41 * n ^ 2 : ℝ) ≤ |n ^ (P + 4) * x u ^ P| := by
    linarith [(size u v).2,
      (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg (n ^ (P + 4) * x u ^ P)) (small v))]
  have strong := (pow_le_pow_left₀ (by positivity) strong 2).trans_eq (sq_abs _)
  have pos : (0 : ℝ) < n ^ 3 := pow_pos (by linarith) 3
  linarith [mul_le_mul_of_nonneg_right large pos.le]

/-- A solver that succeeds whenever the noise is below `M` succeeds nearly always. -/
theorem le_success {A : Tensor P n ℝ → Fin n → ℝ} (hA : Measurable A) {strength M : ℝ} (hM : 0 ≤ M) {x : Fin n → ℝ}
    (finds : ∀ noise : Tensor P n ℝ, (∀ I, |noise I| ≤ M) → Overlaps x (A (spiked strength x noise))) :
    1 - n ^ P * Real.exp (-M ^ 2 / 2) ≤ success A strength x := by
  classical
  have tail := stdGaussian_exists_abs_ge_le (ι := Fin P → Fin n) hM
  have event : MeasurableSet {noise | Overlaps x (A (spiked strength x noise))} :=
    ((measurable_finds hA strength).fun_comp (measurable_const.prodMk measurable_id)).setOf
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at tail
  rw [success, integral_ite_one event, sub_le_comm, ← probReal_compl_eq_one_sub event]
  refine le_trans (measureReal_mono ?_) tail
  exact fun noise fails => by_contra fun quiet => fails (finds noise fun I => (not_le.1 fun h => quiet ⟨I, h⟩).le)

end Pca

open Pca Filter in
/-- Tensor PCA of order `P` is solved by circuits of polynomial size at the strength `n ^ (P + 3)`. -/
theorem strong_signals_are_found (P : ℕ) (hP : 1 ≤ P) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, PcaSolvable P n (n ^ (P + 3)) (n ^ C) 0.95 := by
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le' hP
  obtain ⟨K, circuit⟩ := localCirc_firstLargeFiber
  refine ⟨K + 3, ?_⟩
  filter_upwards [eventually_ge_atTop 45, show ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (P + 4) + n < 2 ^ n by growth,
    show ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (P + 1) * Real.exp (-(n : ℝ) ^ 2 / 2) ≤ 0.05 by growth] with n large range tail
  have : NeZero n := ⟨by omega⟩
  have hA := measurable_answer (firstLargeFiber (P := P) (n := n) (W := n) (43 * n ^ 2))
  refine pcaSolvable_of_fewer_digits (Nat.le_self_pow (by omega) n)
    ((circuit P n n n (by omega) le_rfl le_rfl (43 * n ^ 2)).hasCirc.mono ?_)
    (le_of_le_of_eq ?_ (pr_overlaps_eq hA _).symm)
  · simp only [len_fun, len_prod, len_bool, Fintype.card_fin]
    have : 1 + 2 * n * 1 ≤ n * n := by linarith [Nat.mul_le_mul_right n large]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n this)).trans_eq (by ring)
  refine le_of_eq_of_le (by simp) (integral_mono_ae (integrable_const 0.95) (isTest_success hA _).integrable
    (uniformSphere_ae_unit.mono fun x unit =>
      le_trans (by linarith) (le_success hA n.cast_nonneg fun noise quiet => ?_)))
  exact overlaps_firstLargeFiber (by exact_mod_cast large) range (by simpa only [sq, dotProduct] using unit) quiet

open Pca in
/-- Without a signal no circuit succeeds, whatever its size: an answer is acceptable for at most one of the axes. -/
theorem no_signal_is_not_found (hn : 2 ≤ n) : ¬ PcaSolvable P n 0 W 0.95 := by
  classical
  rintro ⟨solve, -, often⟩
  have : NeZero n := ⟨by omega⟩
  have hA := measurable_answer solve
  obtain ⟨O, rotation⟩ := exists_rotated_solver hA 0 (unif (Fin n)) (x := fun v => Pi.single v 1) fun v _ => by simp
  have one (z : Fin n → ℝ) : ((unif (Fin n)).pr fun v => Overlaps (Pi.single v 1) z) ≤ 1 / 2 := by
    have large (v) (hv : Overlaps (Pi.single v 1) z) : 0 < z ⬝ᵥ z ∧ 0.81 * z ⬝ᵥ z ≤ z v * z v := by
      obtain ⟨pos, le⟩ := (overlaps_iff _ _).1 hv
      have := pow_le_pow_left₀ (by positivity) le 2
      rw [mul_pow, Real.sq_sqrt pos.le, sq_abs, single_dotProduct, one_mul] at this
      exact ⟨pos, by linarith⟩
    have few : (univ.filter fun v => Overlaps (Pi.single v 1) z).card ≤ 1 := card_le_one.2 fun u hu v hv => by
      by_contra ne
      have both : ∑ i ∈ {u, v}, z i * z i ≤ z ⬝ᵥ z :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_self_nonneg _
      rw [sum_pair ne] at both
      linarith [(large u (mem_filter.1 hu).2).2, (large v (mem_filter.1 hv).2).1, (large v (mem_filter.1 hv).2).2]
    rw [pr_unif, Fintype.card_fin]
    exact div_le_div₀ zero_le_one (by exact_mod_cast few) two_pos (by exact_mod_cast hn)
  have test (v : Fin n) := isTest_overlaps (measurable_rotated hA O) 0 (Pi.single v 1)
  have seldom := (often.trans_eq (pr_overlaps_eq hA _)).trans <| rotation.trans <| (ex_integral _ _ test).trans_le <|
    (le_abs_self _).trans <| abs_integral_le_const (C := 1 / 2) fun noise => by
      simp only [show ∀ x, spiked 0 x noise = noise from fun x => funext fun I => by simp [spiked], ← Law.pr_eq]
      exact (abs_of_nonneg (Law.pr_nonneg _ _)).trans_le (one _)
  norm_num at seldom

end CliqueToHypergraph
