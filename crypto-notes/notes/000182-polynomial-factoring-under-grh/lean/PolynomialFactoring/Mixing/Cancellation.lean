import PolynomialFactoring.Mixing.Quasirandom

/-!
# Cancellation (Step 4 of Proposition 11.3)

A sum with nearly independent signs is about as large as the square root of its sum of squares. This holds on average
over the forty rows that make the signs, and hence for every generic choice of them.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open BigOperators Classical Finset

variable {Ω B P : Type} [Fintype Ω] {M : Coloring Ω} {f : Ω → P → ℝ} {s : Finset P}

local notation "ν" => grain Ω
local notation "K" => slack Ω

/-- The rows are independent, so the correlation of two signs is the `r`th power of that for one row. -/
theorem second_moment (f : Ω → P → ℝ) (s : Finset P) (c : P → ℝ) (r : ℕ) :
    ∑ a : Fin r → Ω, (∑ p ∈ s, c p * ∏ j, f (a j) p) ^ 2 =
      (∑ p ∈ s, ∑ q ∈ s, c p * c q * (𝔼 x, f x p * f x q) ^ r) * size Ω ^ r := by
  simp only [sq]
  rw [inner_sum_sum, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_assoc (c p * c q), ← mul_pow, mul_comm _ (size Ω), ← sum_eq_size_mul_mean, Fintype.sum_pow, mul_sum]
  exact sum_congr rfl fun a _ => by rw [prod_mul_distrib]; ring

variable (M) in
include M in
theorem NearlyOrthogonal.second_moment_le (h : NearlyOrthogonal f s) (c : P → ℝ) :
    ∑ a : Fin 40 → Ω, (∑ p ∈ s, c p * ∏ j, f (a j) p) ^ 2 ≤ 2 * K * (∑ p ∈ s, c p ^ 2) * size Ω ^ 40 := by
  have even (t : ℝ) : |t| ^ 40 = t ^ 40 := Even.pow_abs (by decide) t
  rw [second_moment]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos M.size_pos _).le
  simpa only [even] using quadratic_le_of_rows (w := fun p q => |𝔼 x, f x p * f x q| ^ 40)
    (fun _ _ => pow_nonneg (abs_nonneg _) _) (fun p q => by simp only [mul_comm]) h c

variable [Coding Ω B] {z : B} {a : Fin 40 → Ω} {Y : Finset Ω}

/-- Leaving out the points that are not generic changes a sum by few terms. -/
theorem abs_sum_generic_le [M.Short 90 B] (b : B) {T : Ω → ℝ} {R : ℝ} (all : |∑ y ∈ Y, T y| ≤ R)
    (each : ∀ y, |T y| ≤ R) : |∑ y ∈ Y with M.rk y b = 1, T y| ≤ R + K * R := by
  have few : #{y ∈ Y | ¬ M.rk y b = 1} ≤ K := card_le_of_determines (M := M) (b := b) fun y hy =>
    determines_of_rk_eq_zero (by have := M.rk_point_le y b; have := (mem_filter.1 hy).2; omega)
  have rest : |∑ y ∈ Y with ¬ M.rk y b = 1, T y| ≤ K * R :=
    ((abs_sum_le_sum_abs _ _).trans (sum_le_card_mul fun y _ => each y)).trans
      (mul_le_mul_of_nonneg_right few ((abs_nonneg _).trans all))
  rw [← sum_filter_add_sum_filter_not Y (fun y => M.rk y b = 1)] at all
  rw [_root_.abs_le] at all rest ⊢
  exact ⟨by linarith only [all.1, rest.2], by linarith only [all.2, rest.1]⟩

variable [Finite P] [Coding Ω P] [M.Short 100 P] [M.Short 100 B]

/-- Generic rows are as good as random ones, for all the sums of an invariant family at once. -/
theorem NearlyOrthogonal.abs_sum_le {C : Type} [Fintype C] [Coding Ω C] [M.Short 100 C] (h : NearlyOrthogonal f s)
    (hf : M.Invariant () fun p : Ω × P => f p.1 p.2) (hs : M.Invariant () (· ∈ s)) (generic : M.rk a z = 40)
    (c : C → P → ℝ) (hc : M.Invariant z fun p : C × P => c p.1 p.2) {R : ℝ} (nonneg : 0 ≤ R)
    (small : ∑ i, ∑ p ∈ s, c i p ^ 2 ≤ R ^ 2) (i : C) : |∑ p ∈ s, c i p * ∏ j, f (a j) p| ≤ 2 * K * R := by
  have := M.slack_pos
  have power := pow_pos M.size_pos 40
  have squares : M.Invariant z fun a : Fin 40 → Ω => ∑ i, (∑ p ∈ s, c i p * ∏ j, f (a j) p) ^ 2 := by invariant
  have markov := squares.markov (S := univ) (by invariant) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)
  rw [generic, sum_comm] at markov
  refine abs_le_of_sq_le_sq (le_of_mul_le_mul_right ?_ power) (by positivity)
  calc _ ≤ (∑ i, (∑ p ∈ s, c i p * ∏ j, f (a j) p) ^ 2) * size Ω ^ 40 :=
        mul_le_mul_of_nonneg_right (single_le_sum (f := fun i => (∑ p ∈ s, c i p * ∏ j, f (a j) p) ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ i)) power.le
    _ ≤ K * ∑ i, 2 * K * (∑ p ∈ s, c i p ^ 2) * size Ω ^ 40 :=
        markov.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h.second_moment_le M (c i)) this.le)
    _ = 2 * K ^ 2 * (∑ i, ∑ p ∈ s, c i p ^ 2) * size Ω ^ 40 := by rw [← sum_mul, ← mul_sum]; ring
    _ ≤ 2 * K ^ 2 * (2 * R ^ 2) * size Ω ^ 40 := by gcongr; linarith only [small, sq_nonneg R]
    _ = _ := by ring

/-- With generic signs, the sum over the generic points of `Y` cancels. The first bound is for the sum over all of `Y`,
and the second for the few points that are left out. -/
theorem NearlyOrthogonal.cancellation (h : NearlyOrthogonal f s) (hf : M.Invariant () fun p : Ω × P => f p.1 p.2)
    (bounded : ∀ x p, |f x p| ≤ 1) (hs : M.Invariant () (· ∈ s)) (hY : M.Invariant z (· ∈ Y)) (generic : M.rk a z = 40)
    (k : ℕ) (whole : ∑ p ∈ s, (∑ y ∈ Y, f y p) ^ 2 ≤ (ν ^ k) ^ 2) (single : size Ω * #s ≤ (ν ^ k) ^ 2) :
    |∑ y ∈ Y with M.rk y (z, a) = 1, ∑ p ∈ s, f y p * ∏ j, f (a j) p| ≤ ν ^ (k + 1) := by
  have nonneg := (pow_pos M.grain_pos k).le
  have all : |∑ y ∈ Y, ∑ p ∈ s, f y p * ∏ j, f (a j) p| ≤ 2 * K * ν ^ k := by
    rw [sum_comm]
    simp only [← sum_mul]
    exact h.abs_sum_le hf hs generic (fun (_ : Unit) p => ∑ y ∈ Y, f y p) (by invariant) nonneg (by simpa) ()
  have each : ∀ y, |∑ p ∈ s, f y p * ∏ j, f (a j) p| ≤ 2 * K * ν ^ k := by
    refine h.abs_sum_le hf hs generic f (by invariant) nonneg (le_trans (sum_le_size_mul fun y => ?_) single)
    exact (sum_le_card_mul fun p _ => (sq_le_one_iff_abs_le_one _).2 (bounded y p)).trans_eq (mul_one _)
  have absorb : 2 * K + 2 * K ^ 2 ≤ ν := by
    linarith only [M.mul_slack_pow_lt_grain 1, M.mul_slack_pow_lt_grain 2, M.grain_pos]
  rw [pow_succ']
  exact (abs_sum_generic_le (z, a) all each).trans (by linarith only [mul_le_mul_of_nonneg_right absorb nonneg])

variable {g : Ω → Ω → ℝ}

theorem Quasirandom.norm_le_on (hg : M.Quasirandom g) (Y : Finset Ω) {f : Ω → ℝ} (bounded : ∀ x, |f x| ≤ 1) :
    ∑ u, (∑ y ∈ Y, f y * g y u) ^ 2 ≤ ν ^ 162 := by
  have := hg.norm_le (fun y => if y ∈ Y then f y else 0) fun y => by split_ifs <;> simp [bounded]
  simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter] at this
  linarith [M.mul_grain_pow_le 161 162, pow_pos M.grain_pos 161]

/-- Summed over the rows `y`, the agreements of `y` with the signs come to about `n ^ (4/3)` or less. -/
theorem Quasirandom.singles_cancel (hg : M.Quasirandom g) {C : Finset Ω} (hC : M.Invariant () (· ∈ C))
    (hY : M.Invariant z (· ∈ Y)) (generic : M.rk a z = 40) :
    |∑ y ∈ Y with M.rk y (z, a) = 1, ∑ v ∈ C, g y v * ∏ j, g (a j) v| ≤ ν ^ 82 := by
  refine (hg.two_at_a_time C).cancellation hg.invariant hg.abs_le hC hY generic 81 ?_ ?_ <;> rw [← pow_mul]
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ C) fun _ _ _ => sq_nonneg _).trans
      (by simpa only [one_mul] using hg.norm_le_on Y (f := fun _ => 1) (by simp))
  · refine (mul_le_mul_of_nonneg_left (card_le_size C) M.size_pos.le).trans ?_
    rw [size_eq, ← pow_add]
    exact pow_le_pow_right₀ (by linarith [M.le_grain]) (by omega)

/-- In the inner product of two counts, the terms with two different columns add up to about `n ^ (11/6)` or less. -/
theorem Quasirandom.pairs_cancel (hg : M.Quasirandom g) {X : Finset Ω} (four : FourAtATime g X) {s : Finset (Ω × Ω)}
    (sub : s ⊆ X.offDiag) (hs : M.Invariant () (· ∈ s)) (hY : M.Invariant z (· ∈ Y)) (generic : M.rk a z = 40) :
    |∑ y ∈ Y with M.rk y (z, a) = 1, ∑ p ∈ s, g y p.1 * g y p.2 * ∏ j, (g (a j) p.1 * g (a j) p.2)| ≤ ν ^ 112 := by
  refine (NearlyOrthogonal.mono four sub).cancellation (by invariant [hg.invariant])
    (fun _ _ => abs_mul_le_one (hg.abs_le _ _) (hg.abs_le _ _)) hs hY generic 111 ?_ ?_ <;> rw [← pow_mul]
  · refine (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _).trans ?_
    rw [Fintype.sum_prod_type]
    exact (sum_le_size_mul fun v => hg.norm_le_on Y fun y => hg.abs_le y v).trans_eq (by rw [size_eq, ← pow_add])
  · refine (mul_le_mul_of_nonneg_left (card_le_size_sq s) M.size_pos.le).trans ?_
    rw [size_eq, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by linarith [M.le_grain]) (by omega)

end PolynomialFactoring.Coloring
