import CollisionMemory.Explicit.FirstLevel
import Shared.LinearAlgebra.GrowthTactic

/-!
# The closed formula, and the fast end of the curve (Theorem 10.1 and Corollary 10.2)

One level is enough here. The surroundings of a segment grow with the number of earlier queries, so we let the segments
grow as well: the `v`-th one ends after about `3 r² v³` queries, where `r` is about `Λ √S / 20`. (The paper takes segments of
equal length. The gain makes up for our larger constant in the base case.)
-/

noncomputable section
namespace CollisionMemory
open Shared.Quantum Dial Filter
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {d t S T : ℕ}

/-- A segment of at most `9 x²` queries adds at most `125 x³` to the slope, if the past is not too long. Here `σ = √S`. -/
theorem balanced_segment {A E σ x : ℝ} (past : (collisionDial X Y 1000).CoeffBound d S A E) (hS : (S : ℝ) = σ ^ 2)
    (hσ : 32 ≤ σ) (hx : 33 * σ ≤ x) (S_le : S ≤ t) (length : t ≤ (3 * x) ^ 2)
    (reach : (d + t : ℕ) * Λ (d + t) S ≤ 60 * x ^ 3 / σ) :
    ∃ E', (collisionDial X Y 1000).CoeffBound (d + t) S (A + 125 * x ^ 3) E' := by
  have σ_pos : 0 < σ := by linarith
  have x_pos : 0 < x := by linarith
  have large := pow_le_pow_left₀ (by norm_num) hσ 2
  have ratio := pow_le_pow_left₀ (by positivity) hx 2
  have root : √t ≤ 3 * x := Real.sqrt_le_iff.2 ⟨by positivity, length⟩
  have h_pos : 0 < σ ^ 2 / (50 * x ^ 3) := by positivity
  obtain ⟨lam, tiny⟩ : ∃ lam, Tiny X Y 1000 (σ ^ 2 / (50 * x ^ 3)) lam :=
    ((Real.tendsto_exp_atTop.eventually_ge_atTop _).and (Real.tendsto_exp_atTop.eventually_ge_atTop (4 / _))).exists.imp
      fun _ both => ⟨both.1, (div_le_iff₀' h_pos).1 both.2⟩
  refine ⟨_, (past.add_short_segment (c₁ := 2.81 * (3 * x) ^ 2 * (3 * x)) (c₂ := 993 * (x ^ 3 / σ) ^ 2)
    (Nat.one_le_cast.1 (by linarith : (1 : ℝ) ≤ S)) S_le reach h_pos ?_ tiny
    (mul_le_mul (by linarith) root (Real.sqrt_nonneg _) (by positivity)) ?_ ?_).mono le_rfl ?_ le_rfl⟩
  · refine (mul_le_mul_of_nonneg_left root h_pos.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right ratio x_pos.le, pow_pos x_pos 3]
  · have short : 11 * (t : ℝ) ≤ 3 * (x ^ 3 / σ) := by
      rw [← mul_div_assoc, le_div_iff₀ σ_pos]
      linarith [mul_le_mul length hx (by positivity) (by positivity)]
    rw [mul_div_assoc]
    linarith [pow_le_pow_left₀ (by positivity) short 2, sq_nonneg (x ^ 3 / σ)]
  · rw [show 32 * (993 * (x ^ 3 / σ) ^ 2) * (σ ^ 2 / (50 * x ^ 3)) = 32 * 993 / 50 * x ^ 3 by field_simp]
    linarith [pow_pos x_pos 3]
  · have linear : x ^ 3 * (σ ^ 2 / (50 * x ^ 3)) = σ ^ 2 / 50 := by field_simp
    have quadratic : (x ^ 3 / σ) ^ 2 * (σ ^ 2 / (50 * x ^ 3)) ^ 2 = σ ^ 2 / 50 ^ 2 := by field_simp
    generalize σ ^ 2 / (50 * x ^ 3) = h at h_pos linear quadratic
    rw [add_le_add_iff_left, div_mul_eq_mul_div, div_le_iff₀ h_pos]
    linarith

/-- The slope after `v` growing segments. -/
theorem growing_segments {σ : ℝ} {r : ℕ} (hS : (S : ℝ) = σ ^ 2) (hσ : 32 ≤ σ) (hΛ : 55 ≤ Λ T S) (hr : Λ T S * σ ≤ 20 * r)
    (v : ℕ) (short : 3 * r ^ 2 * (v ^ 3 + 33 * v ^ 2 + 363 * v) ≤ T) :
    ∃ E, (collisionDial X Y 1000).CoeffBound (3 * r ^ 2 * (v ^ 3 + 33 * v ^ 2 + 363 * v)) S (31.25 * r ^ 3 * (v + 12) ^ 4) E := by
  induction v with
  | zero => exact ⟨1, CoeffBound.zero.mono (by simp) (by positivity) le_rfl⟩
  | succ v ih =>
    have σ_pos : 0 < σ := by linarith
    have σ_le : 55 * σ ≤ 20 * r := (mul_le_mul_of_nonneg_right hΛ σ_pos.le).trans hr
    have S_pos : 1 ≤ S := Nat.cast_pos.1 (hS ▸ pow_pos σ_pos 2)
    have S_le : S ≤ r ^ 2 * (9 * v ^ 2 + 207 * v + 1191) :=
      le_trans (by exact_mod_cast hS.trans_le (pow_le_pow_left₀ σ_pos.le (by linarith : σ ≤ r) 2))
        (Nat.le_mul_of_pos_right (r ^ 2) (by omega))
    rw [show 3 * r ^ 2 * ((v + 1) ^ 3 + 33 * (v + 1) ^ 2 + 363 * (v + 1)) =
      3 * r ^ 2 * (v ^ 3 + 33 * v ^ 2 + 363 * v) + r ^ 2 * (9 * v ^ 2 + 207 * v + 1191) by ring] at short ⊢
    obtain ⟨E, past⟩ := ih ((Nat.le_add_right _ _).trans short)
    have monomial (i j : ℕ) : (0 : ℝ) ≤ r ^ i * v ^ j := by positivity
    refine (balanced_segment (x := r * (v + 12)) past hS hσ (by linarith [monomial 1 1]) S_le
      (by push_cast; linarith [monomial 2 0, monomial 2 1]) ?_).imp fun E' next => next.mono le_rfl ?_ le_rfl
    · rw [le_div_iff₀ σ_pos, mul_assoc _ _ σ]
      refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (Λ_mono S_pos (S_le.trans (Nat.le_add_left _ _)) short) σ_pos.le).trans hr) (Nat.cast_nonneg _)).trans ?_
      push_cast
      linarith [monomial 3 0]
    · push_cast
      linarith [monomial 3 0, monomial 3 1, monomial 3 2]

theorem Λ_mul (S_pos : 1 ≤ S) (T_pos : 1 ≤ T) (k : ℕ) : Λ (2 ^ k * T) S = Λ T S + 4 / 3 * k := by
  have : (0 : ℝ) < S := Nat.cast_pos.2 S_pos
  have : (0 : ℝ) < T := Nat.cast_pos.2 T_pos
  unfold Λ
  push_cast
  rw [mul_div_assoc, Real.logb_mul (by positivity) (by positivity), Real.logb_two_two_pow]
  ring

/-- In the range of the theorem, the logarithm is at least 55 and is small against `T / S`. -/
theorem Λ_bounds (S_pos : 1 ≤ S) (long : 2 ^ 30 * S ≤ T) : 55 ≤ Λ T S ∧ Λ T S ^ 2 * (2 ^ 30 * S) ≤ 55 ^ 2 * T := by
  have pos : (0 : ℝ) < S := Nat.cast_pos.2 S_pos
  obtain ⟨s, one_le, eq⟩ : ∃ s : ℝ, 1 ≤ s ∧ (T : ℝ) = s ^ 2 * (2 ^ 30 * S) :=
    ⟨√(T / (2 ^ 30 * S)), Real.one_le_sqrt.2 ((one_le_div (by positivity)).2 (by exact_mod_cast long)),
      by rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]⟩
  have s_pos : 0 < s := by linarith
  have value : Λ T S = 55 + 8 / 3 * Real.logb 2 s := by
    rw [Λ, eq, ← mul_assoc, mul_div_cancel_right₀ _ pos.ne', Real.logb_mul (by positivity) (by positivity),
      Real.logb_two_two_pow, Real.logb_pow]
    push_cast
    ring
  have lower := Real.logb_nonneg one_lt_two one_le
  have upper : Real.logb 2 s ≤ 2 * (s - 1) := (div_le_iff₀ (Real.log_pos one_lt_two)).2 (by
    linarith [Real.log_le_sub_one_of_pos s_pos, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.2 one_le)])
  refine ⟨by linarith, (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) (by linarith : Λ T S ≤ 55 * s) 2) (by positivity)).trans_eq (by rw [eq]; ring)⟩

theorem cubeRoot_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  simpa using Real.rpow_inv_natCast_pow hx three_ne_zero

/-- **Theorem 10.1.** -/
theorem closed_formula : ClosedFormula := by
  intro M N T S _ algorithm _ S_large long within
  have S_pos : 1 ≤ S := by omega
  obtain ⟨Λ_large, Λ_small⟩ := Λ_bounds S_pos long
  obtain ⟨σ, hS, hσ⟩ : ∃ σ : ℝ, (S : ℝ) = σ ^ 2 ∧ 32 ≤ σ :=
    ⟨√S, (Real.sq_sqrt S.cast_nonneg).symm, Real.le_sqrt_of_sq_le (by exact_mod_cast S_large)⟩
  have σ_pos : 0 < σ := by linarith
  have product := mul_le_mul_of_nonneg_right Λ_large σ_pos.le
  -- The last segment may end after `T`, but it ends before `2T`.
  have double := Λ_mul (T := T) S_pos (by omega) 1
  rw [Nat.cast_one] at double
  obtain ⟨r, r_large, r_small⟩ : ∃ r : ℕ, Λ (2 ^ 1 * T) S * σ ≤ 20 * r ∧ 18 * r ≤ Λ T S * σ := by
    refine ⟨⌊Λ T S * σ / 18⌋₊, ?_, by linarith [Nat.floor_le (by linarith : 0 ≤ Λ T S * σ / 18)]⟩
    rw [double]
    linarith [Nat.lt_floor_add_one (Λ T S * σ / 18)]
  have r_one : (1 : ℝ) ≤ r := by rw [double] at r_large; linarith
  have r_pos : (0 : ℝ) < r := by linarith
  have r_sq : 324 * (r : ℝ) ^ 2 ≤ Λ T S ^ 2 * S := by rw [hS]; linarith [pow_le_pow_left₀ (by positivity) r_small 2]
  -- There are about `y` segments.
  obtain ⟨y, y_nonneg, hT⟩ : ∃ y : ℝ, 0 ≤ y ∧ (T : ℝ) = 3 * r ^ 2 * y ^ 3 :=
    ⟨(T / (3 * r ^ 2)) ^ (1 / 3 : ℝ), by positivity, by rw [cubeRoot_pow (by positivity), mul_div_cancel₀ _ (by positivity)]⟩
  have y_large : 300 ≤ y := le_of_pow_le_pow_left₀ three_ne_zero y_nonneg
    (le_of_mul_le_mul_left (by linarith [sq_nonneg (r : ℝ)]) (pow_pos r_pos 2))
  obtain ⟨v, v_large, v_small⟩ : ∃ v : ℕ, y + 1 ≤ v + 11 ∧ v + 12 ≤ 1.01 * y :=
    ⟨⌈y - 10⌉₊, by linarith [Nat.le_ceil (y - 10)], by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y - 10)]⟩
  have covers : T ≤ 3 * r ^ 2 * (v ^ 3 + 33 * v ^ 2 + 363 * v) := (Nat.cast_le (α := ℝ)).1 (by
    push_cast
    rw [hT]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [pow_le_pow_left₀ (by positivity) v_large 3, pow_le_pow_left₀ (by norm_num) y_large 2])
  have short : 3 * r ^ 2 * (v ^ 3 + 33 * v ^ 2 + 363 * v) ≤ 2 ^ 1 * T := (Nat.cast_le (α := ℝ)).1 (by
    have cube : (v : ℝ) ^ 3 + 33 * v ^ 2 + 363 * v ≤ 2 * y ^ 3 := by
      linarith [pow_le_pow_left₀ (by positivity) (by linarith : v + 11 ≤ 1.01 * y) 3, pow_nonneg y_nonneg 3]
    push_cast
    linarith [mul_le_mul_of_nonneg_left cube (sq_nonneg (r : ℝ))])
  obtain ⟨E, bound⟩ := growing_segments (X := Fin M) (Y := Fin N) (T := 2 ^ 1 * T) hS hσ
    (by rw [double]; linarith only [Λ_large]) r_large v short
  refine (bound.collisionProb_le within covers le_rfl).trans ?_
  rw [Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ N.cast_nonneg
  have slope : 3 + 2.56 * (31.25 * r ^ 3 * (v + 12) ^ 4 + 1) ≤ 83.3 * (r ^ 3 * y ^ 4) := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v_small 4) (pow_pos r_pos 3).le,
      mul_le_mul (one_le_pow₀ r_one : 1 ≤ (r : ℝ) ^ 3) (pow_le_pow_left₀ (by norm_num) y_large 4) (by norm_num) (by positivity)]
  have root : 128.5 * (r ^ 3 * y ^ 4) ^ 2 ≤ (Λ T S ^ 2 * S * T ^ 8) ^ (1 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [cubeRoot_pow (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right r_sq (by positivity))
    rw [hT]
    linarith [(by positivity : (0 : ℝ) ≤ r ^ 18 * y ^ 24)]
  linarith [pow_le_pow_left₀ (by positivity) slope 2, sq_nonneg (r ^ 3 * y ^ 4 : ℝ)]

/-- **Corollary 10.2.** If `T` is about `N ^ (1/3)` and `K = T / S`, then the closed formula is about `(log² K / K) ^ (1/3)`.
So a constant probability of success bounds `K`. -/
theorem fastest_needs_table : FastestNeedsTable := by
  intro p p_pos C₀
  obtain ⟨C, C_pos, le_C⟩ : ∃ C : ℝ, 0 < C ∧ C₀ ≤ C := ⟨max C₀ 1, by positivity, le_max_left _ _⟩
  obtain ⟨k, k_large, too_large⟩ : ∃ k : ℕ, 30 ≤ k ∧ (15 + 4 / 3 * k) ^ 2 * (2 * C) ^ 9 < (p / 54) ^ 3 * 2 ^ k :=
    ((eventually_ge_atTop 30).and (by growth)).exists
  have c_pos : 0 < C / 2 ^ k := by positivity
  refine ⟨C / 2 ^ k, c_pos, ?_⟩
  filter_upwards [((tendsto_rpow_atTop (y := 1 / 3) (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 ^ 10 / (C / 2 ^ k)), eventually_ge_atTop 3] with N N_large three_le _ M T S algorithm within succeeds fast
  have cube := cubeRoot_pow N.cast_nonneg
  rw [Function.comp_apply, div_le_iff₀' c_pos] at N_large
  have n_pos : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos N)) _
  generalize (N : ℝ) ^ (1 / 3 : ℝ) = n at *
  refine le_of_not_gt fun little => ?_
  -- Give the algorithm space `S'` and `2 ^ k S'` queries.
  obtain ⟨S', S'_large, S'_small⟩ : ∃ S' : ℕ, C / 2 ^ k * n ≤ S' ∧ S' / 2 ≤ C / 2 ^ k * n :=
    ⟨⌈C / 2 ^ k * n⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (mul_pos c_pos n_pos).le]⟩
  have space : S ≤ S' := Nat.cast_le.1 (little.le.trans S'_large)
  have enough : 2 ^ 10 ≤ S' := by exact_mod_cast N_large.trans S'_large
  have S'_pos : 1 ≤ S' := by omega
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at S'_large
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at S'_small
  have queries : T ≤ 2 ^ k * S' :=
    (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith [mul_le_mul_of_nonneg_right le_C n_pos.le])
  have bound := succeeds.trans (closed_formula M N (2 ^ k * S') S' algorithm three_le enough
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos k_large))
    ⟨fun P hP => (within.1 P hP).trans queries, fun P hP => (within.2 P hP).trans (Nat.pow_le_pow_right two_pos space)⟩)
  rw [Λ_mul S'_pos S'_pos, Λ_self S'_pos, ← cube, le_div_iff₀ (by positivity), ← div_le_iff₀' (by norm_num)] at bound
  have cubed := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) bound 3) (by positivity : (0 : ℝ) ≤ 2 ^ k)
  rw [cubeRoot_pow (by positivity)] at cubed
  push_cast at cubed
  have few := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 2 ^ k * S' ≤ 2 * C * n) 9)
    (sq_nonneg (15 + 4 / 3 * k : ℝ))
  generalize (2 : ℝ) ^ k = K at cubed few too_large
  linarith [mul_lt_mul_of_pos_right too_large (pow_pos n_pos 9)]

end CollisionMemory
