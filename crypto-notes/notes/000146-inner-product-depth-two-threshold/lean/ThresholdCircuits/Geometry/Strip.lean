import ThresholdCircuits.Geometry.Stationary
import Shared.LinearAlgebra.Estimates

/-!
# A short cut through a cone

Join a point `z` by geodesics to all points of a path of length `D`. Follow the path while moving slowly towards `z`, by
a fraction `θ` in all. The law of cosines, averaged over a thin strip along this curve, bounds the distance between its
ends as in the plane, to first order in `θ`.
-/

noncomputable section

namespace ThresholdCircuits.Geometry

open Filter Topology Finset Real

variable {X : Type}

/-- The values of `F` on a fine grid, whose `n`-th box is a strip along the diagonal of the unit square. -/
def sample (F : ℝ → ℝ → X) (n : ℕ) (P : ℤ × ℤ) : X := F (P.1 / columns n) ((P.1 + P.2) / columns n)

theorem sample_up (F : ℝ → ℝ → X) (n : ℕ) (P : ℤ × ℤ) :
    sample F n (P + (0, 1)) = F (P.1 / columns n) ((P.1 + P.2) / columns n + 1 / columns n) := by
  simp [sample, add_div, add_assoc]

theorem sample_across (F : ℝ → ℝ → X) (n : ℕ) (P : ℤ × ℤ) :
    sample F n (P + (1, -1)) = F (P.1 / columns n + 1 / columns n) ((P.1 + P.2) / columns n) := by
  simp only [sample, Prod.fst_add, Prod.snd_add]
  congr 1 <;> push_cast <;> ring

/-- Increments along the strip telescope. -/
theorem hasAverage_increment {Φ : ℝ → ℝ → ℝ} {K : ℝ} (K0 : 0 ≤ K)
    (lipschitz : ∀ t τ τ', Φ t τ' - Φ t τ ≤ K * |τ' - τ|) :
    HasAverage (fun n P => columns n * sample Φ n (P + (1, 0)) - columns n * sample Φ n P) (Φ 1 1 - Φ 0 0) := by
  refine hasAverage_of_sum (2 * K) fun n => ?_
  rw [sum_comm]
  refine (abs_sum_le_card_mul (M := (n + 1) * (2 * K)) fun k hk => ?_).trans (by simp [columns_cast, mul_assoc])
  have pos := columns_pos n
  have near (t τ : ℝ) : |columns n * (Φ t (τ + k / columns n) - Φ t τ)| ≤ K * (n + 1) := by
    have : |Φ t (τ + k / columns n) - Φ t τ| ≤ K * |τ + k / columns n - τ| :=
      abs_sub_le_iff.2 ⟨lipschitz .., abs_sub_comm τ _ ▸ lipschitz ..⟩
    rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg k.cast_nonneg pos.le), ← mul_div_assoc, le_div_iff₀' pos] at this
    rw [abs_mul, abs_of_pos pos]
    exact this.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.1 hk).le) K0)
  have telescope := sum_range_sub (fun i => columns n * sample Φ n (i, k)) (columns n)
  simp only [Nat.cast_succ] at telescope
  rw [sum_sub_distrib]
  simp only [Prod.mk_add_mk, add_zero]
  rw [telescope, sum_const, card_range, nsmul_eq_mul]
  simp only [sample, Int.cast_natCast, add_div, div_self pos.ne', Nat.cast_zero, Int.cast_zero, zero_div]
  have first := abs_le.1 (near 0 0)
  have last := abs_le.1 (near 1 1)
  exact abs_le.2 ⟨by linarith [first.2, last.1], by linarith [first.1, last.2]⟩

/-- The fraction of the distance to `z` that is left at time `τ`. -/
def radius (θ τ : ℝ) : ℝ := exp (-(θ * max τ 0))

variable {θ : ℝ}

theorem radius_mem (θ0 : 0 ≤ θ) (τ : ℝ) : radius θ τ ∈ Set.Icc 0 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg θ0 (le_max_right ..)))⟩

theorem radius_sub_le (θ τ τ' : ℝ) : radius θ τ - radius θ τ' ≤ radius θ τ * (θ * (max τ' 0 - max τ 0)) := by
  have := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (θ * (max τ' 0 - max τ 0))) (exp_pos (-(θ * max τ 0))).le
  rw [← exp_add, show -(θ * max τ 0) + -(θ * (max τ' 0 - max τ 0)) = -(θ * max τ' 0) by ring] at this
  simp only [radius]
  linarith

theorem abs_radius_sub_le (θ0 : 0 ≤ θ) (τ τ' : ℝ) : |radius θ τ' - radius θ τ| ≤ θ * |τ' - τ| := by
  have le (τ τ' : ℝ) : radius θ τ - radius θ τ' ≤ θ * |τ' - τ| :=
    (radius_sub_le θ τ τ').trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_max_sub_max_le_abs τ' τ 0)) θ0) (radius_mem θ0 τ).1).trans
        (mul_le_of_le_one_left (by positivity) (radius_mem θ0 τ).2)
  exact abs_sub_le_iff.2 ⟨abs_sub_comm τ τ' ▸ le τ' τ, le τ τ'⟩

/-- For each `t`, the points `G t r` form a geodesic of length `L t` from `z`, and they move with speed at most
`r D`. -/
structure IsCone (ρ : X → X → ℝ) (z : X) (G : ℝ → ℝ → X) (L : ℝ → ℝ) (D : ℝ) : Prop where
  radial : ∀ t, ∀ r ∈ Set.Icc 0 1, ρ z (G t r) = r * L t
  along : ∀ t, ∀ r ∈ Set.Icc 0 1, ∀ r' ∈ Set.Icc 0 1, ρ (G t r) (G t r') = |r' - r| * L t
  across : ∀ t t', ∀ r ∈ Set.Icc 0 1, ρ (G t r) (G t' r) ≤ r * (|t' - t| * D)
  bounded : ∃ M, ∀ t, L t ≤ M

/-- The cone in coordinates in which the distance to `z` decays exponentially with `τ`. -/
def spiral (G : ℝ → ℝ → X) (θ t τ : ℝ) : X := G t (radius θ τ)

/-- The mean square of the radius on the strip is about `1 - θ`. -/
theorem HasAverage.le_of_radius {f : ℕ → ℤ × ℤ → ℝ} {U D : ℝ} (hU : HasAverage f U) (θ0 : 0 < θ)
    (le : ∀ n P, f n P ≤ (radius θ ((P.1 + P.2) / columns n) * D) ^ 2) : U ≤ D ^ 2 * (1 - θ + 5 * θ ^ 2) := by
  refine (hU.le
    (hasAverage_increment (Φ := fun t _ => D ^ 2 * ((1 + 5 * θ ^ 2) * t - θ * t ^ 2)) le_rfl (by simp)) ?_).trans_eq
    (by ring)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / θ)] with n large i hi k
  have pos := columns_pos n
  have fine : 1 / (columns n : ℝ) ≤ θ :=
    (one_div_le pos θ0).2 (large.trans (Nat.cast_le.2 (n.le_succ.trans (Nat.le_mul_self _))))
  have t0 : 0 ≤ (i : ℝ) / columns n := by positivity
  have t1 : (i : ℝ) / columns n ≤ 1 := (div_le_one pos).2 (Nat.cast_le.2 hi.le)
  have decay : radius θ ((i + k) / columns n) ^ 2 ≤ exp (-(2 * θ * (i / columns n))) := by
    rw [radius, sq, ← exp_add, max_eq_left (by positivity), exp_le_exp, add_div]
    linarith only [show 0 ≤ θ * (k / columns n) by positivity]
  refine (le n _).trans ?_
  simp only [sample, Prod.mk_add_mk, Int.cast_add, Int.cast_natCast, Int.cast_one]
  calc _ ≤ (1 + 5 * θ ^ 2 - 2 * θ * (i / columns n) - θ * (1 / columns n)) * D ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right (decay.trans ?_) (sq_nonneg D)
        linarith only [exp_le_one_add_add_sq (x := -(2 * θ * (i / columns n))) (by linarith only [mul_nonneg θ0.le t0]),
          mul_le_mul_of_nonneg_left fine θ0.le, mul_le_mul_of_nonneg_left (pow_le_one₀ t0 t1 (n := 2)) (sq_nonneg θ)]
    _ = _ := by field

namespace IsCone

variable {ρ : X → X → ℝ} {z : X} {G : ℝ → ℝ → X} {L : ℝ → ℝ} {D : ℝ} (cone : IsCone ρ z G L D)
include cone

theorem nonneg (metric : IsPseudometric ρ) (t : ℝ) : 0 ≤ L t := by
  simpa [cone.radial t 1 ⟨zero_le_one, le_rfl⟩] using metric.nonneg z (G t 1)

theorem exists_bound (metric : IsPseudometric ρ) (θ0 : 0 ≤ θ) : ∃ M, 0 ≤ M ∧ (∀ t τ, ρ z (spiral G θ t τ) ≤ M) ∧
    ∀ t τ τ', ρ (spiral G θ t τ) (spiral G θ t τ') ≤ θ * M * |τ' - τ| := by
  obtain ⟨M, hM⟩ := cone.bounded
  have mem := radius_mem θ0
  have L0 := cone.nonneg metric
  exact ⟨M, (L0 0).trans (hM 0),
    fun t τ => (cone.radial t _ (mem τ)).trans_le ((mul_le_of_le_one_left (L0 t) (mem τ).2).trans (hM t)),
    fun t τ τ' => (cone.along t _ (mem τ) _ (mem τ')).trans_le
      ((mul_le_mul (abs_radius_sub_le θ0 τ τ') (hM t) (L0 t) (by positivity)).trans_eq (by ring))⟩

/-- A step along the path is shorter in proportion to the radius. -/
theorem step_across (θ0 : 0 ≤ θ) (n : ℕ) (P : ℤ × ℤ) :
    columns n * ρ (sample (spiral G θ) n P) (sample (spiral G θ) n (P + (1, -1))) ≤
    radius θ ((P.1 + P.2) / columns n) * D := by
  rw [sample_across, ← le_div_iff₀' (columns_pos n)]
  refine (cone.across _ _ _ (radius_mem θ0 _)).trans_eq ?_
  rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  ring

/-- A step up moves straight towards `z`, at a speed of about `θ` times the distance. -/
theorem step_up (metric : IsPseudometric ρ) (θ0 : 0 ≤ θ) {N τ : ℝ} (t : ℝ) (pos : 0 < N) (τ0 : 0 ≤ τ) :
    N * ρ (spiral G θ t τ) (spiral G θ t (τ + 1 / N)) ≤ θ * ρ z (spiral G θ t τ) ∧
    (θ * ρ z (spiral G θ t (τ + 1 / N))) ^ 2 ≤
      N * (-(θ / 2) * ρ z (spiral G θ t (τ + 1 / N)) ^ 2) - N * (-(θ / 2) * ρ z (spiral G θ t τ) ^ 2) := by
  have mem := radius_mem θ0
  have le := radius_sub_le θ τ (τ + 1 / N)
  have ge := radius_sub_le θ (τ + 1 / N) τ
  rw [max_eq_left τ0, max_eq_left (by positivity)] at le ge
  simp only [spiral, cone.radial t _ (mem _), cone.along t _ (mem _) _ (mem _)]
  have r0 := (mem (τ + 1 / N)).1
  generalize radius θ (τ + 1 / N) = r', radius θ τ = r at le ge r0 ⊢
  replace le : N * (r - r') ≤ θ * r := (le_div_iff₀' pos).1 (le.trans_eq (by ring))
  replace ge : θ * r' ≤ N * (r - r') := (div_le_iff₀' pos).1 (by rw [div_eq_mul_one_div]; linarith only [ge])
  rw [abs_of_nonpos (le_of_mul_le_mul_left (by linarith only [ge, mul_nonneg θ0 r0]) pos)]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right le (cone.nonneg metric t)], by
    linarith only [mul_le_mul_of_nonneg_left ge (mul_nonneg (mul_nonneg θ0 r0) (sq_nonneg (L t))),
      mul_nonneg (mul_nonneg θ0 pos.le) (sq_nonneg ((r - r') * L t))]⟩

/-- **The short cut.** Along the spiral, the distance from any point `x` grows by no more than the length that the
spiral would have in the plane. -/
theorem shortcut (eight : IsEightPoint ρ) (D0 : 0 ≤ D) (θ0 : 0 < θ) (x : X) :
    (ρ x (G 1 (exp (-θ))) - ρ x (G 0 1)) ^ 2 ≤ D ^ 2 * (1 - θ + 5 * θ ^ 2) + θ * (L 0 ^ 2 - (exp (-θ) * L 1) ^ 2) := by
  have metric := eight.1
  obtain ⟨M, M0, inside, up⟩ := cone.exists_bound metric θ0.le
  have across := cone.step_across θ0.le
  have inward (n i k : ℕ) := cone.step_up metric θ0.le (τ := ((i : ℤ) + (k : ℤ)) / columns n) ((i : ℤ) / columns n)
    (columns_pos n) (by positivity)
  have first : spiral G θ 0 0 = G 0 1 := by simp [spiral, radius]
  have last : spiral G θ 1 1 = G 1 (exp (-θ)) := by simp [spiral, radius]
  generalize spiral G θ = F at inside up across inward first last
  have square (p q : X) : -(θ / 2) * ρ z q ^ 2 - -(θ / 2) * ρ z p ^ 2 ≤ (θ * ρ z p + θ * ρ z q) / 2 * ρ p q := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.1 (metric.abs_sub_le z p q)).1
      (mul_nonneg θ0.le (add_nonneg (metric.nonneg z p) (metric.nonneg z q)))]
  have grid (n : ℕ) := (eight.comp (sample F n)).const_mul (columns_pos n)
  have steps := uniformlyBounded_steps (M := D) (M' := θ * M) (fun n => (grid n).1)
    (fun n P => (across n P).trans (mul_le_of_le_one_left D0 (radius_mem θ0.le _).2)) fun n P => by
      rw [sample_up, ← le_div_iff₀' (columns_pos n)]
      exact (up ..).trans_eq (by rw [add_sub_cancel_left, abs_of_nonneg (by positivity), mul_one_div])
  have squares := hasAverage_increment (Φ := fun t τ => -(θ / 2) * ρ z (F t τ) ^ 2) (K := θ * M * (θ * M))
    (by positivity)
    fun t τ τ' => (square _ _).trans <| (mul_le_mul (b := θ * M)
      (by linarith only [mul_le_mul_of_nonneg_left (add_le_add (inside t τ) (inside t τ')) θ0.le]) (up t τ τ')
      (metric.nonneg _ _) (by positivity)).trans_eq (by ring)
  have progress := hasAverage_increment (Φ := fun t τ => ρ x (F t τ)) (K := θ * M) (by positivity)
    fun t τ τ' => by linarith only [up t τ τ', metric.triangle x (F t τ) (F t τ')]
  obtain ⟨U, hU, cosines⟩ := average_cosines (ω := fun n P => θ * ρ z (sample F n P))
    (α := fun n P => columns n * (-(θ / 2) * ρ z (sample F n P) ^ 2)) (β := fun n P => columns n * ρ x (sample F n P))
    grid steps ⟨θ * M, fun n P =>
      (abs_of_nonneg (mul_nonneg θ0.le (metric.nonneg _ _))).trans_le (mul_le_mul_of_nonneg_left (inside _ _) θ0.le)⟩
    (fun n P Q => by
      linarith only [mul_le_mul_of_nonneg_left (square (sample F n P) (sample F n Q)) (columns_pos n).le])
    (fun n P Q => by
      linarith only [mul_le_mul_of_nonneg_left (metric.triangle x (sample F n P) (sample F n Q)) (columns_pos n).le])
    (fun n i k => by rw [sample_up]; exact (inward n i k).1) (fun n i k => by rw [sample_up]; exact (inward n i k).2)
    squares progress
  have speed := hU.le_of_radius θ0 fun n P => pow_le_pow_left₀ (mul_nonneg (columns_pos n).le (metric.nonneg _ _))
    (across n P) 2
  rw [first, last, cone.radial _ _ ⟨zero_le_one, le_rfl⟩,
    cone.radial _ _ ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 θ0.le)⟩] at cosines
  linarith only [cosines, speed]

end IsCone

end ThresholdCircuits.Geometry
