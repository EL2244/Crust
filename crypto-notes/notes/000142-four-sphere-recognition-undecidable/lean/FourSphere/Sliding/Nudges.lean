import FourSphere.Sliding.Slides

/-!
# Nudges

Every slide that we need is made of *nudges* `x ↦ x + f(x) v`, which translate a compact set by a short vector `v` and
fade out around it. All data are rational, so only rational vectors can be used.
-/
namespace FourSphere.Sliding

open Set Metric Equiv

/-! ## Rational points -/

variable {K O : Set (R 4)} {x y v : R 4} {f g : R 4 → ℝ}

theorem exists_isRational_near (x : R 4) {ε : ℝ} (pos : 0 < ε) : ∃ y, IsRational y ∧ dist y x < ε := by
  choose q near using fun i => exists_rat_near (x i) pos
  exact ⟨fun i => q i, by semilinear, by rw [dist_comm, dist_eq_norm, pi_norm_lt_iff pos]; exact near⟩

theorem exists_isRational_mem (hO : IsOpen O) (hx : x ∈ O) : ∃ y, IsRational y ∧ y ∈ O :=
  let ⟨_, pos, sub⟩ := Metric.isOpen_iff.1 hO x hx
  (exists_isRational_near x pos).imp fun _ h => ⟨h.1, sub h.2⟩

/-- A rational vector is a multiple of a short one. -/
theorem exists_short (hv : IsRational v) {ε : ℝ} (pos : 0 < ε) :
    ∃ (n : ℕ) (w : R 4), 0 < n ∧ IsRational w ∧ ‖w‖ < ε ∧ v = (n : ℝ) • w := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / ε)
  have n_pos : (0 : ℝ) < n := (div_nonneg (norm_nonneg v) pos.le).trans_lt hn
  refine ⟨n, (n : ℝ)⁻¹ • v, by exact_mod_cast n_pos, by semilinear, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 n_pos).le, inv_mul_lt_iff₀ n_pos]
    exact (div_lt_iff₀ pos).1 hn
  · rw [smul_smul, mul_inv_cancel₀ n_pos.ne', one_smul]

/-! ## Cutting off a translation -/

/-- A nonnegative PL function with slope at most 1. -/
structure IsGentle (f : R 4 → ℝ) : Prop where
  isSemilinear : IsSemilinearMap f
  nonneg : ∀ x, 0 ≤ f x
  lipschitz : LipschitzWith 1 f

namespace IsGentle

theorem const {δ : ℚ} (h : (0 : ℝ) ≤ δ) : IsGentle fun _ => δ := ⟨by semilinear, fun _ => h, .const' _⟩

protected theorem min (hf : IsGentle f) (hg : IsGentle g) : IsGentle fun x => min (f x) (g x) where
  isSemilinear := by have := hf.isSemilinear; have := hg.isSemilinear; semilinear
  nonneg x := le_min (hf.nonneg x) (hg.nonneg x)
  lipschitz := by simpa using hf.lipschitz.min hg.lipschitz

/-- Raising a gentle function by a tent over a ball. -/
theorem max_tent (hf : IsGentle f) {c : R 4} (hc : IsRational c) (r : ℚ) :
    IsGentle fun x => max (f x) (r - dist x c) where
  isSemilinear := by have := hf.isSemilinear; semilinear
  nonneg x := le_max_of_le_left (hf.nonneg x)
  lipschitz := by simpa using hf.lipschitz.max ((LipschitzWith.const (r : ℝ)).sub (.dist_left c))

/-- Moving each point by a gentle multiple of a short vector is a homeomorphism, since it differs from the identity by a
contraction. -/
theorem exists_perm (hf : IsGentle f) (hv : IsRational v) (short : ‖v‖ ≤ 1 / 2) :
    ∃ k : Perm (R 4), IsSemilinearMap k ∧ Continuous k ∧ Continuous k.symm ∧ ∀ x, k x = x + f x • v := by
  have near : ApproximatesLinearOn (fun x => x + f x • v) (ContinuousLinearEquiv.refl ℝ (R 4) : R 4 →L[ℝ] R 4) univ (1 / 2) :=
    fun x _ y _ => calc
      ‖x + f x • v - (y + f y • v) - (x - y)‖ = ‖v‖ * ‖f x - f y‖ := by rw [mul_comm, ← norm_smul]; congr 1; module
      _ ≤ 1 / 2 * ‖x - y‖ := by gcongr; simpa using hf.lipschitz.norm_sub_le x y
      _ = _ := by norm_num
  let k := near.toHomeomorph _ (.inr (by norm_num))
  have := hf.isSemilinear
  exact ⟨k.toEquiv, show IsSemilinearMap fun x => x + f x • v by semilinear, k.continuous, k.symm.continuous, fun _ => rfl⟩

end IsGentle

/-- A gentle function that is positive on finitely many given balls and lives well inside `O`. It is raised over one
ball after another, so its nudges are slides. -/
theorem exists_gentle {ι : Type} (I : Finset ι) {c : ι → R 4} {r : ι → ℚ} (hc : ∀ i, IsRational (c i))
    (pos : ∀ i, (0 : ℝ) < r i) (sub : ∀ i, ball (c i) (2 * r i) ⊆ O) :
    ∃ f, IsGentle f ∧ (∀ i ∈ I, ∀ x ∈ ball (c i) (r i), 0 < f x) ∧ (∃ ε > 0, ∀ x, f x ≠ 0 → ball x ε ⊆ O) ∧
      ∀ δ : ℚ, (0 : ℝ) ≤ δ → ∀ v, IsRational v → ‖v‖ ≤ 1 / 2 →
        ∃ k, IsSlide O k ∧ ∀ x, k x = x + min (δ : ℝ) (f x) • v := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simpa using IsGentle.const (δ := 0) (by simp), by simp, ⟨1, one_pos, by simp⟩,
      fun δ hδ v _ _ => ⟨1, .one, fun x => by rw [min_eq_right hδ]; simp⟩⟩
  | insert i I _ ih =>
    obtain ⟨f, hf, positive, ⟨ε, ε_pos, inside⟩, slide⟩ := ih
    have same {x} (h : r i ≤ dist x (c i)) : max (f x) (r i - dist x (c i)) = f x :=
      max_eq_left (by linarith [hf.nonneg x])
    refine ⟨_, hf.max_tent (hc i) (r i), fun j hj x hx => ?_, ⟨min ε (r i), lt_min ε_pos (pos i), fun x hx y hy => ?_⟩,
      fun δ hδ v hv short => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [lt_max_of_lt_right (sub_pos.2 hx), lt_max_of_lt_left (positive j hj x hx)]
    · rw [mem_ball, lt_min_iff] at hy
      rcases le_or_gt (r i : ℝ) (dist x (c i)) with h | h
      · exact inside x (same h ▸ hx) hy.1
      · exact sub i (mem_ball.2 (by linarith [dist_triangle y x (c i), hy.2]))
    · obtain ⟨k, hk, eq⟩ := slide δ hδ v hv short
      obtain ⟨k', sl, cont, cont', eq'⟩ := ((IsGentle.const hδ).min (hf.max_tent (hc i) (r i))).exists_perm hv short
      have : IsMove (ball (c i) (2 * r i)) (k⁻¹ * k') := by
        refine ⟨?_, hk.isMove.continuous_symm.comp cont, cont'.comp hk.isMove.continuous, closedBall (c i) (r i),
          isCompact_closedBall .., closedBall_subset_ball (by linarith [pos i]), fun x hx => k.symm_apply_eq.2 ?_⟩
        · have := hk.isMove.inv.isSemilinear
          show IsSemilinearMap fun x => k⁻¹ (k' x)
          semilinear
        · exact (eq' x).trans (by rw [eq, same (not_le.1 hx).le])
      exact ⟨k', by simpa using hk.mul (.of_ball this (sub i)), eq'⟩

/-- A cutoff function that is 1 on `K` and lives well inside `O`, such that `x ↦ x + f(x) v` is a slide of `O` for every
short rational vector `v`. -/
structure Nudges (K O : Set (R 4)) where
  f : R 4 → ℝ
  ε : ℝ
  pos : 0 < ε
  isSemilinear : IsSemilinearMap f
  mem_Icc : ∀ x, f x ∈ Icc 0 1
  eq_one : ∀ x ∈ K, f x = 1
  inside : ∀ x, f x ≠ 0 → ball x ε ⊆ O
  exists_slide : ∀ v, IsRational v → ‖v‖ < ε → ∃ k, IsSlide O k ∧ ∀ x, k x = x + f x • v

theorem nonempty_nudges (hK : IsCompact K) (hO : IsOpen O) (sub : K ⊆ O) : Nonempty (Nudges K O) := by
  have around (x : K) : ∃ (c : R 4) (r : ℚ), IsRational c ∧ (0 : ℝ) < r ∧ x.1 ∈ ball c r ∧ ball c (2 * r) ⊆ O := by
    obtain ⟨ε, pos, inside⟩ := Metric.isOpen_iff.1 hO x (sub x.2)
    obtain ⟨r, r_pos, small⟩ := exists_rat_btwn (show 0 < ε / 3 by linarith)
    obtain ⟨c, hc, near⟩ := exists_isRational_near x r_pos
    exact ⟨c, r, hc, r_pos, mem_ball'.2 near,
      fun y hy => inside (mem_ball.2 (by linarith [dist_triangle y c x, mem_ball.1 hy]))⟩
  choose c r hc pos mem inside using around
  obtain ⟨I, cover⟩ := hK.elim_finite_subcover (fun x => ball (c x) (r x)) (fun _ => isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem ⟨x, hx⟩⟩
  obtain ⟨f, hf, positive, ⟨ε, ε_pos, inside⟩, slide⟩ := exists_gentle I hc pos inside
  obtain ⟨m, m_pos, least⟩ := hK.exists_forall_le' (a := 0) hf.lipschitz.continuous.continuousOn fun x hx =>
    let ⟨i, hi, h⟩ := mem_iUnion₂.1 (cover hx)
    positive i hi x h
  obtain ⟨δ, δ_pos, δ_lt⟩ := exists_rat_btwn m_pos
  refine ⟨fun x => (δ⁻¹ : ℚ) * min (δ : ℝ) (f x), min ε (δ / 2), lt_min ε_pos (half_pos δ_pos), ?_, fun x => ?_,
    fun x hx => ?_, fun x hx => (ball_subset_ball (min_le_left ..)).trans (inside x fun e => hx ?_),
    fun v hv short => ?_⟩
  · have := hf.isSemilinear
    semilinear
  · rw [Rat.cast_inv]
    exact ⟨mul_nonneg (inv_pos.2 δ_pos).le (le_min δ_pos.le (hf.nonneg x)), (inv_mul_le_one₀ δ_pos).2 (min_le_left ..)⟩
  · rw [min_eq_left (δ_lt.le.trans (least x hx)), Rat.cast_inv, inv_mul_cancel₀ δ_pos.ne']
  · rw [e, min_eq_right δ_pos.le, mul_zero]
  · obtain ⟨k, hk, eq⟩ := slide δ δ_pos.le (((δ⁻¹ : ℚ) : ℝ) • v) (by semilinear) (by
      rw [norm_smul, Rat.cast_inv, Real.norm_of_nonneg (inv_pos.2 δ_pos).le, inv_mul_le_iff₀ δ_pos]
      linarith [(lt_min_iff.1 short).2])
    exact ⟨k, hk, fun x => by rw [eq, smul_smul, mul_comm]⟩

/-- On its way to `x + f(x) v`, a point that moves stays in `O`. -/
theorem Nudges.add_smul_mem (N : Nudges K O) (moves : N.f x ≠ 0) (short : ‖v‖ < N.ε) {s : ℝ} (hs : s ∈ Icc 0 1) :
    x + s • v ∈ O := by
  refine N.inside x moves ?_
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans_lt short

/-- Repeated nudges take any rational point of a convex open set to any other. -/
theorem exists_slide_apply_eq (convex : Convex ℝ O) (hO : IsOpen O) (hx : x ∈ O) (hy : y ∈ O) (rx : IsRational x)
    (ry : IsRational y) : ∃ k, IsSlide O k ∧ k x = y := by
  obtain ⟨N⟩ := nonempty_nudges (K := (fun s : ℝ => x + s • (y - x)) '' Icc 0 1) (isCompact_Icc.image (by fun_prop)) hO
    (by rintro _ ⟨s, hs, rfl⟩; exact convex.add_smul_sub_mem hx hy hs)
  obtain ⟨n, w, pos, hw, short, eq⟩ := exists_short (v := y - x) (by semilinear) N.pos
  obtain ⟨k, hk, apply⟩ := N.exists_slide w hw short
  have pos : (0 : ℝ) < n := by exact_mod_cast pos
  have (j : ℕ) (le : j ≤ n) : (k ^ j) x = x + (j : ℝ) • w := by
    induction j with
    | zero => simp
    | succ j ih =>
      have le' : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le le
      rw [pow_succ', Perm.mul_apply, ih (by omega), apply, N.eq_one _ ⟨j / n, ⟨by positivity, (div_le_one pos).2 le'⟩,
        by simp only [eq, smul_smul, div_mul_cancel₀ _ pos.ne']⟩]
      push_cast
      module
  exact ⟨k ^ n, hk.pow n, by rw [this n le_rfl, ← eq, add_sub_cancel]⟩

end FourSphere.Sliding
