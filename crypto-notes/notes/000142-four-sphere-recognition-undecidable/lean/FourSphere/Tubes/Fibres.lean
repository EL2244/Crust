import FourSphere.Tubes.Patch

/-!
# Shrinking a tube, and pushing it aside

Both are done by a PL homeomorphism of the cross-section that acts on each coordinate separately, and fades out near the
boundary.
-/
noncomputable section

namespace FourSphere

open Set Metric

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] {p q : ℕ}

/-! ## Moves of the cross-section -/

/-- An increasing PL homeomorphism `θ` of the line, with the inverse `θ'`, that moves only the interval `(-ρ, ρ)`. -/
structure IsLineMove (ρ : ℝ) (θ θ' : ℝ → ℝ) : Prop where
  le_iff : ∀ s t, θ s ≤ t ↔ s ≤ θ' t
  le_iff' : ∀ s t, θ' s ≤ t ↔ s ≤ θ t
  fix : ∀ t, ρ ≤ t ∨ t ≤ -ρ → θ t = t

/-- Apply `θ` to each coordinate, but move it no further than a bound that falls to zero at radius `ρ + 1/8`. -/
def fade (ρ : ℝ) (θ : ℝ → ℝ) (y : R q) : R q := fun j =>
  max (y j - max 0 (32 * (ρ - ‖y‖) + 4)) (min (y j + max 0 (32 * (ρ - ‖y‖) + 4)) (θ (y j)))

namespace IsLineMove

variable {ρ : ℝ} {θ θ' : ℝ → ℝ} {y : R q} (h : IsLineMove ρ θ θ')
include h

theorem left (t : ℝ) : θ' (θ t) = t := le_antisymm ((h.le_iff' _ _).2 le_rfl) ((h.le_iff _ _).1 le_rfl)

theorem symm : IsLineMove ρ θ' θ := ⟨h.le_iff', h.le_iff, fun t ht => by simpa only [h.fix t ht] using h.left t⟩

theorem fix_or_inside (t : ℝ) : θ t = t ∨ -ρ < t ∧ t < ρ ∧ -ρ < θ t ∧ θ t < ρ := by
  have := h.fix t; have := h.symm.fix (θ t); have := h.left t
  grind

theorem fade_inside (small : ρ ≤ 2) (hy : ‖y‖ ≤ ρ) : fade ρ θ y = fun j => θ (y j) := by
  funext j
  have := h.fix_or_inside (y j)
  simp only [fade]; grind

theorem norm_fade_lt_iff {r : ℝ} (pos : 0 < ρ) (le : ρ ≤ r) : ‖fade ρ θ y‖ < r ↔ ‖y‖ < r := by
  rw [pi_norm_lt_iff (pos.trans_le le), pi_norm_lt_iff (pos.trans_le le)]
  refine forall_congr' fun j => ?_
  have := h.fix_or_inside (y j)
  simp only [fade, Real.norm_eq_abs, abs_lt]; grind

theorem fade_fade (pos : 0 < ρ) (small : ρ ≤ 2) (y : R q) : fade ρ θ' (fade ρ θ y) = y := by
  rcases lt_or_ge ‖y‖ ρ with hy | hy
  · rw [h.symm.fade_inside small ((h.norm_fade_lt_iff pos le_rfl).2 hy).le, h.fade_inside small hy.le]
    exact funext fun j => h.left _
  have le : ‖y‖ ≤ ‖fade ρ θ y‖ := not_lt.1 (mt (h.norm_fade_lt_iff pos hy).1 (lt_irrefl _))
  have same : ‖fade ρ θ y‖ = ‖y‖ := le_antisymm (not_lt.1 (mt (h.norm_fade_lt_iff pos (hy.trans le)).2 (lt_irrefl _))) le
  funext j
  rw [fade, same]
  have := h.le_iff (y j) (fade ρ θ y j); have := h.le_iff' (fade ρ θ y j) (y j)
  have eq : fade ρ θ y j = _ := fade.eq_1 ..
  generalize fade ρ θ y j = z at *
  grind

theorem exists_move (pos : 0 < ρ) (small : ρ ≤ 2) (hθ : Continuous θ) (hθ' : Continuous θ')
    (semilinear_fade : IsSemilinearMap (fade (q := q) ρ θ)) :
    ∃ k : Equiv.Perm (R q), IsMove (closedBall 0 (ρ + 1 / 8)) k ∧ ∀ y, ‖y‖ ≤ ρ → k y = fun j => θ (y j) := by
  refine ⟨⟨fade ρ θ, fade ρ θ', h.fade_fade pos small, h.symm.fade_fade pos small⟩,
    ⟨semilinear_fade, ?_, ?_, _, isCompact_closedBall _ _, Subset.rfl, fun y hy => funext fun j => ?_⟩,
    fun _ => h.fade_inside small⟩
  · exact continuous_pi (f := fade ρ θ) fun j => by unfold fade; fun_prop
  · exact continuous_pi (f := fade ρ θ') fun j => by unfold fade; fun_prop
  · have : ρ + 1 / 8 < ‖y‖ := by simpa using hy
    show fade ρ θ y j = y j
    simp only [fade]; grind

end IsLineMove

theorem coord_bounds {y : R q} {r : ℝ} (hy : ‖y‖ ≤ r) (j : Fin q) : -r ≤ y j ∧ y j ≤ r :=
  abs_le.1 ((norm_le_pi_norm y j).trans hy)

/-- A move of the ball of radius `5/4` shrinks the unit ball by any power of two. -/
theorem exists_shrinking_move (n : ℕ) :
    ∃ k : Equiv.Perm (R q), IsMove (closedBall 0 (5 / 4)) k ∧ ∀ y, ‖y‖ ≤ 1 → k y = (1 / 2 : ℝ) ^ n • y := by
  have line : IsLineMove (9 / 8) (fun t => max (min t (5 * t - 9 / 2)) (min (t / 2) (max t (5 * t + 9 / 2))))
      fun t => min (max t ((t + 9 / 2) / 5)) (max (2 * t) (min t ((t - 9 / 2) / 5))) := by
    constructor <;> simp only [le_antisymm_iff, max_le_iff, min_le_iff, le_min_iff, le_max_iff] <;> grind
  obtain ⟨half, move, eq⟩ := line.exists_move (q := q) (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
    (by semilinear)
  have halves (y : R q) (hy : ‖y‖ ≤ 1) : half y = (1 / 2 : ℝ) • y := (eq y (by linarith)).trans <| funext fun j => by
    have := coord_bounds hy j
    simp only [Pi.smul_apply, smul_eq_mul, le_antisymm_iff, max_le_iff, min_le_iff, le_min_iff, le_max_iff]
    grind
  induction n with
  | zero => exact ⟨1, .one, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, shrinks⟩ := ih
    refine ⟨k * half, hk.mul (move.mono (by norm_num)), fun y hy => ?_⟩
    rw [Equiv.Perm.mul_apply, halves y hy, shrinks _ (by rw [norm_smul]; norm_num; linarith), smul_smul, pow_succ]

/-- A move of the ball of radius `15/8` translates the points near 0 by `3/2` in every coordinate. -/
theorem exists_translating_move :
    ∃ k : Equiv.Perm (R q), IsMove (closedBall 0 (15 / 8)) k ∧ ∀ y, ‖y‖ ≤ 1 / 8 → k y = fun j => y j + 3 / 2 := by
  have line : IsLineMove (7 / 4) (fun t => max t (min (t + 3 / 2) (min ((t + 21) / 13) ((25 * t + 21) / 13))))
      fun t => min t (max (t - 3 / 2) (max (13 * t - 21) ((13 * t - 21) / 25))) := by
    constructor <;> simp only [le_antisymm_iff, max_le_iff, min_le_iff, le_min_iff, le_max_iff] <;> grind
  obtain ⟨k, move, eq⟩ := line.exists_move (q := q) (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
    (by semilinear)
  refine ⟨k, move.mono (by norm_num), fun y hy => (eq y (by linarith)).trans <| funext fun j => ?_⟩
  have := coord_bounds hy j
  grind

/-! ## The same moves in a tube -/

variable {N : Set E} {T : ι → R p × R q → E} {k : Equiv.Perm (R q)} {r ρ : ℝ}

theorem IsMove.isPLEquiv_tube (hk : IsMove (closedBall 0 ρ) k) (lt : ρ < r) (hr : IsSemilinear (tube (p := p) (q := q) r)) :
    IsPLEquiv (fun a : R p × R q => (a.1, k a.2)) (tube r) (tube r) := by
  have mem (y) : ‖k y‖ < r ↔ ‖y‖ < r := by simpa using (hk.mono (closedBall_subset_ball lt)).mem_iff (x := y)
  have := hk.continuous; have := hk.continuous_symm
  exact .of_inverse (g := fun a => (a.1, k.symm a.2)) hr (by semilinear) (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (fun a ha => ⟨ha.1, (mem _).2 ha.2⟩)
    (fun a ha => ⟨ha.1, (mem _).1 (by simpa using ha.2)⟩) (by simp) (by simp)

/-- A move of the cross-section, made along all the tubes, extends to the whole space. -/
theorem FramedAt.exists_move_fibres [Finite ι] (h : FramedAt N T 2) (hN : IsSemilinear N) (hk : IsMove (closedBall 0 ρ) k)
    (lt : ρ < 2) : ∃ g, IsPLEquiv g N N ∧ (∀ i, ∀ a ∈ tube 2, g (T i a) = T i (a.1, k a.2)) ∧
      ∀ z ∉ region T (closedTube ρ), g z = z :=
  h.embs.exists_extension hN (hk.isPLEquiv_tube lt (by semilinear)) (closedTube_subset_tube lt)
    isCompact_closedTube fun a ha => Prod.ext rfl (hk.apply_eq fun mem => ha.2 ⟨ha.1.1, by simpa using mem⟩)

theorem norm_half_pow_smul (n : ℕ) (y : R q) : ‖(1 / 2 : ℝ) ^ n • y‖ = (1 / 2) ^ n * ‖y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- Every germ of a framing comes from a tube of radius 3. -/
theorem IsFramed.exists_framedAt (h : IsFramed N T) : ∃ T', SameGerm T T' ∧ FramedAt N T' 3 := by
  obtain ⟨r, h⟩ := h
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (div_pos h.pos three_pos) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨k, hk, shrinks⟩ := exists_shrinking_move (q := q) n
  have norm := norm_half_pow_smul (q := q) n
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, (1 / 2 : ℝ) ^ n = ε := ⟨(1 / 2) ^ n, by push_cast; rfl⟩
  have pos : (0 : ℝ) < ε := hε ▸ by positivity
  rw [hε] at small shrinks norm
  -- expand near the core, and then scale everything down
  have scale : IsPLEmb (fun a : R p × R q => (a.1, (ε : ℝ) • a.2)) (tube 3) (tube r) := by
    refine ⟨.of_inverse (g := fun a => (a.1, (ε : ℝ)⁻¹ • a.2)) (B := tube (ε * 3)) (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) (fun a ha => ⟨ha.1, ?_⟩) (fun a ha => ⟨ha.1, ?_⟩)
      (fun _ _ => by simp [inv_smul_smul₀ pos.ne']) (fun _ _ => by simp [smul_inv_smul₀ pos.ne'])
      (isOpenIn_tube (by linarith)), by semilinear⟩
    · exact (norm _).trans_lt (mul_lt_mul_of_pos_left ha.2 pos)
    · exact lt_of_mul_lt_mul_left (by rw [← norm, smul_inv_smul₀ pos.ne']; exact ha.2) pos.le
  have emb := scale.comp (hk.inv.isPLEquiv_tube (by norm_num) (by semilinear)).1
  refine ⟨fun i a => T i (a.1, (ε : ℝ) • k⁻¹ a.2), ⟨ε, pos, fun i a ha => congrArg (T i) (Prod.ext rfl ?_)⟩, three_pos,
    fun i => (h.emb i).comp emb, fun i j a ha b hb => h.disjoint i j _ (emb.mapsTo ha) _ (emb.mapsTo hb)⟩
  have : k ((ε : ℝ)⁻¹ • a.2) = a.2 := by
    rw [shrinks _ (le_of_mul_le_mul_left ?_ pos), smul_inv_smul₀ pos.ne']
    rw [← norm, smul_inv_smul₀ pos.ne', mul_one]
    exact ha.2.le
  exact ((congrArg _ (k.symm_apply_eq.2 this.symm)).trans (smul_inv_smul₀ pos.ne' _)).symm

end FourSphere
