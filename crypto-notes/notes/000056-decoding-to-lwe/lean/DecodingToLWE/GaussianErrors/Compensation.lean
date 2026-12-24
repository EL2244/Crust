import Shared.Probability.Distance

/-! # Compensating for a rare error

An error that is usually zero moves a point only rarely. So its effect on distributions is close to the identity and can be
inverted: to arrive at the law γ after the error, start from a law that is skewed the opposite way. The paper uses this twice,
for Gaussian errors (Lemma 11.4) and for rounding (Lemma 12.1). Here it is proved once, by linear algebra. -/

namespace DecodingToLWE
open Classical Finset

/-- A non-negative matrix whose diagonal dominates maps some non-negative vector to the vector of ones. -/
theorem exists_nonneg_solution {I : Type} [Fintype I] [DecidableEq I] (M : I → I → ℝ) (nonneg : ∀ y z, 0 ≤ M y z)
    (diagonal : ∀ y, 3 / 4 ≤ M y y) (rest : ∀ y, ∑ z ∈ univ.erase y, M y z ≤ 1 / 4) :
    ∃ u : I → ℝ, (∀ z, 0 ≤ u z ∧ u z ≤ 2) ∧ ∀ y, ∑ z, M y z * u z = 1 := by
  -- By Gershgorin's theorem the matrix is invertible, so there is a solution.
  have invertible : (Matrix.of M).det ≠ 0 := det_ne_zero_of_sum_row_lt_diag fun y => by
    simp only [Matrix.of_apply, Real.norm_of_nonneg (nonneg y _)]
    linarith [diagonal y, rest y]
  obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 invertible.isUnit) 1
  have solves (y : I) : ∑ z, M y z * u z = 1 := congrFun hu y
  have near (b : ℝ) (h : ∀ z, |u z| ≤ b) (y : I) : |1 - M y y * u y| ≤ b / 4 := by
    rw [← solves y, ← add_sum_erase _ _ (mem_univ y), add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun z => M y z * b) fun z _ => ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg (nonneg y z)]; exact mul_le_mul_of_nonneg_left (h z) (nonneg y z)
    · rw [← sum_mul]; linarith [mul_le_mul_of_nonneg_right (rest y) ((abs_nonneg _).trans (h y))]
  -- A look at its largest entry shows that it is bounded, and therefore it is non-negative.
  have two (z : I) : |u z| ≤ 2 := by
    obtain ⟨y, -, top⟩ := exists_max_image univ (fun z => |u z|) ⟨z, mem_univ z⟩
    have triangle := abs_sub_abs_le_abs_sub (M y y * u y) 1
    rw [abs_sub_comm, abs_one, abs_mul, abs_of_nonneg (nonneg y y)] at triangle
    linarith [near _ (fun z => top z (mem_univ z)) y, top z (mem_univ z),
      mul_le_mul_of_nonneg_right (diagonal y) (abs_nonneg (u y))]
  refine ⟨u, fun z => ⟨?_, le_of_abs_le (two z)⟩, solves⟩
  exact nonneg_of_mul_nonneg_right (a := M z z) (by linarith [le_of_abs_le (near 2 two z)]) (by linarith [diagonal z])

variable {H : Type} {γ : Law H} {χ : Law ℕ} {move : H → ℕ → H} {C η : ℝ}

/-- Some reweighting of `γ`, followed by the error, gives every point in the support of `γ` exactly its mass. -/
theorem exists_density (still : ∀ z, move z 0 = z) (hC : 1 ≤ C) (rare : C * χ.pr (· ≠ 0) ≤ 1 / 4)
    (smooth : ∀ e ∈ χ.support, ∀ y ∈ γ.support, γ.pr (move · e = y) ≤ C * γ.mass y) :
    ∃ u : H → ℝ, (∀ z, 0 ≤ u z ∧ u z ≤ 2) ∧ ∀ y ∈ γ.support, (γ.ex fun z => u z * χ.pr (move z · = y)) = γ.mass y := by
  have mean (f : H → ℝ) : γ.ex f = ∑ z : γ.support, γ.mass z * f z :=
    (γ.ex_eq_sum_support f).trans (sum_coe_sort _ fun z => γ.mass z * f z).symm
  have stays (y : H) : 1 - χ.pr (· ≠ 0) ≤ χ.pr (move y · = y) :=
    (χ.pr_not _).ge.trans (χ.pr_mono fun e zero => by rw [not_not.1 zero, still])
  have inflow (y : γ.support) :
      (γ.ex fun z => χ.pr (move z · = y)) ≤ γ.mass y + (C - 1) * γ.mass y * χ.pr (· ≠ 0) := by
    rw [χ.pr_eq (· ≠ 0), ← Law.ex_const_mul]
    refine (γ.ex_comm χ _).trans_le ((χ.ex_mono_support fun e he => ?_).trans_eq
      ((χ.ex_add _ _).trans (congrArg (· + _) (χ.ex_const _))))
    show γ.pr (move · e = y) ≤ _
    by_cases zero : e = 0
    · simp [zero, still, Law.mass]
    · rw [ite_eq_left zero]; linarith [smooth e he y y.2]
  -- The entry (y, z) of the matrix is the mass that moves from `z` to `y`, relative to the mass of `y`.
  obtain ⟨u, range, solves⟩ := exists_nonneg_solution
    (fun y z : γ.support => γ.mass z * χ.pr (move z · = y) / γ.mass y)
    (fun _ _ => div_nonneg (mul_nonneg (γ.mass_nonneg _) (χ.pr_nonneg _)) (γ.mass_nonneg _))
    (fun y => by
      rw [mul_div_cancel_left₀ _ (Law.mass_pos y.2).ne']
      linarith [stays y, mul_le_mul_of_nonneg_right hC (χ.pr_nonneg (· ≠ 0))])
    (fun y => by
      have total := inflow y
      rw [mean, ← add_sum_erase _ _ (mem_univ y)] at total
      rw [← sum_div, div_le_iff₀ (Law.mass_pos y.2)]
      linarith [mul_le_mul_of_nonneg_left (stays y) (γ.mass_nonneg y), mul_le_mul_of_nonneg_left rare (γ.mass_nonneg y)])
  refine ⟨fun z => if h : z ∈ γ.support then u ⟨z, h⟩ else 0, fun z => ?_, fun y hy => ?_⟩
  · dsimp only; split
    exacts [range _, by norm_num]
  · have := solves ⟨y, hy⟩
    simp only [div_mul_eq_mul_div, ← sum_div] at this
    rw [← (div_eq_one_iff_eq (Law.mass_pos hy).ne').1 this, mean]
    exact sum_congr rfl fun z _ => by dsimp only; rw [dite_eq_left z.2]; ring

/-- **Compensating for a rare error.** The error `e` moves `z` to `move z e`. Suppose that no error increases the mass of a
point under `γ` by more than the factor `C`, or takes more than `η` of `γ` out of its support. If errors are rare in comparison
with `C`, then some law is moved close to `γ`. -/
theorem exists_compensation (still : ∀ z, move z 0 = z) (hC : 1 ≤ C) (rare : C * χ.pr (· ≠ 0) ≤ 1 / 4)
    (smooth : ∀ e ∈ χ.support, ∀ y ∈ γ.support, γ.pr (move · e = y) ≤ C * γ.mass y)
    (leak : ∀ e ∈ χ.support, γ.pr (move · e ∉ γ.support) ≤ η) :
    ∃ ν : Law H, Close (2 * η) (ν.bind fun z => χ.map (move z)) γ := by
  obtain ⟨u, range, hits⟩ := exists_density still hC rare smooth
  have pos : 0 < γ.ex u := by
    obtain ⟨y, hy⟩ := γ.support_nonempty
    exact (Law.mass_pos hy).trans_le <| (hits y hy).ge.trans <|
      γ.ex_mono fun z => mul_le_of_le_one_right (range z).1 (χ.pr_le_one _)
  obtain ⟨ν, scaled⟩ : ∃ ν : Law H, ∀ E, γ.ex u * (ν.bind fun z => χ.map (move z)).pr E =
      γ.ex fun z => u z * χ.pr fun e => E (move z e) :=
    ⟨γ.tilt (u · / γ.ex u) (fun z => div_nonneg (range z).1 pos.le) (by rw [Law.ex_div_const, div_self pos.ne']), fun E => by
      simp only [Law.pr_bind, Law.pr_map, Law.ex_tilt, div_mul_eq_mul_div, Law.ex_div_const, mul_div_cancel₀ _ pos.ne']⟩
  refine ⟨ν, close_of_pr_le fun E => ?_⟩
  generalize (ν.bind fun z => χ.map (move z)) = μ at scaled
  -- The result `μ` is proportional to `γ` on the support of `γ`, and has little mass outside.
  have inside (E : H → Prop) : γ.ex u * (μ.pr fun y => E y ∧ y ∈ γ.support) = γ.pr E := by
    rw [μ.pr_congr (F := (· ∈ γ.support.filter E)) fun y => by rw [mem_filter, and_comm], Law.pr_mem, mul_sum,
      γ.pr_eq_sum_support]
    exact sum_congr rfl fun y hy => (scaled _).trans (hits y (mem_filter.1 hy).1)
  have outside : γ.ex u * (μ.pr fun y => E y ∧ y ∉ γ.support) ≤ 2 * η := by
    rw [scaled]
    refine (γ.ex_mono fun z => mul_le_mul (range z).2 (χ.pr_mono (E' := (move z · ∉ γ.support)) fun _ => And.right)
      (χ.pr_nonneg _) two_pos.le).trans ?_
    rw [Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left ((γ.ex_comm χ _).trans_le (χ.ex_le_const_support leak)) two_pos.le
  have large : 1 ≤ γ.ex u :=
    (γ.pr_true.ge.trans (inside _).ge).trans (mul_le_of_le_one_right pos.le (μ.pr_le_one _))
  have := le_mul_of_one_le_left (μ.pr_nonneg E) large
  have split := congrArg (γ.ex u * ·) (μ.pr_and_add_pr_and_not E (· ∈ γ.support))
  simp only [mul_add] at split
  linarith [inside E]

/-- An error that rarely reaches `L` is close to one that never exceeds it. -/
theorem exists_bounded_errors (χ : Law ℕ) (L : ℕ) :
    ∃ χ' : Law ℕ, (∀ e ∈ χ'.support, e ≤ L) ∧ χ'.pr (· ≠ 0) ≤ χ.pr (1 ≤ ·) ∧ Close (χ.pr (L ≤ ·)) χ χ' := by
  refine ⟨χ.map (min · L), fun _ mem => ?_, χ.pr_mono (E := (min · L ≠ 0)) fun e _ => by omega,
    (close_map_map χ (fun e => e) (min · L)).mono (χ.pr_mono fun e _ => by omega)⟩
  obtain ⟨e, -, rfl⟩ := Law.mem_support_map.1 mem
  exact min_le_right e L

end DecodingToLWE
