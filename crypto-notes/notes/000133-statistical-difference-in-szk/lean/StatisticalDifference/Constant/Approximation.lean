import Shared.Probability.Basic

/-!
# Uniform limits of linear combinations

The closed linear span of a family of functions, and the way that it is used: if `f` lies in it, then two thresholds for the
average of `f` can be told apart by an integer combination of the averages of the family.
-/

noncomputable section
namespace StatisticalDifference
open Finset
open scoped UniformConvergence

variable {X X' ι κ : Type} {D : Set X} {g : ι → X → ℝ} {f : X → ℝ} {ε : ℝ}

/-- The closure of the linear span of the functions `g i`, in the topology of uniform convergence on `D`. -/
def closedSpan (D : Set X) (g : ι → X → ℝ) : Submodule ℝ (X → ℝ) :=
  (Submodule.span ℝ (Set.range (UniformOnFun.ofFun {D} ∘ g))).topologicalClosure

private theorem mem_closure_iff_near {S : Set (X → ℝ)} :
    UniformOnFun.ofFun {D} f ∈ closure (X := X →ᵤ[{D}] ℝ) S ↔ ∀ ε > 0, ∃ f' ∈ S, ∀ x ∈ D, |f' x - f x| ≤ ε :=
  (mem_closure_iff_nhds_basis (UniformOnFun.hasBasis_nhds_of_basis X ℝ {D} _ (Set.singleton_nonempty D)
    (directedOn_singleton D) Metric.uniformity_basis_dist_le)).trans
    ⟨fun h ε pos => h (D, ε) ⟨rfl, pos⟩, fun h ⟨_, ε⟩ ⟨eq, pos⟩ => by obtain rfl : _ = D := eq; exact h ε pos⟩

theorem mem_closedSpan_iff :
    f ∈ closedSpan D g ↔ ∀ ε > 0, ∃ (K : ℕ) (w : Fin K → ℝ) (i : Fin K → ι), ∀ x ∈ D, |∑ j, w j * g (i j) x - f x| ≤ ε := by
  refine mem_closure_iff_near.trans (forall₂_congr fun ε _ => ⟨fun ⟨f', mem, close⟩ => ?_, fun ⟨K, w, i, close⟩ => ?_⟩)
  · obtain ⟨K, w, v, rfl⟩ := Submodule.mem_span_set'.1 (show f' ∈ Submodule.span ℝ (Set.range g) from mem)
    choose i eq using fun j => (v j).2
    exact ⟨K, w, i, by simpa [eq] using close⟩
  · exact ⟨∑ j, w j • g (i j), (Submodule.span ℝ (Set.range g)).sum_smul_mem w fun j _ => Submodule.subset_span ⟨i j, rfl⟩,
      by simpa using close⟩

theorem self_mem_closedSpan (i : ι) : g i ∈ closedSpan D g :=
  mem_closedSpan_iff.2 fun _ pos => ⟨1, 1, fun _ => i, by simp [pos.le]⟩

theorem mem_closedSpan_of_limit (h : ∀ ε > 0, ∃ f' ∈ closedSpan D g, ∀ x ∈ D, |f' x - f x| ≤ ε) : f ∈ closedSpan D g :=
  (isClosed_closure (X := X →ᵤ[{D}] ℝ)).closure_subset (mem_closure_iff_near.2 h)

/-- A change of variable. -/
theorem comp_mem_closedSpan {D' : Set X'} {g' : κ → X' → ℝ} {u : X' → X} (h : f ∈ closedSpan D g) (hu : D'.MapsTo u D)
    (each : ∀ i, g i ∘ u ∈ closedSpan D' g') : f ∘ u ∈ closedSpan D' g' := mem_closedSpan_of_limit fun ε pos =>
  let ⟨_, w, i, close⟩ := mem_closedSpan_iff.1 h ε pos
  ⟨∑ j, w j • g (i j) ∘ u, Submodule.sum_smul_mem _ w fun j _ => each (i j), fun x hx => by simpa using close _ (hu hx)⟩

/-! ## Rounding the coefficients -/

/-- Rounding `K` coefficients by `δ` each moves a combination of bounded numbers by at most `K δ`. -/
theorem abs_sum_sub_sum_le {K : ℕ} {w w' y : Fin K → ℝ} {δ : ℝ} (near : ∀ j, |w' j - w j| ≤ δ) (bounded : ∀ j, |y j| ≤ 1) :
    |∑ j, w' j * y j - ∑ j, w j * y j| ≤ K * δ := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => δ) fun j _ => ?_).trans (by simp))
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bounded j)).trans (near j)

/-- The coefficients may be taken to be rational. -/
theorem exists_rational_combination (h : f ∈ closedSpan D g) (bounded : ∀ i, ∀ x ∈ D, |g i x| ≤ 1) (pos : 0 < ε) :
    ∃ (K : ℕ) (w : Fin K → ℚ) (i : Fin K → ι), ∀ x ∈ D, |∑ j, w j * g (i j) x - f x| ≤ ε := by
  obtain ⟨K, w, i, close⟩ := mem_closedSpan_iff.1 h _ (half_pos pos)
  have δ : 0 < ε / 2 / (K + 1) := by positivity
  choose q near using fun j => exists_rat_near (w j) δ
  refine ⟨K, q, i, fun x hx => (abs_sub_le _ (∑ j, w j * g (i j) x) _).trans ?_⟩
  have moved := abs_sum_sub_sum_le (fun j => (abs_sub_comm ..).trans_le (near j).le) fun j => bounded (i j) x hx
  linarith [close x hx, div_mul_cancel₀ (ε / 2) (by positivity : (K + 1 : ℝ) ≠ 0)]

/-- Approximate `f` to within a quarter of the gap, scale up, and round the coefficients to integers. -/
theorem exists_integer_combination (h : f ∈ closedSpan D g) (bounded : ∀ i, ∀ x ∈ D, |g i x| ≤ 1) {α β : ℝ} (gap : β < α) :
    ∃ (N₀ : ℤ) (K : ℕ) (N : Fin K → ℤ) (i : Fin K → ι), ∀ μ : Law X, (∀ x ∈ μ.support, x ∈ D) →
      (α ≤ μ.ex f → 1 ≤ N₀ + ∑ j, N j * μ.ex (g (i j))) ∧ (μ.ex f ≤ β → N₀ + ∑ j, N j * μ.ex (g (i j)) ≤ -1) := by
  have γ : 0 < (α - β) / 4 := by linarith
  obtain ⟨K, w, i, close⟩ := mem_closedSpan_iff.1 h _ γ
  obtain ⟨N, pos, wide⟩ : ∃ N : ℝ, 0 < N ∧ N * ((α - β) / 4) = K + 2 := ⟨_, div_pos (by positivity) γ, div_mul_cancel₀ _ γ.ne'⟩
  have round (r : ℝ) : |⌊r⌋ - r| ≤ 1 := abs_le.2 ⟨by linarith [Int.lt_floor_add_one r], by linarith [Int.floor_le r]⟩
  have error (x : X) (hx : x ∈ D) : |∑ j, ⌊N * w j⌋ * g (i j) x - N * f x| ≤ K * 1 + (K + 2) := by
    refine (abs_sub_le _ (∑ j, N * w j * g (i j) x) _).trans
      (add_le_add (abs_sum_sub_sum_le (fun j => round (N * w j)) fun j => bounded (i j) x hx) ?_)
    simp only [mul_assoc, ← mul_sum, ← mul_sub, abs_mul, abs_of_pos pos, ← wide]
    exact mul_le_mul_of_nonneg_left (close x hx) pos.le
  refine ⟨⌊-(N * (α + β) / 2)⌋, K, fun j => ⌊N * w j⌋, i, fun μ inside => ?_⟩
  have mean := abs_le.1 ((μ.abs_ex_le _).trans (μ.ex_le_const_support fun x hx => error x (inside x hx)))
  have shift := abs_le.1 (round (-(N * (α + β) / 2)))
  simp only [Law.ex_sub, Law.ex_sum, Law.ex_const_mul] at mean
  exact ⟨fun far => by linarith [mul_le_mul_of_nonneg_left far pos.le, mean.1, shift.1],
    fun near => by linarith [mul_le_mul_of_nonneg_left near pos.le, mean.2, shift.2]⟩

end StatisticalDifference
