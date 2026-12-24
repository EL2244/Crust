import OptimalRounds.Sparse.SlowBiases

/-! # Rules for approximate decompositions -/

noncomputable section
namespace OptimalRounds.Sparse.Decomposes
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] {good good' : E → Prop} {A A' ε ε' : ℝ} {v v' : E}

theorem single (h : good v) : Decomposes good ‖v‖ 0 v := ⟨[v], by simpa, by simp, by simp⟩

theorem remainder : Decomposes good 0 ‖v‖ v := ⟨[], by simp, by simp, by simp⟩

theorem weaken (h : Decomposes good A ε v) (hA : A ≤ A') (hε : ε ≤ ε') : Decomposes good A' ε' v :=
  h.imp fun _ ⟨all, total, near⟩ => ⟨all, total.trans hA, near.trans hε⟩

theorem imp_good (h : Decomposes good A ε v) (imp : ∀ u, good u → good' u) : Decomposes good' A ε v :=
  h.imp fun _ ⟨all, bounds⟩ => ⟨fun u hu => imp u (all u hu), bounds⟩

theorem add (h : Decomposes good A ε v) (h' : Decomposes good A' ε' v') :
    Decomposes good (A + A') (ε + ε') (v + v') := by
  obtain ⟨terms, all, total, near⟩ := h
  obtain ⟨terms', all', total', near'⟩ := h'
  refine ⟨terms ++ terms', List.forall_mem_append.2 ⟨all, all'⟩, by simpa using add_le_add total total', ?_⟩
  rw [List.sum_append, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add near near')

theorem of_near (h : Decomposes good A ε v') (near : ‖v - v'‖ ≤ ε') : Decomposes good A (ε' + ε) v := by
  simpa using ((remainder (good := good) (v := v - v')).weaken le_rfl near).add h

/-- A contraction takes a decomposition to a decomposition. -/
theorem map_contraction [Module ℝ E] (h : Decomposes good A ε v) (L : E →ₗ[ℝ] E) (short : ∀ u, ‖L u‖ ≤ ‖u‖)
    (keeps : ∀ u, good u → good' (L u)) : Decomposes good' A ε (L v) := by
  obtain ⟨terms, all, total, rest⟩ := h
  refine ⟨terms.map L, List.forall_mem_map.2 fun u hu => keeps u (all u hu), le_trans ?_ total, ?_⟩
  · rw [List.map_map]
    exact List.sum_le_sum fun u _ => short u
  · rw [← map_list_sum, ← map_sub]
    exact (short _).trans rest

theorem isometry [Module ℝ E] (h : Decomposes good A ε v) (T : E →ₗ[ℝ] E) (norm : ∀ u, ‖T u‖ = ‖u‖)
    (imp : ∀ u, good u → good' (T u)) : Decomposes good' A ε (T v) :=
  h.map_contraction T (fun u => (norm u).le) imp

variable [InnerProductSpace ℝ E] {c η : ℝ} {g : E}

/-- A vector that is nearly orthogonal to the good vectors is nearly orthogonal to sums of them. -/
theorem inner_right_le (h : Decomposes good A ε v) (hc : 0 ≤ c) (each : ∀ u, good u → ⟪u, g⟫ ≤ c * ‖u‖) :
    ⟪v, g⟫ ≤ c * A + ε * ‖g‖ := by
  obtain ⟨terms, all, total, rest⟩ := h
  have main : ⟪terms.sum, g⟫ ≤ c * (terms.map (‖·‖)).sum := by
    rw [← List.sum_map_mul_left]
    exact (map_list_sum ((innerₗ E).flip g) terms).trans_le (List.sum_le_sum fun u hu => each u (all u hu))
  have error := (real_inner_le_norm (v - terms.sum) g).trans (mul_le_mul_of_nonneg_right rest (norm_nonneg g))
  rw [inner_sub_left] at error
  linarith [mul_le_mul_of_nonneg_left total hc]

/-- A contraction that is small between good vectors is small between sums of them. -/
theorem inner_contraction_le (h : Decomposes good A ε v) (h' : Decomposes good A' ε' v') (L : E →ₗ[ℝ] E)
    (short : ∀ u, ‖L u‖ ≤ ‖u‖) (hη : 0 ≤ η) (pairs : ∀ u u', good u → good u' → ⟪u', L u⟫ ≤ η * ‖u'‖ * ‖u‖) :
    ⟪v', L v⟫ ≤ η * A' * A + ε' * ‖v‖ + (‖v'‖ + ε') * ε := by
  obtain ⟨terms, all, total, rest⟩ := h
  obtain ⟨terms', all', total', rest'⟩ := h'
  have additive (φ : E →ₗ[ℝ] ℝ) (c : ℝ) (l : List E) (each : ∀ u ∈ l, φ u ≤ c * ‖u‖) :
      φ l.sum ≤ c * (l.map (‖·‖)).sum := by
    rw [map_list_sum, ← List.sum_map_mul_left]
    exact List.sum_le_sum each
  have nonneg (l : List E) : 0 ≤ (l.map (‖·‖)).sum := List.sum_nonneg (List.forall_mem_map.2 fun u _ => norm_nonneg u)
  have main : ⟪terms'.sum, L terms.sum⟫ ≤ η * (terms'.map (‖·‖)).sum * (terms.map (‖·‖)).sum := by
    refine additive (innerₗ E terms'.sum ∘ₗ L) _ _ fun u hu => ?_
    rw [mul_right_comm]
    exact additive ((innerₗ E).flip (L u)) _ _ fun u' hu' =>
      (pairs u u' (all u hu) (all' u' hu')).trans_eq (mul_right_comm _ _ _)
  have main := main.trans (mul_le_mul (mul_le_mul_of_nonneg_left total' hη) total (nonneg _)
    (mul_nonneg hη ((nonneg _).trans total')))
  have left : ⟪v' - terms'.sum, L v⟫ ≤ ε' * ‖v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul rest' (short v) (norm_nonneg _) ((norm_nonneg _).trans rest'))
  have length : ‖terms'.sum‖ ≤ ‖v'‖ + ε' := by linarith [norm_sub_norm_le terms'.sum v', norm_sub_rev v' terms'.sum]
  have right : ⟪terms'.sum, L (v - terms.sum)⟫ ≤ (‖v'‖ + ε') * ε := (real_inner_le_norm _ _).trans
    (mul_le_mul length ((short _).trans rest) (norm_nonneg _) ((norm_nonneg _).trans length))
  rw [inner_sub_left] at left
  rw [map_sub, inner_sub_right] at right
  linarith

end OptimalRounds.Sparse.Decomposes
