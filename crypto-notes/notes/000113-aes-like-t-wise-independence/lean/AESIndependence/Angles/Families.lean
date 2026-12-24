import AESIndependence.Angles.TwoProjections

/-!
# Several subgroups

If all pairs in a family of subgroups have small cosines, then a vector that is almost fixed by every member is almost
fixed by the group that they generate (Lemma 8.4(a), (b), after Kassabov).

A vector `g` that this group averages to zero is a sum of pieces `f - P_u f`, one for each member `u`. By Lemma 8.2(a)
the pieces hardly cancel, so they are not much longer than `g`. Since `g` is their sum, it must have a large inner
product with some of them, and is therefore far from fixed by those members.
-/

noncomputable section
namespace AESIndependence
open scoped RealInnerProductSpace

variable {G E ι : Type} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  {X : ι → Subgroup G} {e : ι → ι → ℝ} {g : E}

theorem OrthRep.exists_eq_sum_pieces (ρ : OrthRep G E) (h0 : ρ.avg (⨆ u, X u) g = 0) :
    ∃ f, g = ∑ u, (f - ρ.avg (X u) f) := by
  have := ρ.finite
  have mean (f : E) : ρ.avg (⨆ u, X u) (∑ u, (f - ρ.avg (X u) f)) = 0 := by
    simp only [map_sum, map_sub, ρ.avg_avg_of_ge (le_iSup X _), sub_self, Finset.sum_const_zero]
  -- The map `L` is injective, and so it is onto.
  let L : E →ₗ[ℝ] E := ρ.avg (⨆ u, X u) + ∑ u, (1 - ρ.avg (X u))
  have pieces (f : E) (h : ρ.avg (⨆ u, X u) (L f) = 0) :
      ρ.avg (⨆ u, X u) f = 0 ∧ L f = ∑ u, (f - ρ.avg (X u) f) := by
    have hL : L f = ρ.avg (⨆ u, X u) f + ∑ u, (f - ρ.avg (X u) f) := congrArg _ (LinearMap.sum_apply _ _ _)
    rw [hL, map_add, mean, add_zero, ρ.avg_idem] at h
    exact ⟨h, by rw [hL, h, zero_add]⟩
  have injective : Function.Injective L := (injective_iff_map_eq_zero L).2 fun f hf => by
    obtain ⟨zero, sum⟩ := pieces f (by rw [hf, map_zero])
    have total : ∑ u, ‖f - ρ.avg (X u) f‖ ^ 2 = 0 := by
      rw [← inner_zero_right (𝕜 := ℝ) f, ← hf, sum, inner_sum]
      exact Finset.sum_congr rfl fun u _ => ((ρ.isProjection (X u)).compl.inner_self f).symm
    have fixed : ρ.Fixed (⨆ u, X u) f := OrthRep.fixed_iSup.2 fun u => ρ.avg_eq_self_iff.1 <| Eq.symm <| by
      simpa [sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 total u (Finset.mem_univ u)
    rwa [fixed.avg_eq] at zero
  obtain ⟨f, rfl⟩ := LinearMap.surjective_of_injective injective g
  exact ⟨f, (pieces f h0).2⟩

/-- **Lemma 8.4(a)**, before any matrix is inverted. The `y u` are the lengths of the pieces. -/
theorem OrthRep.exists_lengths (ρ : OrthRep G E) (pairs : ∀ u v, u ≠ v → CosLE (X u ⊔ X v) (X u) (X v) (e u v))
    (diagonal : ∀ u, 0 ≤ e u u) (h0 : ρ.avg (⨆ u, X u) g = 0) :
    ∃ y : ι → ℝ, (∀ u, 0 ≤ y u) ∧ ∑ u, y u ^ 2 - ∑ u, ∑ v, e u v * (y u * y v) ≤ ‖g‖ ^ 2 ∧
      ‖g‖ ^ 2 ≤ ∑ u, y u * ‖g - ρ.avg (X u) g‖ := by
  classical
  obtain ⟨f, sum⟩ := ρ.exists_eq_sum_pieces h0
  have expand : ‖g‖ ^ 2 = ∑ u, ⟪f - ρ.avg (X u) f, g⟫ := by rw [← sum_inner, ← sum, real_inner_self_eq_norm_sq]
  refine ⟨fun u => ‖f - ρ.avg (X u) f‖, fun _ => norm_nonneg _, ?_, ?_⟩
  · rw [expand, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have term (v : ι) : (if u = v then ‖f - ρ.avg (X u) f‖ ^ 2 else 0) -
        e u v * (‖f - ρ.avg (X u) f‖ * ‖f - ρ.avg (X v) f‖) ≤ ⟪f - ρ.avg (X u) f, f - ρ.avg (X v) f⟫ := by
      split_ifs with h
      · rw [← h, real_inner_self_eq_norm_sq]
        exact sub_le_self _ (mul_nonneg (diagonal u) (mul_self_nonneg _))
      · simpa only [zero_sub] using (pairs u v h).neg_le_inner ρ f
    have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => term v
    rwa [← inner_sum, ← sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ u)] at this
  · refine expand.trans_le (Finset.sum_le_sum fun u _ => le_trans ?_ (real_inner_le_norm _ _))
    rw [inner_sub_right _ g, real_inner_comm (ρ.avg (X u) g), (ρ.isProjection _).inner_sub, sub_zero]

/-- The Cauchy–Schwarz step that follows `OrthRep.exists_lengths`. -/
theorem mul_le_sum_sq {y d : ι → ℝ} {ς N : ℝ} (hN : 0 ≤ N) (short : ς * ∑ u, y u ^ 2 ≤ N) (large : N ≤ ∑ u, y u * d u) :
    ς * N ≤ ∑ u, d u ^ 2 := by
  rcases le_total ς 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hN).trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have : 2 * ς * ∑ u, y u * d u ≤ ∑ u, d u ^ 2 + ς ^ 2 * ∑ u, y u ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => by linarith [sq_nonneg (d u - ς * y u)]
  linarith [mul_le_mul_of_nonneg_left short h, mul_le_mul_of_nonneg_left large h]

/-- **Lemma 8.4(a)**, when the cosines between each member and the others add up to at most `d`. -/
theorem OrthRep.almost_fixed_of_row_sums (ρ : OrthRep G E) {d : ℝ}
    (pairs : ∀ u v, u ≠ v → CosLE (X u ⊔ X v) (X u) (X v) (e u v)) (diagonal : ∀ u, 0 ≤ e u u)
    (symm : ∀ u v, e u v = e v u) (rows : ∀ u, ∑ v, e u v ≤ d) (f : E) :
    (1 - d) * ‖f - ρ.avg (⨆ u, X u) f‖ ^ 2 ≤ ∑ u, ‖f - ρ.avg (X u) f‖ ^ 2 := by
  obtain ⟨y, -, short, large⟩ := ρ.exists_lengths pairs diagonal (ρ.avg_sub_avg _ f)
  simp only [map_sub, ρ.avg_avg_of_le (le_iSup X _), sub_sub_sub_cancel_right] at large
  refine mul_le_sum_sq (sq_nonneg _) ?_ large
  have nonneg (u v : ι) : 0 ≤ e u v := (eq_or_ne u v).elim (· ▸ diagonal u) fun h => (pairs u v h).nonneg
  have row : ∑ u, ∑ v, e u v * y u ^ 2 ≤ d * ∑ u, y u ^ 2 := by
    simp only [← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (rows u) (sq_nonneg _)
  have mean : 2 * ∑ u, ∑ v, e u v * (y u * y v) ≤ ∑ u, ∑ v, e u v * y u ^ 2 + ∑ u, ∑ v, e v u * y v ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    rw [symm v u]
    linarith [mul_nonneg (nonneg u v) (sq_nonneg (y u - y v))]
  rw [Finset.sum_comm (f := fun u v => e v u * y v ^ 2)] at mean
  linarith

/-- **Lemma 8.4(b)**, for three groups. -/
theorem CosLE.sup {X₁ X₂ Z : Subgroup G} {e₁ e₂ e : ℝ} (h₁ : CosLE (Z ⊔ X₁) Z X₁ e₁) (h₂ : CosLE (Z ⊔ X₂) Z X₂ e₂)
    (h : CosLE (X₁ ⊔ X₂) X₁ X₂ e) (he : e < 1) :
    CosLE (Z ⊔ (X₁ ⊔ X₂)) Z (X₁ ⊔ X₂) √((e₁ ^ 2 + e₂ ^ 2 + 2 * e₁ * e₂ * e) / (1 - e ^ 2)) := by
  obtain ⟨p₁, p₂, p⟩ := And.intro h₁.nonneg (And.intro h₂.nonneg h.nonneg)
  have gap : 0 < 1 - e ^ 2 := by nlinarith
  have hs := div_mul_cancel₀ (e₁ ^ 2 + e₂ ^ 2 + 2 * e₁ * e₂ * e) gap.ne'
  have s0 : 0 ≤ (e₁ ^ 2 + e₂ ^ 2 + 2 * e₁ * e₂ * e) / (1 - e ^ 2) := by positivity
  generalize (e₁ ^ 2 + e₂ ^ 2 + 2 * e₁ * e₂ * e) / (1 - e ^ 2) = s at hs s0 ⊢
  refine CosLE.symm <| .of_sq_norm_avg_le le_sup_right le_sup_left (Real.sqrt_nonneg s) fun ρ g fixed h0 => ?_
  have total : ⨆ u, ![Z, X₁, X₂] u = Z ⊔ (X₁ ⊔ X₂) :=
    eq_of_forall_ge_iff fun U => by simp [Fin.forall_fin_succ, and_assoc]
  obtain ⟨y, -, short, large⟩ := ρ.exists_lengths (X := ![Z, X₁, X₂]) (e := ![![0, e₁, e₂], ![e₁, 0, e], ![e₂, e, 0]])
    (g := g) (by simp [Fin.forall_fin_succ, h₁, h₂, h, h₁.swap, h₂.swap, h.swap]) (by simp [Fin.forall_fin_succ])
    (by rwa [total])
  simp [Fin.sum_univ_succ, (OrthRep.fixed_sup.1 fixed).1.avg_eq, (OrthRep.fixed_sup.1 fixed).2.avg_eq] at short large
  -- The Schur complement of the matrix of cosines is `1 - s`.
  have schur : 0 ≤ s * y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - 2 * (e₁ * y 0 * y 1 + e₂ * y 0 * y 2 + e * y 1 * y 2) := by
    refine le_of_mul_le_mul_left ?_ gap
    linarith [congrArg (· * y 0 ^ 2) hs, mul_nonneg gap.le (sq_nonneg (y 1 - e * y 2 - e₁ * y 0)),
      sq_nonneg ((1 - e ^ 2) * y 2 - (e₂ + e * e₁) * y 0)]
  have far := mul_le_sum_sq (ι := Unit) (y := fun _ => y 0) (d := fun _ => ‖g - ρ.avg Z g‖) (ς := 1 - s)
    (sq_nonneg ‖g‖) (by rw [Fintype.sum_unique]; linarith) (by rwa [Fintype.sum_unique])
  rw [Fintype.sum_unique, (ρ.isProjection Z).sq_norm_sub] at far
  rw [Real.sq_sqrt s0]
  linarith

end AESIndependence
