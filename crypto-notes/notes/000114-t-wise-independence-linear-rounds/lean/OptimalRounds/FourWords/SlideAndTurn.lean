import AESIndependence.Angles.Cosine
import OptimalRounds.General.Conjugates

/-!
# Slide and turn (Section 3.2)

A random step `X` slides a point along a line in a plane `N`. A second step turns the line to any one of `q` slopes. Any
two of these lines span the plane, so a slide along one and then along another is uniform on the plane.

In a representation this says that, once the vectors fixed by the plane are set aside, the averages over the `q` lines
have pairwise orthogonal ranges. A vector that the turns fix has the same share in each range, and so at most `1 / q` of
its squared length in any one. This is the bound `1 / √q` on the cosine between the two steps, and it does not depend on
the number of inputs.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence Finset
open Subgroup (normalizer)
open scoped RealInnerProductSpace

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X X' Y N N' U : Subgroup G}

/-! ## Commuting subgroups -/

/-- Every element of `X` commutes with every element of `Y`. -/
abbrev Commuting (X Y : Subgroup G) : Prop := X ≤ Subgroup.centralizer Y

theorem Commuting.symm (h : Commuting X Y) : Commuting Y X := Subgroup.le_centralizer_iff.1 h

theorem Commuting.mono (h : Commuting N N') (hX : X ≤ N) (hY : Y ≤ N') : Commuting X Y :=
  hX.trans (Commuting.symm (hY.trans h.symm))

theorem Commuting.normalizes (h : Commuting X Y) : X ≤ normalizer Y :=
  le_trans h (Subgroup.centralizer_le_normalizer _)

/-! ## Cosines in terms of lengths -/

variable [Finite G] {ρ : OrthRep G E} {f : E} {e : ℝ}

theorem avg_eq_zero_of_le (h : ρ.avg X f = 0) (le : X ≤ Y) : ρ.avg Y f = 0 := by
  rw [← ρ.avg_avg_of_ge le, h, map_zero]

/-- The average over a group that normalises `N` keeps a vector fixed by `N`. -/
theorem fixed_avg_of_normalizes (hf : ρ.Fixed N f) (h : X ≤ normalizer N) : ρ.Fixed N (ρ.avg X f) := by
  rw [← ρ.avg_eq_self_iff, ρ.avg_comm h, hf.avg_eq]

theorem cosLE_of_norm_avg_le (he : 0 ≤ e)
    (h : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E) (f : E),
      ρ.Fixed Y f → ρ.avg (X ⊔ Y) f = 0 → ‖ρ.avg X f‖ ≤ e * ‖f‖) : CosLE (Y ⊔ X) Y X e where
  left_le := le_sup_left
  right_le := le_sup_right
  nonneg := he
  inner_le ρ f g hf hg zero := by
    rw [← hg.inner_avg, ← mul_assoc]
    exact (real_inner_le_norm _ _).trans (by gcongr; exact h ρ f hf (by rwa [sup_comm]))

/-! ## Lines in a plane -/

variable {F : Type} {turn : F → G}

/-- The line `X`, turned to any two different slopes, spans the plane `N`. -/
def Spans (turn : F → G) (X N : Subgroup G) : Prop := ∀ c c', c ≠ c' → after (turn c) X ⊔ after (turn c') X = N

omit [Finite G] in
theorem Spans.sup (h : Spans turn X N) (h' : Spans turn X' N') : Spans turn (X ⊔ X') (N ⊔ N') := fun c c' ne => by
  rw [after_sup, after_sup, sup_sup_sup_comm, h c c' ne, h' c c' ne]

variable [Nontrivial F]

omit [Finite G] in
theorem Spans.line_le (h : Spans turn X N) (c : F) : after (turn c) X ≤ N := by
  obtain ⟨c', ne⟩ := exists_ne c
  exact le_sup_right.trans (h c' c ne).le

variable [Fintype F]

/-- **Slide and turn.** A vector that is fixed by the turns, and averages to zero over the plane, loses all but `1 / √q`
of its length in a slide. -/
theorem Spans.norm_avg_le (h : Spans turn X N) (abelian : Commuting N N) (turned : ∀ c, ρ (turn c) f = f)
    (zero : ρ.avg N f = 0) : ‖ρ.avg X f‖ ≤ (√(Fintype.card F : ℝ))⁻¹ * ‖f‖ := by
  let slide (c : F) := ρ.avg (after (turn c) X) f
  have same_length (c : F) : ‖slide c‖ = ‖ρ.avg X f‖ := by rw [← ρ.norm_map (turn c), ρ.map_avg_after, turned]
  have orthogonal (c c' : F) (ne : c ≠ c') : ⟪slide c, slide c'⟫ = 0 := by
    rw [(ρ.isProjection _).isSymmetric, ← ρ.avg_sup (abelian.mono (h.line_le c') (h.line_le c)).normalizes,
      h c c' ne, zero, inner_zero_right]
  have bessel : Fintype.card F * ‖ρ.avg X f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have with_f (c : F) : ⟪f, slide c⟫ = ‖ρ.avg X f‖ ^ 2 := by rw [← same_length c, (ρ.isProjection _).inner_self]
    have with_sum (c : F) : ⟪∑ c', slide c', slide c⟫ = ‖ρ.avg X f‖ ^ 2 := by
      rw [sum_inner, Fintype.sum_eq_single c (orthogonal · c), real_inner_self_eq_norm_sq, same_length]
    have := sq_nonneg ‖f - ∑ c, slide c‖
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ c, slide c), inner_sum, inner_sum] at this
    simp only [with_f, with_sum, sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  have q_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 q_pos)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg f) (by rwa [mul_pow, Real.sq_sqrt q_pos.le])

omit [Finite G] [Fintype F] in
/-- The turns keep the plane in place. -/
theorem Spans.normalizes (h : Spans turn X N) (turns : ∀ g, g ∈ Y ↔ ∃ c, turn c = g) : Y ≤ normalizer N := by
  refine le_normalizer_of_after fun y hy => ?_
  have turned_line (c : F) : after y (after (turn c) X) ≤ N := by
    obtain ⟨c', hc'⟩ := (turns _).1 (Y.mul_mem ((turns _).2 ⟨c, rfl⟩) hy)
    exact fun x hx => h.line_le c' (by simpa [mem_after, hc', mul_assoc] using hx)
  obtain ⟨c, c', ne⟩ := exists_pair_ne F
  conv_lhs => rw [← h c c' ne, after_sup]
  exact sup_le (turned_line c) (turned_line c')

/-- **Equation (3.1).** The cosine between the turns and the slides is at most `1 / √q`. -/
theorem Spans.cosLE (h : Spans turn X N) (abelian : Commuting N N) (turns : ∀ g, g ∈ Y ↔ ∃ c, turn c = g) :
    CosLE (Y ⊔ X) Y X (√(Fintype.card F : ℝ))⁻¹ := by
  refine cosLE_of_norm_avg_le (by positivity) fun ρ f hf zero => ?_
  obtain ⟨c, hc⟩ := (turns 1).1 Y.one_mem
  have in_plane : X ≤ N := fun x hx => h.line_le c (by simpa [mem_after, hc])
  refine h.norm_avg_le abelian (fun c => hf _ ((turns _).2 ⟨c, rfl⟩)) ?_
  rw [← hf.avg_eq, ← ρ.avg_sup (h.normalizes turns)]
  exact avg_eq_zero_of_le zero (sup_le_sup_right in_plane Y)

end OptimalRounds.FourWords
