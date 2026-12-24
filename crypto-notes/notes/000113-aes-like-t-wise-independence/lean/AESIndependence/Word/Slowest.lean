import AESIndependence.Word.ManyInputs
import AESIndependence.Word.Orderings

/-!
# Nothing is slower than the cross-ratio

Key additions and scalings are even permutations, and inversion is odd. So multiplying a function by the sign turns the
upper bound `1 - 4 / q` into a lower bound, and together they bound the norm on what the scalings fix. On the rest,
Lemma 10.1(c) applies.
-/

noncomputable section
namespace AESIndependence.Word
open Equiv Finset
open scoped RealInnerProductSpace

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {f : EuclideanSpace ℝ (Perm F)}

/-- A key addition is the product of two conjugate ones. -/
theorem translations_even (hq : 4 ≤ Fintype.card F) : translations F ≤ alternatingGroup F := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨c, hc⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_units]; omega) (1 : Fˣ)
  have hc : (c : F) + 1 ≠ 0 := fun h => hc (Units.ext (CharTwo.add_eq_zero.1 h))
  have product : addKey u * scale c = addKey (u / (c + 1)) * scale c * addKey (u / (c + 1)) := by
    ext x; simp only [Perm.mul_apply, addKey_apply, scale_apply]; field_simp; ring
  simpa [Perm.mem_alternatingGroup, mul_right_comm _ (Perm.sign (scale c))] using congrArg Perm.sign product

theorem scalings_even : scalings F ≤ alternatingGroup F := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨d, rfl⟩ := mul_self_bijective.2 c
  simp [Perm.mem_alternatingGroup]

theorem sign_inversion (hq : 4 ≤ Fintype.card F) : Perm.sign (inversion F) = -1 := by
  have := congrArg Perm.sign (inversion_relation (1 : Fˣ))
  simpa [Perm.mem_alternatingGroup.1 (translations_even hq (addKey_mem _)), neg_eq_iff_eq_neg] using this.symm

theorem abs_inner_inversion_le (hq : 4 ≤ Fintype.card F) (hT : (onValues F).Fixed (translations F) f)
    (hD : (onValues F).Fixed (scalings F) f) (hU : (onValues F).avg (alternatingGroup F) f = 0) :
    |⟪f, onValues F (inversion F) f⟫| ≤ (1 - 4 / Fintype.card F) * ‖f‖ ^ 2 := by
  have orthogonal := (OrthRep.avg_eq_zero_iff _).1 hU
  let sign (σ : Perm F) : ℝ := (Perm.sign σ : ℤ)
  have even {g} (hg : g ∈ alternatingGroup F) (σ) : sign (g⁻¹ * σ) = sign σ := by
    simp [sign, Perm.mem_alternatingGroup.1 hg]
  have odd (σ) : sign (inversion F * σ) = -sign σ := by simp [sign, sign_inversion hq]
  have square (σ) : sign σ ^ 2 = 1 := by rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [sign, h]
  let f' : EuclideanSpace ℝ (Perm F) := .toLp 2 fun σ => f σ * sign σ
  have fixed {X} (hX : X ≤ alternatingGroup F) (h : (onValues F).Fixed X f) : (onValues F).Fixed X f' :=
    fun g hg => PiLp.ext fun σ => congrArg₂ (· * ·) (congrArg (· σ) (h g hg)) (even (hX hg) σ)
  have lower := inner_inversion_le (fixed (translations_even hq) hT) (fixed scalings_even hD)
    (by simpa [inner_eq_sum] using orthogonal (.toLp 2 sign) fun g hg => PiLp.ext (even hg))
  have length : ‖f'‖ ^ 2 = ‖f‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, f', mul_pow, square]
  have opposite : ⟪f', onValues F (inversion F) f'⟫ = -⟪f, onValues F (inversion F) f⟫ := by
    simp only [inner_eq_sum, ← sum_neg_distrib, OrthRep.onFunctions_apply, inversion_inv, smul_eq_mul, f', odd]
    exact sum_congr rfl fun σ _ => by linear_combination -(f σ * f (inversion F * σ)) * square σ
  rw [length, opposite] at lower
  exact abs_le.2 ⟨neg_le.1 lower,
    inner_inversion_le hT hD (by simpa [inner_eq_sum] using orthogonal (.toLp 2 fun _ => 1) fun _ _ => rfl)⟩

omit [DecidableEq F] [CharP F 2] in
/-- Inversion between two keys commutes with the average over the scalings. -/
theorem keyed_inversion_comm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep (Perm F) E)
    (f : E) : ρ.avg (scalings F) (ρ.keyed [inversion F] f) = ρ.keyed [inversion F] (ρ.avg (scalings F) f) := by
  simp only [ρ.keyed_single, ← ρ.avg_comm scalings_normalize, ρ.avg_map_comm inversion_normalizes]

/-- On what the scalings fix, inversion between two keys has norm at most `1 - 4 / q`. -/
theorem sq_norm_keyed_le_of_fixed (hq : 8 ≤ Fintype.card F) (hD : (onValues F).Fixed (scalings F) f)
    (hU : (onValues F).avg (alternatingGroup F) f = 0) :
    ‖(onValues F).keyed [inversion F] f‖ ^ 2 ≤ (1 - 4 / Fintype.card F) ^ 2 * ‖f‖ ^ 2 := by
  have positive : (0 : ℝ) < 1 - 4 / Fintype.card F := sub_pos.2 ((div_lt_one cast_card_pos).2 (mod_cast by omega))
  have before : (onValues F).Fixed (scalings F) ((onValues F).keyed [] f) := hD.avg scalings_normalize
  have after : (onValues F).Fixed (scalings F) ((onValues F).keyed [inversion F] f) :=
    (OrthRep.avg_eq_self_iff _).1 (by rw [keyed_inversion_comm, hD.avg_eq])
  -- Polarization, with the vectors before and after the inversion.
  have bound (r : ℝ) := abs_le.1 <| abs_inner_inversion_le (by omega)
    ((((onValues F).fixed_keyed [] f).smul r).add ((onValues F).fixed_keyed [inversion F] f))
    ((before.smul r).add after) (by simp [OrthRep.avg_alternating_keyed, hU])
  have cross : ⟪onValues F (inversion F) ((onValues F).keyed [] f), (onValues F).keyed [inversion F] f⟫ =
      ‖(onValues F).keyed [inversion F] f‖ ^ 2 := (OrthRep.isProjection _ _).inner_self _
  have short : ‖(onValues F).keyed [] f‖ ^ 2 ≤ ‖f‖ ^ 2 := (OrthRep.isProjection _ _).sq_norm_le f
  generalize (onValues F).keyed [inversion F] f = g at bound cross ⊢
  generalize (onValues F).keyed [] f = f₀ at bound cross short
  generalize (1 - 4 / Fintype.card F : ℝ) = c at bound positive ⊢
  have cross' : ⟪f₀, onValues F (inversion F) g⟫ = ‖g‖ ^ 2 := by rwa [OrthRep.inner_map_right]
  rw [real_inner_comm] at cross
  simp only [norm_add_sq_real, sq_norm_smul, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, cross, cross'] at bound
  refine le_trans (le_of_mul_le_mul_left ?_ positive) (mul_le_mul_of_nonneg_left short (sq_nonneg c))
  linarith [(bound c).2, (bound (-c)).1]

/-- The norm of inversion between two keys is the larger of its norms on the two parts. -/
theorem sq_norm_keyed_inversion_le (hq : 8 ≤ Fintype.card F) {c : ℝ} (slow : (1 - 4 / Fintype.card F) ^ 2 ≤ c)
    (fast : 1 + √((Fintype.card F - 1) * (1 + √(Fintype.card F : ℝ))) ≤ c * Fintype.card F)
    (hU : (onValues F).avg (alternatingGroup F) f = 0) : ‖(onValues F).keyed [inversion F] f‖ ^ 2 ≤ c * ‖f‖ ^ 2 := by
  have Δ := (onValues F).isProjection (scalings F)
  have first := sq_norm_keyed_le_of_fixed hq ((onValues F).fixed_avg (scalings F) f)
    (by rw [OrthRep.avg_avg_of_ge _ scalings_even, hU])
  have second := sq_norm_keyed_le_of_avg_eq_zero (onValues F) fast (f := f - (onValues F).avg (scalings F) f) (by simp)
  rw [Δ.sq_norm_sub] at second
  rw [Δ.sq_norm_map (keyed_inversion_comm _) f]
  linarith [mul_le_mul_of_nonneg_right slow (sq_nonneg ‖(onValues F).avg (scalings F) f‖)]

end AESIndependence.Word
