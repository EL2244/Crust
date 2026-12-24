import MappingClasses.Leaf.Axis
import MappingClasses.Curves.Orbits
import MappingClasses.Curves.Finite

/-!
# The returns on the axis cross no reducing curve

Let `g` fix no arc at the puncture. A lift of a curve with a finite orbit then crosses only finitely many iterates of an
arc, since otherwise a power of `g` would fix it, and with it the arc that goes around it. So it crosses neither the
attracting nor the repelling leaf, and no closest return of one to the other.
-/

noncomputable section

namespace MappingClasses.Leaf

open Equiv

variable {T : Triangulation} {p a : Cusp} {g u γ : Perm Cusp} {i j : ℤ}

/-- A lift of a curve with a finite orbit crosses only finitely many iterates of an arc. -/
theorem Fixes.finite_separates (hg : Fixes T p g) (free : ∀ z, z ≠ p → g z ≠ z) (hγ : T.HasFiniteOrbit g γ) (a : Cusp) :
    {i : ℤ | Separates γ p ((g ^ i) a)}.Finite := by
  obtain ⟨n, pos, δ, hδ, e⟩ := hγ.2
  have curve (i : ℤ) : T.IsCurve (shift g i γ) := (hγ.conj hg.isLift (.of_isLift (hg.zpow i).isLift g)).1
  -- The images of `γ` lie over `n` curves.
  have same (i : ℤ) : T.SameCurve (shift g (i % n) γ) (shift g i γ) := by
    have comm : Commute (δ⁻¹ * g ^ n) γ := by
      have : δ⁻¹ * (δ * γ * δ⁻¹) * g ^ n = δ⁻¹ * (g ^ n * γ * (g ^ n)⁻¹) * g ^ n := by rw [e]
      exact show _ = _ by simpa [mul_assoc] using this.symm
    refine ⟨_, hg.shift_mem
      (inv_mem ((hg.isLift.pow n).zpow_mul_inv_mem (f' := δ⁻¹ * g ^ n) (by simpa) (i / n))) (i % n), ?_⟩
    have split : g ^ i = g ^ (i % n) * (g ^ n) ^ (i / n) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
    conv_lhs => rw [← mul_inv_eq_of_eq_mul (comm.zpow_left (i / n)).eq]
    simp [shift, split, mul_assoc]
  -- So only finitely many of them cross the arc `a`. They are distinct, since no arc is fixed.
  refine Set.Finite.of_finite_image (f := fun i => shift g (-i) γ)
    (((Set.finite_Ico 0 (n : ℤ)).biUnion fun m _ => (curve m).isCurveSystem.finite_separates p a).subset ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    refine Set.mem_biUnion (x := -i % n) ?_ ⟨⟨_, rfl, .inl (same _)⟩, ?_⟩
    · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    · have := (separates_conj (hg.zpow (-i)).isLift.preservesOrder).2 hi
      rwa [(hg.zpow _).apply_eq, zpow_apply_zpow, neg_add_cancel, zpow_zero] at this
  · intro i _ j _ (e : shift g (-i) γ = shift g (-j) γ)
    by_contra ne
    exact free _ (hγ.1.apply_ne p)
      (hg.fixed_of_zpow_eq (i := -i) (j := -j) (by rw [← hg.shift_base, e, hg.shift_base]) (by omega))

/-- **A return on the axis crosses no curve with a finite orbit.** -/
theorem OnAxis.not_separates (hu : OnAxis T p g a i j u) (hg : Fixes T p g) (free : ∀ z, z ≠ p → g z ≠ z)
    (hγ : T.HasFiniteOrbit g γ) : ¬ Separates γ p (u p) := by
  have du := (hu i j le_rfl le_rfl).1.1
  -- The arc of `u` is made of a very late and a very early iterate, and `γ` crosses neither.
  obtain ⟨m, late, first : ¬ Separates ..⟩ := (Set.Ici_infinite i).exists_notMem_finite (hg.finite_separates free hγ a)
  obtain ⟨n, early, misses⟩ := (Set.Iic_infinite j).exists_notMem_finite
    (hg.finite_separates free (hγ.of_sameCurve hg.isLift ⟨u⁻¹, inv_mem du, rfl⟩) a)
  have second : ¬ Separates γ (u p) (u ((g ^ n) a)) := fun h =>
    misses (by simpa using (separates_conj (T.preservesOrder_of_mem (inv_mem du))).2 h)
  have linked := (hu m n late early).1.2
  have h₁ := fun a b c d => hγ.1.isHyperbolic.not_linked a b c d linked
  have h₂ := fun a b c d => hγ.1.isHyperbolic.not_linked a b c d linked.symm
  unfold Separates at first second ⊢
  clear * - first second h₁ h₂
  grind

end MappingClasses.Leaf
