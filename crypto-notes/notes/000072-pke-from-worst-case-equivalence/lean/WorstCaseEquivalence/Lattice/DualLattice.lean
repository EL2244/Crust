import WorstCaseEquivalence.Lattice.Projection

/-!
# The dual lattice (Sections 7.2 and 8.1)

We work in `L*` and never with `L`. The points that we use are the integer combinations of the equations, divided by `q`. They
are written here as combinations of elements of `G`, before the projection onto the component. The lattice of *periods* is spanned
by their products with character values. This changes the stripes, but keeps those of an equivalence.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix Module

variable {n q : ℕ} [Fact q.Prime] (G : Subgroup (Perm (Fin n))) (E : Square ℚ n) (D₁ D₂ : LinearCode (𝔽 q) (Fin n))

/-- The sublattice of `L(D₁, D₂)*` that the equations span. -/
def dualLattice : Submodule ℤ (Square ℚ n) where
  carrier := {ξ | ∃ Y ∈ groupAlgebra ℤ G, castMatrix (𝔽 q) Y ∈ equations G D₁ D₂ ∧ (q : ℚ)⁻¹ • castMatrix ℚ Y = ξ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨Y, hY, h, eq⟩ ⟨Y', hY', h', eq'⟩ =>
    ⟨Y + Y', add_mem hY hY', by rw [map_add]; exact add_mem h h', by rw [map_add, smul_add, eq, eq']⟩
  smul_mem' := fun c _ ⟨Y, hY, h, eq⟩ =>
    ⟨c • Y, zsmul_mem hY c, by rw [map_zsmul]; exact zsmul_mem h c, by rw [map_zsmul, smul_comm, eq]⟩

/-- The dual lattice, multiplied by the values of the character. -/
def periodLattice : Submodule ℤ (Square ℚ n) :=
  Submodule.span ℤ {t | ∃ h ∈ G, ∃ ξ ∈ dualLattice G D₁ D₂, characterValue G E h * ξ = t}

variable {G E D₁ D₂} {g g' h : Perm (Fin n)} {ξ t : Square ℚ n}

theorem characterValue_mul_mem (hh : h ∈ G) (hξ : ξ ∈ dualLattice G D₁ D₂) : characterValue G E h * ξ ∈ periodLattice G E D₁ D₂ :=
  Submodule.subset_span ⟨h, hh, ξ, hξ, rfl⟩

theorem equations_moved {Y : Square (𝔽 q) n} (hg : g ∈ G) (hg' : g' ∈ G) (hY : Y ∈ equations G D₁ D₂) :
    permMatrix (𝔽 q) g * Y * permMatrix (𝔽 q) g'⁻¹ ∈ equations G (g • D₁) (g' • D₂) := by
  refine ⟨mul_mem (mul_mem (groupAlgebra.perm_mem hg) hY.1) (groupAlgebra.perm_mem (G.inv_mem hg')),
    fun x => ?_, fun x hx => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, mem_smul_code, permMatrix_mulVec g]
    simpa [Function.comp_def] using hY.2.1 (permMatrix (𝔽 q) g'⁻¹ *ᵥ x)
  · rw [← mulVec_mulVec, ← mulVec_mulVec, permMatrix_mulVec g'⁻¹, hY.2.2 (fun i => x (g'⁻¹⁻¹ i)) hx, mulVec_zero]

/-- **Equation (7.3).** Permuting the subspaces permutes the rows and the columns of the lattice. -/
theorem periodLattice_moved (hg : g ∈ G) (hg' : g' ∈ G) (ht : t ∈ periodLattice G E D₁ D₂) :
    permMatrix ℚ g * t * permMatrix ℚ g'⁻¹ ∈ periodLattice G E (g • D₁) (g' • D₂) := by
  induction ht using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => simpa only [mul_add, add_mul] using add_mem h h'
  | smul c _ _ h => simpa only [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c h
  | mem _ h =>
    obtain ⟨h, hh, _, ⟨Y, hY, equation, rfl⟩, rfl⟩ := h
    rw [← mul_assoc, (isCentral_characterValue hh).comm g hg, mul_assoc, mul_assoc]
    refine characterValue_mul_mem hh ⟨permMatrix ℤ g * Y * permMatrix ℤ g'⁻¹,
      mul_mem (mul_mem (groupAlgebra.perm_mem hg) hY) (groupAlgebra.perm_mem (G.inv_mem hg')), ?_, ?_⟩
    · simpa only [map_mul, castMatrix_permMatrix] using equations_moved hg hg' equation
    · simp only [map_mul, castMatrix_permMatrix, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]

/-- **An equivalence makes stripes.** If `g` maps `D₁` to `D₂`, then `E g` has an integer inner product with every period.
Times `q`, this number is an integer, and modulo `q` it is the trace of a matrix with square zero. -/
theorem IsComponent.trace_period_mem_integers (hE : IsComponent G E) (hq : n < q) (hg : g ∈ G) (maps : g • D₁ = D₂)
    (ht : t ∈ periodLattice G E D₁ D₂) : (E * permMatrix ℚ g * t).trace ∈ integers := by
  induction ht using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => simpa only [mul_add, trace_add] using add_mem h h'
  | smul c _ _ h => simpa only [Matrix.mul_smul, trace_smul] using zsmul_mem h c
  | mem _ h =>
    obtain ⟨h, hh, _, ⟨Y, hY, equation, rfl⟩, rfl⟩ := h
    obtain ⟨Z, hZ, square, eq⟩ : ∃ Z ∈ groupAlgebra ℤ G, castMatrix (𝔽 q) Z * castMatrix (𝔽 q) Z = 0 ∧
        E * permMatrix ℚ g * (characterValue G E h * castMatrix ℚ Y) = E * characterValue G E h * castMatrix ℚ Z := by
      have moved := equations_moved hg G.one_mem equation
      simp only [inv_one, permMatrix_one, mul_one, one_smul, maps] at moved
      refine ⟨_, mul_mem (groupAlgebra.perm_mem hg) hY, ?_, ?_⟩ <;> rw [map_mul, castMatrix_permMatrix]
      · exact ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, moved.2.2 _ (moved.2.1 _), zero_mulVec]
      · rw [mul_assoc, ← mul_assoc (permMatrix ℚ g), (isCentral_characterValue hh).comm g hg]
        simp only [mul_assoc]
    obtain ⟨z, hz⟩ := Subring.mem_bot.1 <| show (E * characterValue G E h * castMatrix ℚ Z).trace ∈ integers from
      groupAlgebra.induction hZ (fun x hx => castMatrix_permMatrix (R := ℚ) x ▸ hE.trace_characterValue_mem_integers hh hx)
        (fun _ _ h h' => by simpa only [map_add, mul_add, trace_add] using add_mem h h')
        fun c _ h => by simpa only [map_zsmul, Matrix.mul_smul, trace_smul] using zsmul_mem h c
    obtain ⟨u, central, reduction⟩ : ∃ u : Square (𝔽 q) n, IsCentral G u ∧ IsReduction (E * characterValue G E h) u :=
      ⟨_, (hE.isCentral_reduce hE.idem hq).mul ((isCentral_classAverage (groupAlgebra.perm_mem hh)).smul _),
        (hE.isReduction hE.idem hq).mul (.smul
          ((IsResidue.inv_natCast (charAbove_of_lt hq _ hE.rank_pos E.rank_le_width)).mul (.natCast _))
          (.classAverage hq (.perm h)))⟩
    have residue := (reduction.mul (.cast Z)).trace
    rw [← hz, trace_eq_zero_of_mul_self_eq_zero (X := u * _) (by
      rw [mul_assoc, ← mul_assoc _ u, central.commute (X := castMatrix (𝔽 q) Z) (groupAlgebra.map_mem _ hZ), mul_assoc, square]
      simp)] at residue
    obtain ⟨c, rfl⟩ := (CharP.intCast_eq_zero_iff (𝔽 q) q z).1 (by simpa using residue.2)
    rw [Matrix.mul_smul, Matrix.mul_smul, eq, trace_smul, ← hz]
    exact Subring.mem_bot.2 ⟨c, by simp [(Fact.out : q.Prime).ne_zero]⟩

end WorstCaseEquivalence
