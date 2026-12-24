import Toolkit.Background
import Toolkit.Statements.Reductions
/-!
# Section 3: problems and reductions

The problems, the programs and the relation `Reduces` are defined in `Toolkit/Definitions`. This file proves the remarks of
the section: what a reduction means for hardness, that reductions compose, and the facts about local rings.
-/
namespace Toolkit
open Law Matrix

/-- Answer the calls of each program by the solver's program. -/
theorem hardness_transfers : HardnessTransfers := by
  rintro B X Y X' Y' _ _ _ _ source target N k c T bound ε ⟨W, programs, advantage⟩ hard D solver
  exact advantage D ε fun i => hard (W i D) ((programs i).program solver)

/-- The same, for a reduction from several sources. -/
theorem ReducesFrom.hard {B : Operations} {X Y ι : Type} [Layout X] [Layout Y] {U : ι → Type} [∀ i, Layout (U i)]
    {sources : ∀ i, (U i → Law Bool) → ℝ} {target : (X → Law Y) → ℝ} {N c T : ℕ} {bound : (ι → ℝ) → ℝ} {ε : ι → ℝ}
    (reduces : ReducesFrom B sources target N c bound) (hard : ∀ i, Hard B (sources i) (T + c) (ε i)) :
    Hard B target T (bound ε) := by
  obtain ⟨which, W, programs, advantage⟩ := reduces
  exact fun D solver => advantage D ε fun j => hard _ _ (((programs j).program solver).le (by omega))

theorem reductions_compose : ReductionsCompose := by
  intro B X Y X' Y' X'' Y'' _ _ _ _ _ _ P P' P'' N k c N' k' c' f f' first second
  exact first.trans second

theorem local_rings : LocalRings := ⟨residue_field, fun _ _ => PrimePower.local⟩

/-- Over a local ring, the rows of a matrix with `n` columns span `R ^ n` exactly when some `n` of them form an invertible
matrix. Both conditions can be read off in the residue field. -/
theorem spans_iff_hasPivots {R : Type} [CommRing R] {ρ m n : ℕ} (res : LocalWithResidue R ρ) (v : Fin m → Fin n → R) :
    Submodule.span R (Set.range v) = ⊤ ↔ HasPivots (of v) := by
  have leftInverse : Submodule.span R (Set.range v) = ⊤ ↔ ∃ L : Matrix (Fin n) (Fin m) R, L * of v = 1 := by
    rw [← vecMul_surjective_iff_exists_left_inverse]
    exact range_vecMulLinear (of v) ▸ LinearMap.range_eq_top (f := (of v).vecMulLinear)
  rw [leftInverse]
  constructor
  · rintro ⟨L, inverse⟩
    obtain ⟨K, _, _, φ, -, -, units⟩ := res.exists_field
    have image : L.map φ * (of v).map φ = 1 := by rw [← Matrix.map_mul, inverse]; simp
    obtain ⟨rows, invertible⟩ := (hasPivots_iff_rank _).2 (rank_eq_card_width_iff_exists_left_inverse.2 ⟨_, image⟩)
    exact ⟨rows, units _ (by rw [φ.map_det]; exact invertible.ne_zero)⟩
  · rintro ⟨rows, invertible⟩
    refine ⟨((of v).submatrix rows id)⁻¹ * (1 : Matrix (Fin m) (Fin m) R).submatrix rows id, ?_⟩
    rw [Matrix.mul_assoc, ← submatrix_eq_one_mul, nonsing_inv_mul _ invertible]

/-- **Equation (3.1).** -/
theorem span_probability : SpanProbability := by
  intro R _ _ ρ n g res
  refine ⟨?_, max_le (two_sevenths_le_fullRank res.two_le n g) (le_fullRank res.two_le n g)⟩
  have count := pr_hasPivots (m := Fin (n + g)) (n := Fin n) (k := g) res (by simp)
  rw [Fintype.card_fin] at count
  exact (pr_congr _ (spans_iff_hasPivots res)).trans count

end Toolkit
