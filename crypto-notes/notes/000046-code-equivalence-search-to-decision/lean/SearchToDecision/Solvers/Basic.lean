import SearchToDecision.Solvers.Finds
import SearchToDecision.Circuits.Samples
import SearchToDecision.Circuits.Matrices

/-!
# Weakening a solver, and renaming its rows and columns
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

variable {F ρ ρ' ι ι' : Type} [Field F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] [Fintype ρ'] [DecidableEq ρ']
  [Fintype ι'] [DecidableEq ι'] {κ : Matrix ρ ι F × Matrix ρ ι F → Law (ι → ι → Bool)} {s s' p p' μ μ' : ℝ} {Y : Matrix ρ ι F}

theorem WorksOn.mono (works : WorksOn κ p Y) (le : p' ≤ p) : WorksOn κ p' Y := fun g S S' hS hS' => le.trans (works g S S' hS hS')

/-- Whether a procedure works depends only on the code. -/
theorem worksOn_unit_mul {U : Matrix ρ ρ F} (hU : IsUnit U) : WorksOn κ p (U * Y) ↔ WorksOn κ p Y := by
  have forward {U : Matrix ρ ρ F} {Y : Matrix ρ ι F} (hU : IsUnit U) (works : WorksOn κ p Y) : WorksOn κ p (U * Y) :=
    fun g S S' hS hS' => by simpa only [Matrix.mul_assoc] using works g _ _ (hS.mul hU) (hS'.mul hU)
  refine ⟨fun works => ?_, forward hU⟩
  obtain ⟨U, rfl⟩ := hU
  simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using forward U⁻¹.isUnit works

namespace Machine.Finds
variable [Fintype F] [Bits F] {M : Machine F}

theorem mono (finds : M.Finds ρ ι s p μ) (cost : s ≤ s') (chance : p' ≤ p) (share : μ' ≤ μ) : M.Finds ρ ι s' p' μ' := by
  obtain ⟨κ, hκ, works⟩ := finds
  exact ⟨κ, hκ.mono cost, share.trans (works.trans (Law.pr_mono _ fun _ works => works.mono chance))⟩

/-- Only the numbers of rows and columns matter. -/
theorem reindex (finds : M.Finds ρ ι s p μ) (rows : card ρ = card ρ') (columns : card ι = card ι') : M.Finds ρ' ι' s p μ := by
  obtain ⟨κ, hκ, share⟩ := finds
  obtain ⟨r⟩ := Fintype.card_eq.1 rows
  obtain ⟨c⟩ := Fintype.card_eq.1 columns
  let rename (b : ι → ι → Bool) (i j : ι') : Bool := b (c.symm i) (c.symm j)
  have input : M.Computes (fun x : Matrix ρ' ι' F × Matrix ρ' ι' F => (x.1.submatrix r c, x.2.submatrix r c)) (0 + 0) :=
    (Computes.id.fst.submatrix r c).pair (Computes.id.snd.submatrix r c)
  have output : IsProj rename := by fun_prop
  have renamed := (hκ.comp input).map (fun _ => rename) (Computes.id.snd.then_wiring output)
  refine ⟨_, renamed.mono (by linarith), share.trans ?_⟩
  rw [← pr_unif_equiv (Matrix.reindex r c).symm]
  refine Law.pr_mono _ fun Y (works : WorksOn κ p (Y.submatrix r c)) g S S' hS hS' => ?_
  let g' : MonomialMap F ι := ⟨c.symm.permCongr g.perm, fun j => g.scalar (c j)⟩
  have moved (Z : Matrix ρ' ι' F) : Z.submatrix r c * g'.matrix = (Z * g.matrix).submatrix r c := by
    ext i j
    simp [g']
  have found := works g' _ _ ((isUnit_submatrix_equiv r r).2 hS) ((isUnit_submatrix_equiv r r).2 hS')
  rw [submatrix_mul_equiv, submatrix_mul_equiv, moved] at found
  refine found.trans (Law.pr_mono _ (E' := fun b => rename b = table g.perm) ?_)
  rintro _ rfl
  ext i j
  simp [rename, table, g']

end Machine.Finds

end SearchToDecision
