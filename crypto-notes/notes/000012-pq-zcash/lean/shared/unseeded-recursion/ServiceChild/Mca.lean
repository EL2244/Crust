import HiddenChildCommitment.CubeRootRowCount
import ServiceChild.ServiceShapes
import HiddenChildCommitment.ProvedMca
namespace TowerProofs.AgreeCount
theorem hcs : cert [u1, s2] u0 := by simp only [cert, Sh.q, Sh.j, Sh.nx]; decide +kernel
theorem mca_hcs : ∀ u ∈ [u0, u1, s2], MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B := by
  have i : ∀ n ≤ 2 ^ 32, Function.Injective fun x : Fin n => ptE x := fun n l x y e => Fin.ext (om_inj cantor 32 le_rfl _ (by omega) _ (by omega) e)
  simp only [List.forall_mem_cons]
  exact rung(⟨mca_of 7 50 273 (i _ (by decide)) (by decide +kernel), mca_hcChild s1 (by simp), mca_hcChild so (by simp), nofun⟩, ⟨mca_cube (i _ (by decide)) (by decide) (by decide +kernel), mca_cube (i _ (by decide)) (by decide) (by decide +kernel), mca_cube (i _ (by decide)) (by decide) (by decide +kernel), nofun⟩)
#print axioms mca_hcs
end TowerProofs.AgreeCount
