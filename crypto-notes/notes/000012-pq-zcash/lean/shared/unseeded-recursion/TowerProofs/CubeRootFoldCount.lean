import TowerProofs.ChildCommitOnValues
import TowerProofs.CubeRootAgreement
/-! The cube-root count (Cube.rs_cube) in the form the folds use. -/
open Finset Polynomial Classical
/-- n points, degree D, agreement A: at most E bad coins -/
def Cube.Cert (n D A E : ℕ) : Prop := (n + 1) * n ^ 3 + (E + 1) * (D * n ^ 2) < (E + 1) * A ^ 3
instance (n D A E) : Decidable (Cube.Cert n D A E) := Nat.decLt ..
namespace TowerProofs.HiddenFolds
theorem mca_cube {K : Type} [Field K] [Fintype K] {pt : ℕ → K} {n k a B} (i : Function.Injective fun x : Fin n => pt x) (k0 : 0 < k) (h : Cube.Cert n (k - 1) a B) : MCA pt n k a B := fun N u v => by
  have d : ∀ p : K[X], p.degree < k ↔ p.natDegree ≤ k - 1 := fun p => by
    by_cases z : p = 0; simp [z]; rw [← natDegree_lt_iff_degree_lt z]; omega
  refine Cube.rs_cube (I := Fin N) i (Fintype.card_fin n) h (fun x ρ => u x ρ) (fun x ρ => v x ρ) _ fun z y => ?_
  obtain ⟨I, l, x, y⟩ := (mem_filter.1 y).2
  choose p x w using fun ρ : Fin N => x ρ ρ.2
  refine ⟨fun j ρ => (p ρ).eval (pt j), fun ρ => ⟨p ρ, (d _).1 (x ρ), fun _ => rfl⟩, I, l, fun j o => funext fun ρ => w ρ j o, fun ⟨f, a, g, b, t⟩ => y fun ρ o => ?_⟩
  obtain ⟨r, r1, r2⟩ := a ⟨ρ, o⟩; obtain ⟨s, s1, s2⟩ := b ⟨ρ, o⟩
  exact ⟨r, s, (d r).2 r1, (d s).2 s1, fun j m => ⟨(r2 j).symm.trans (congrFun (t j m).1 _), (s2 j).symm.trans (congrFun (t j m).2 _)⟩⟩
#print axioms mca_cube
end TowerProofs.HiddenFolds
