import ConcreteGap.Cut.Field.Distance
import ConcreteGap.Cut.Transfer.Averages

/-!
# The weights of a moving average on the tree

On the tree, the weight that a moving average gives to a vertex depends only on its distance. These weights are the *profile*
of the polynomial. The moving average of independent Gaussians has the profile of the square as its covariance.
-/

noncomputable section
namespace ConcreteGap
open Polynomial Finset CubicGraph

/-- The adjacency operator of the tree, on functions of the distance. -/
def radialAdjacency : Module.End ℝ (ℕ → ℝ) where
  toFun := radialSum
  map_add' f g := by funext d; cases d <;> simp only [radialSum, Pi.add_apply] <;> ring
  map_smul' c f := by funext d; cases d <;> simp only [radialSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

/-- The weight that the moving average `p` gives to a vertex at each distance. -/
def profile (p : ℝ[X]) : ℕ → ℝ := aeval radialAdjacency p fun d => if d = 0 then 1 else 0

theorem average_profile (p q : ℝ[X]) (v w : TreeVertex) :
    tree.average p (fun u => profile q (treeDist u w)) v = profile (p * q) (treeDist v w) := by
  rw [profile.eq_1 (p * q), map_mul]
  exact congrFun (aeval_intertwine (LinearMap.funLeft ℝ ℝ (treeDist · w)) (A := radialAdjacency) (B := tree.adjacency)
    (fun r => funext fun v => sum_neighbors_treeDist r v w) p (profile q)) v

/-- `S` contains all that the moving average `p` reads at `v`. -/
def Supports (S : Finset TreeVertex) (p : ℝ[X]) (v : TreeVertex) : Prop :=
  ∀ f, tree.average p f v = ∑ w ∈ S, profile p (treeDist v w) * f w

theorem exists_supports (p : ℝ[X]) (v : TreeVertex) : ∃ S₀, ∀ S, S₀ ⊆ S → Supports S p v := by
  obtain ⟨S₀, zero⟩ := tree.exists_average_eq_zero p v
  refine ⟨S₀, fun S large f => ?_⟩
  have := zero (f - ∑ w ∈ S, f w • fun u => profile 1 (treeDist u w)) fun u hu => by
    simp [profile, treeDist_eq_zero, large hu]
  simp only [map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, average_profile, mul_one] at this
  exact (sub_eq_zero.1 this).trans (sum_congr rfl fun _ _ => mul_comm _ _)

theorem Supports.covariance {S : Finset TreeVertex} {p : ℝ[X]} {v : TreeVertex} (h : Supports S p v) (v' : TreeVertex) :
    ∑ w ∈ S, profile p (treeDist v w) * profile p (treeDist v' w) = profile (p * p) (treeDist v v') := by
  simp only [treeDist_comm v', ← h fun w => profile p (treeDist w v'), average_profile]

end ConcreteGap
