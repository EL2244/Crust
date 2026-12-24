import Froberg.GrowthOfQuotients.AdmissibleModules
/-!
# Admissible maps (Definition 9.1)

The second kind of object is a map ψ : X → A of degree one, from a module with one more variable to an admissible
module. Its image is a collection of additional linear relations, and its defect κ(ψ) is the normalized dimension that
these relations and the powers leave in degree D.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]

/-- An admissible map ψ : X → A, whose source is free over F[x, yᵢ] for the given index `i`. The transpose of ψ goes
from A to X, and both modules lie in the same ambient space. -/
structure AdmissibleMap (F : Type u) [Field F] (n : ℕ) (Λ : Type) (i : Λ) : Type (u + 1) where
  A : Admissible F n Λ
  X : ℕ → Submodule F A.M
  ψ : End F A.M
  finDim : ∀ s, FiniteDimensional F (X s)
  lowers : ∀ f ∈ A.maps, LowersDegree X f
  commute : ∀ f ∈ A.maps, Commute ψ f
  zero : ∀ m ∈ A.G 0, ψ m = 0
  succ : ∀ s, ∀ m ∈ A.G (s + 1), ψ m ∈ X s
  /-- X is generated in degree zero under the `x j` and `y i`. With the next condition, it is free. -/
  generated : ∀ s, ∀ m ∈ X (s + 1), (∀ j, A.x j m = 0) → A.y i m = 0 → m = 0
  le_dim : ∀ s, dim (X s) + dim (X 0) * n.multichoose (s + 1) ≤ dim (X (s + 1))

variable {n : ℕ} {Λ : Type} {i : Λ}

namespace AdmissibleMap
variable (P : AdmissibleMap F n Λ i)

/-- The ratio ε: the number of additional relations for each generator of A. -/
noncomputable def ratio : ℝ := dim (P.X 0) / P.A.rank

/-- The dimension that is left of A in degree `D`, modulo the powers and the image of ψ. -/
noncomputable def cokerDim (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : ℝ := dim (P.A.quotient S d D ⊓ LinearMap.ker P.ψ)

/-- The defect κ(ψ) of the map. -/
noncomputable def kappa (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : ℝ := P.cokerDim S d D / P.A.rank

theorem ratio_nonneg : 0 ≤ P.ratio := div_nonneg (dim_nonneg _) P.A.rank_pos.le

/-- The module C = X / yᵢ X in degree `D`, modulo the powers with indices in `S`. -/
def C (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : Submodule F P.A.M :=
  moduloPowers (P.X D ⊓ LinearMap.ker (P.A.y i)) S P.A.y d

instance (s : ℕ) : FiniteDimensional F (P.X s) := P.finDim s

instance (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : FiniteDimensional F (P.C S d D) := by rw [C]; infer_instance

/-- Modulo yᵢ, the source loses its extra variable. -/
theorem isGenerated_C : IsGenerated (fun s => P.X s ⊓ LinearMap.ker (P.A.y i)) P.A.x where
  finDim _ := inferInstance
  lowers j :=
    have ⟨zero, succ⟩ := P.lowers _ (P.A.x_mem j)
    ⟨fun m hm => zero m hm.1, fun s m hm => ⟨succ s m hm.1, LinearMap.mem_ker.2 <| by
      rw [(P.A.commuting.commute _ (P.A.y_mem i) _ (P.A.x_mem j)).apply_comm, LinearMap.mem_ker.1 hm.2, map_zero]⟩⟩
  commute := P.A.free.isGenerated.commute
  generated s m hm hx := P.generated s m hm.1 hx hm.2

theorem rank_C : dim (P.X 0 ⊓ LinearMap.ker (P.A.y i)) = dim (P.X 0) :=
  congrArg dim (inf_eq_left.2 (P.lowers _ (P.A.y_mem i)).1)

end AdmissibleMap

end Froberg.Dual
