import AnyHardCode.Basic.Circuits
import AnyHardCode.Basic.Masking
import AnyHardCode.Basic.Subspaces.Definitions
import AnyHardCode.Codes.Masks

/-! # False symmetries

Only one situation can stop a solver that has exponential time (Section 12.2): many small sets of columns, the domains,
look interchangeable although they are not. -/

noncomputable section
namespace AnyHardCode
open Complexity Finset

variable {F : Type} [Field F] [Fintype F] [Coded F] {n : ℕ}

/-- As far as circuits of size `S` can tell, with a gap above `γ`, some symmetry of `x` sends the same points to the
columns `Z` as `g` does. -/
def LooksSymmetric (x : Code F n) (S : ℕ) (γ : ℝ) (Z : Finset (Fin n)) (g : Mask F n) : Prop :=
  Alike S γ (masked (Mask.on (F := F) Zᶜ) x) (masked (Mask.on (F := F) Zᶜ) (g • x))

/-- `g` takes the point `u` to the point `v`, and the columns of its domain to those of the domain of `v`. -/
def Moves (domain : Point F n → Finset (Fin n)) (g : Mask F n) (u v : Point F n) : Prop :=
  g • u = v ∧ ∀ i, g.perm i ∈ domain v ↔ i ∈ domain u

/-- A pointed family (Definition 16.1) whose domains look interchangeable on any `d` columns, although they are not. -/
structure FalseSymmetry (x : Code F n) (ℓ d S : ℕ) (γ : ℝ) : Type where
  /-- The chosen points, one in each domain. -/
  points : Finset (Point F n)
  /-- The columns that must move when a chosen point moves. -/
  domain : Point F n → Finset (Fin n)
  many : n < ℓ * #points
  mem_domain : ∀ u ∈ points, u.1 ∈ domain u
  small : ∀ u ∈ points, #(domain u) < ℓ
  disjoint : ∀ u ∈ points, ∀ v ∈ points, u ≠ v → Disjoint (domain u) (domain v)
  /-- Any three domains seem to be cycled by a symmetry. -/
  cycle : ∀ u ∈ points, ∀ v ∈ points, ∀ w ∈ points, u ≠ v → v ≠ w → w ≠ u → ∀ Z : Finset (Fin n), #Z ≤ d →
    ∃ g ∈ Mask.on (domain u ∪ domain v ∪ domain w),
      Moves domain g u v ∧ Moves domain g v w ∧ Moves domain g w u ∧ LooksSymmetric x S γ Z g
  /-- But no symmetry on three domains takes one chosen point to another. -/
  rigid : ∀ u ∈ points, ∀ v ∈ points, ∀ w ∈ points, u ≠ v → v ≠ w → w ≠ u →
    ∀ g ∈ Mask.on (F := F) (domain u ∪ domain v ∪ domain w), g • x = x → g • u ≠ v

/-- A false symmetry also fools smaller circuits, with a larger gap. -/
def FalseSymmetry.mono {x : Code F n} {ℓ d S S' : ℕ} {γ γ' : ℝ} (φ : FalseSymmetry x ℓ d S γ) (hS : S' ≤ S) (hγ : γ ≤ γ') :
    FalseSymmetry x ℓ d S' γ' :=
  { φ with
    cycle := fun u hu v hv w hw uv vw wu Z small =>
      let ⟨g, support, first, second, third, looks⟩ := φ.cycle u hu v hv w hw uv vw wu Z small
      ⟨g, support, first, second, third, Alike.mono looks hS hγ⟩ }

end AnyHardCode
