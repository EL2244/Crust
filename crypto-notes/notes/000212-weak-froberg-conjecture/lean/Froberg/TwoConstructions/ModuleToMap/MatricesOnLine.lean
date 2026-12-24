import Froberg.Dual.Matrices
/-!
# Matrices that depend on t

The first construction starts from commuting matrices Yₗ(t) of degree at most g in t. What its map leaves in degree D
is the space Φ_c of those polynomials φ(t), with c coefficients, that all the powers Yₗ(t)^dₗ annihilate.

The transpose of t lowers the index of a coefficient. So we place the coefficients at the indices o, …, o + c - 1, where
o ≥ gD leaves room below them.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]

/-- A free module B with commuting matrices Yₗ(t) of linear forms, of degree at most `g` in t. The coefficient of
t^b in Yₗ(t) is `Y l b`. -/
structure MatricesOnLine (F : Type u) [Field F] (n : ℕ) (Λ : Type) (g : ℕ) : Type (u + 1) where
  M : Type u
  [addCommGroup : AddCommGroup M]
  [isModule : Module F M]
  G : ℕ → Submodule F M
  x : Fin n → End F M
  Y : Λ → Fin (g + 1) → End F M
  free : IsFree G x
  isLinearMatrix : ∀ l b, IsLinearMatrix G x (Y l b)
  commute : ∀ l l', l ≠ l' → ∀ b b', Commute (Y l b) (Y l' b')
  pos : 0 < dim (G 0)

attribute [instance] MatricesOnLine.addCommGroup MatricesOnLine.isModule

instance MatricesOnLine.finiteDimensional {n : ℕ} {Λ : Type} {g : ℕ} (L : MatricesOnLine F n Λ g) (s : ℕ) :
    FiniteDimensional F (L.G s) := L.free.isGenerated.finDim s

/-- X₀ generates X₁ under Yᵢ(t) and the maps xⱼ ⊗ (t^g - pⱼ), where Xₑ = Bₑ₊₁ ⊗ P_{g(e+1)-1}. -/
def MatricesOnLine.GeneratesSource {n : ℕ} {Λ : Type} {g : ℕ} (L : MatricesOnLine F n Λ g) (i : Λ)
    (p : Fin n → F) : Prop :=
  ∀ φ ∈ supportedOn (Finset.range (2 * g)) (L.G 2),
    (∀ j, ∀ a < g, L.x j (φ (a + g)) = p j • L.x j (φ a)) →
    (∀ a < g, ∑ b : Fin (g + 1), L.Y i b (φ (a + b.1)) = 0) → φ = 0

/-- The dimension of Φ_c, for the matrices ∑_b ω l b • t^b Y l b. The weights `ω` serve to rescale t, or to keep
only one coefficient of a matrix. -/
noncomputable def solutionDim {M : Type u} [AddCommGroup M] [Module F M] {Λ : Type} {g : ℕ} (T : Submodule F M)
    (Y : Λ → Fin (g + 1) → End F M) (o c : ℕ) (S : Finset Λ) (d : Λ → ℕ) (ω : Λ → Fin (g + 1) → F) : ℝ :=
  dim (moduloPowers (supportedOn (Finset.Ico o (o + c)) T) S
    (fun l => polyMap fun b => ω l b • Y l b) d)

/-- The weights for one line of the chain. Only Yᵢ varies, and each other matrix is replaced by its highest or its
lowest coefficient, as `π` says. -/
def onlyVaries (F : Type u) [Field F] {Λ : Type} [DecidableEq Λ] (g : ℕ) (i : Λ) (π : Λ → Bool) :
    Λ → Fin (g + 1) → F := fun l b =>
  if l = i then 1 else if π l then (if b = Fin.last g then 1 else 0) else (if b = 0 then 1 else 0)

end Froberg.Dual
