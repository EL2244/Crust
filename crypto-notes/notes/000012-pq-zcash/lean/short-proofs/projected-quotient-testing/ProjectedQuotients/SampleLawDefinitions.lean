import ProjectedQuotients.ClaimDefinitions
/-!
# Definitions for the sample laws
`AEval B M ξ` is the `B[X]`-module `M` on which `X` acts as multiplication by `ξ`.
-/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)

instance {B A M : Type} [Field B] [CommRing A] [Algebra B A] [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower B A M] [Finite M] (a : A) : Finite (AEval B M a) := inferInstanceAs (Finite M)

/-- `𝖤(d̄, t) = ((d̄ + t ∑|𝒜_l|)/ℓ)^ℓ / ∏|𝒜_l|`, with `a l = |𝒜_l|`. -/
noncomputable def Ecl {ℓ : ℕ} (a : Fin ℓ → ℕ) (db : ℕ) (t : ℝ) : ℝ :=
  ((db + t * ∑ l, (a l : ℝ)) / ℓ) ^ ℓ / ∏ l, (a l : ℝ)

/-- `∏_l (d̄/|𝒜_l| + t)`. -/
noncomputable def Epk {ℓ : ℕ} (a : Fin ℓ → ℕ) (db : ℕ) (t : ℝ) : ℝ := ∏ l, (db / (a l : ℝ) + t)

/-- `∏_(l<ℓ) ((d̄ + c l)/|𝒜| + t)`, with `a = |𝒜|`. -/
noncomputable def Eone (ℓ c a db : ℕ) (t : ℝ) : ℝ := ∏ l ∈ range ℓ, ((db + c * l : ℕ) / (a : ℝ) + t)

/-- `𝗌𝗉(j,ν)` of the general form of the main theorem, with `col = 𝖼(j-2, 0)`. -/
noncomputable def sp1 (Q ν : ℕ) (col : ℝ) : ℝ := (Q ^ (ν + 1) / (Q - 1)) ^ 2 * col

/-- `𝗌𝗉(j,ν)` with `𝗑 = max(ν, 3ν - j + κ + 1)` and `E = 𝖤'`. -/
noncomputable def spFine (Q ℓ κ j ν : ℕ) (E : ℝ) : ℝ :=
  (ℓ + 1) * (ν + 2) * (Q / (Q - 1)) ^ (ℓ + 2) * Q ^ max ν (3 * ν + κ + 1 - j) * E

variable {B K W : Type} [Field B] [Field K] [Algebra B K] [Fintype K] [Fintype W]

/-- Short samples: sets `𝒜_l` of generators of `K`, exponents `a_i < w'`, and scalars `λ_i` that are
`B`-independent among rows of equal exponent. -/
structure Short (B K W : Type) [Field B] [Field K] [Algebra B K] (ℓ w' : ℕ) where
  A : Fin ℓ → Finset K
  gen : ∀ l, ∀ ξ ∈ A l, IsGenerator B ξ
  ne : ∀ l, (A l).Nonempty
  a : W → ℕ
  lt : ∀ i, a i < w'
  lam : W → K
  ind : ∀ t, LinearIndependent B fun i : {i // a i = t} => lam i.1

variable {ℓ w' : ℕ} (𝒮 : Short B K W ℓ w')

/-- The coins `(ξ_l, α_l)`, independent and uniform. -/
abbrev Short.Coins : Type := ∀ l, 𝒮.A l × K

/-- `ℛ = K^ℓ` with `X` acting as `ξ_l` on factor `l`. -/
abbrev Short.Mod (o : 𝒮.Coins) : Type := AEval B (Fin ℓ → K) fun l => (o l).1.1

/-- `ψ_i = (λ_i α_l^(a_i))_l`. -/
noncomputable def Short.psi (o : 𝒮.Coins) (i : W) : 𝒮.Mod o :=
  AEval.of B (Fin ℓ → K) _ fun l => 𝒮.lam i * (o l).2 ^ 𝒮.a i

/-- Classes: no two `𝒜_l` hold conjugate elements. -/
def Short.Classes : Prop :=
  ∀ l l', l ≠ l' → ∀ ξ ∈ 𝒮.A l, ∀ ξ' ∈ 𝒮.A l', minpoly B ξ ≠ minpoly B ξ'

/-- Unpacked: distinct exponents. -/
def Short.Unpacked : Prop := Function.Injective 𝒮.a
end ProjQuotientTest
