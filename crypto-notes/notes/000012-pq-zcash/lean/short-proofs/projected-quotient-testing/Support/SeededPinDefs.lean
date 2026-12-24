import Support.DeepPinStructure
import Support.DeepPinCounting

/-! Definitions for the seeded deep pin.  κ = d = k-1.  J indexes the nodes. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr)

/-- mean over a uniform ω -/
noncomputable def Ex {Ω : Type*} [Fintype Ω] (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω

variable {F ι R J K : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]

open Classical in
/-- the nodes have degree ≥ D over F and are pairwise non-conjugate -/
def Sep (F : Type) [Field F] [Algebra F K] (ξ : J → K) (D : ℕ) : Prop :=
  ∀ h : F[X], h ≠ 0 → D * (univ.filter fun j => aeval (ξ j) h = 0).card ≤ h.natDegree

open Classical in
/-- number of nodes at which b does not collide -/
noncomputable def miss (ξ : J → K) (φ : J → R → K) (b : R → F[X]) : ℕ :=
  (univ.filter fun j => ∑ i, φ j i * aeval (ξ j) (b i) ≠ 0).card

/-- A seeded pin generator.  Only these facts about it are used. -/
structure SGen (F : Type) [Field F] [Algebra F K] {Ω : Type} [Fintype Ω] (ξ : Ω → J → K)
    (φ : Ω → J → R → K) (D δmax : ℕ) (e0 : ℚ) (Em : ℕ → ℚ → ℚ) : Prop where
  sep : Pr (fun ω => ¬ Sep F (ξ ω) D) ≤ e0
  pos : ∀ δ om, 0 ≤ om → 0 ≤ Em δ om
  mom : ∀ δ ≤ δmax, ∀ b : R → F[X], b ≠ 0 → (∀ i, (b i).natDegree ≤ δ) → ∀ om : ℚ, 0 ≤ om → om ≤ 1 →
    Ex (fun ω => om ^ miss (ξ ω) (φ ω) b) ≤ Em δ om

/-- La bounds the number of fractions of class (σ,u) -/
def ClassBound (x : ι → F) (v : ι → R → F) (κ a t0 : ℕ) (La : ℕ → ℕ → ℚ) : Prop :=
  ∀ σ u, σ + u < t0 → ∀ P : Finset (PG F R), (∀ π ∈ P, Red π ∧ nrm κ π ≤ σ ∧ uu x v a π ≤ u) →
    (P.card : ℚ) ≤ La σ u

/-- the class count on κ+m fitted points -/
def LaFitted (q n κ a σ u m : ℕ) : ℚ :=
  (n.choose (κ + m) : ℚ) / (a - u).choose (κ + m) * (((q : ℚ) ^ (2 * σ + 2 - m) - 1) / (q - 1))

/-- the tested vector in K^J × B × M; mk picks the mask rows -/
noncomputable def Wk {B M : Type} [CommRing B] [Algebra F B] [AddCommGroup M] [Module F M]
    (x : ι → F) (v : ι → R → F) (ξ : J → K) (φ : J → R → K) (y0 : J → K)
    (θ : B) (ψ : R → B) (y : B) (mk : (R → F) →ₗ[F] M) (s : ι) : ((J → K) × B) × M :=
  ((fun j => quo (ξ j) (φ j) (y0 j) (x s) (v s), quo θ ψ y (x s) (v s)), mk (v s))

/-- The conclusion of the theorem; G = F^η; π fits all but u0 points of E. -/
def PinOKu (u0 : ℕ) (G : Type) [AddCommGroup G] [Module F G] [Finite G] {Ω : Type} [Finite K] [Fintype Ω]
    (ξ : Ω → J → K) (φ : Ω → J → R → K) (x : ι → F) (v : ι → R → F)
    (κ a D' σ0 : ℕ) (εp εg : ℚ) : Prop :=
  ∃ bad : Ω → Prop, Pr bad ≤ εp ∧ ∀ ω, ¬ bad ω → ∀ y0 : J → K, ∃ π : PG F R, Red π ∧ nrm κ π ≤ σ0 ∧
    ∀ (B M : Type) [CommRing B] [Algebra F B] [Finite B] [AddCommGroup M] [Module F M] [Finite M]
      (θ : B) (ψ : R → B) (y : B) (mk : (R → F) →ₗ[F] M), Gen F θ D' →
      Pr (fun γ : (((J → K) × B) × M) →ₗ[F] G => ∃ (z : Fin κ → G) (E : Finset ι),
        Tr x E ∧ E.card = a ∧
        (∀ s ∈ E, Chk x (Wk x v (ξ ω) (φ ω) y0 θ ψ y mk) γ z s) ∧
        ¬ (Fit θ ψ y π ∧ (E \ Ag x v π).card ≤ u0 ∧
            Ker x v κ (Wk x v (ξ ω) (φ ω) y0 θ ψ y mk) E π)) ≤ εg

/-- the form without the u0 clause (u0 = a is void) -/
def PinOK (G : Type) [AddCommGroup G] [Module F G] [Finite G] {Ω : Type} [Finite K] [Fintype Ω]
    (ξ : Ω → J → K) (φ : Ω → J → R → K) (x : ι → F) (v : ι → R → F)
    (κ a D' σ0 : ℕ) (εp εg : ℚ) : Prop := PinOKu a G ξ φ x v κ a D' σ0 εp εg
end SampledLists
