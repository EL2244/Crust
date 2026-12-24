import PlantedXor.IdentityFactor.TallIdentity
import Shared.Complexity.Math.F2
import Shared.Complexity.PolyTime.Calculus.Blocks
import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Complexity.PolyTime.Tactic

/-! # Computing the pad for tall matrices

The secrets are found by Gaussian elimination, and everything else is given by a formula. -/

noncomputable section
namespace PlantedXor.IdentityFactor
open Complexity Matrix
open scoped Kronecker

section
variable {A B H T O Y : Type} [Fintype B] [Fintype H] [Fintype T] [Fintype O] [DecidableEq B] [DecidableEq H]
  [DecidableEq T] [DecidableEq O]

/-- The matrix of the system of equations. -/
def coefficients (ω : Seed B H T O) (E : Matrix Y ((T ⊕ B × H) × O) F2) : Matrix (Y × B ⊕ H × H) ((T × O) × B ⊕ H × O) F2 :=
  LinearMap.toMatrix' (F2.linearMap (.mk' (equations ω E) (equations_add ω E)))

theorem coefficients_mulVec (ω : Seed B H T O) (E : Matrix Y ((T ⊕ B × H) × O) F2) (σ : (T × O) × B ⊕ H × O → F2) :
    coefficients ω E *ᵥ σ = equations ω E σ := LinearMap.toMatrix'_mulVec _ σ

variable [Fintype A] [DecidableEq A] [Coded A] [Coded B] [Coded H] [Coded T] [Coded O]

/-- The secrets `T'` and `x` for the error `U ⊗ I - Z`. In a run that is not good, their values do not matter. -/
def secrets (ω : Seed B H T O) (U : Matrix A (T ⊕ B × H) F2) (Z : Matrix (A × O) ((T ⊕ B × H) × O) F2) :
    Matrix (T × O) B F2 × (H × O → F2) :=
  parts (genInverse (coefficients ω (U ⊗ₖ (1 : Matrix O O F2) - Z)) *ᵥ fun k => rightSides k)

theorem evalPad_secrets {ω : Seed B H T O} {U : Matrix A (T ⊕ B × H) F2} {Z : Matrix (A × O) ((T ⊕ B × H) × O) F2}
    (good : ∃ σ, equations ω (U ⊗ₖ (1 : Matrix O O F2) - Z) σ = rightSides) :
    evalPad (factors ω (revealed ω.1 U) Z) (secrets ω U Z) = stacked U := by
  simp only [← coefficients_mulVec] at good
  exact (stacked_eq ((coefficients_mulVec _ _ _).symm.trans (mulVec_genInverse _ good))).symm

end

variable {α : Type} {e : α → Tree} {A B H T N O X : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (B a)] [∀ a, Coded (H a)]
  [∀ a, Coded (T a)] [∀ a, Coded (N a)] [∀ a, Coded (O a)] [∀ a, Coded (X a)] [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, Fintype (H a)] [∀ a, Fintype (T a)] [∀ a, Fintype (N a)] [∀ a, Fintype (O a)] [∀ a, Fintype (X a)]

@[ptime] theorem ptime_stacked {U : ∀ a, Matrix (A a) (T a ⊕ B a × H a) F2} (hA : Listed e A) (hB : Listed e B)
    (hH : Listed e H) (hU : PTime e U) : PTime e fun a => stacked (U a) := by
  unfold stacked
  polytime

@[ptime] theorem ptime_lastColumns {E : ∀ a, Matrix (A a) ((T a ⊕ B a × H a) × O a) F2} (hA : Listed e A) (hB : Listed e B)
    (hH : Listed e H) (hO : Listed e O) (hE : PTime e E) : PTime e fun a => lastColumns (E a) := by
  unfold lastColumns
  polytime

@[ptime] theorem ptime_parts {σ : ∀ a, T a × B a ⊕ X a → F2} (hT : Listed e T) (hB : Listed e B) (hX : Listed e X)
    (hσ : PTime e σ) : PTime e fun a => parts (σ a) := by
  unfold parts
  polytime

@[ptime] theorem ptime_evalPad [∀ a, DecidableEq (B a)] {G : ∀ a, Matrix (A a) (T a) F2 × Matrix (A a) (X a × B a) F2}
    {s : ∀ a, Matrix (T a) (B a) F2 × (X a → F2)} (hA : Listed e A) (hB : Listed e B) (hX : Listed e X) (hG : PTime e G)
    (hs : PTime e s) : PTime e fun a => evalPad (G a) (s a) := by
  unfold evalPad spread
  polytime

variable [∀ a, DecidableEq (T a)] [∀ a, DecidableEq (O a)] {V : ∀ a, T a → N a → F2} {ω : ∀ a, Seed (B a) (H a) (T a) (O a)}

@[ptime] theorem ptime_frame (hT : Listed e T) (hN : Listed e N) (hV : PTime e V) : PTime e fun a => frame (V a) := by
  unfold frame
  polytime

@[ptime] theorem ptime_revealed {U : ∀ a, Matrix (A a) (T a ⊕ N a) F2} (hT : Listed e T) (hN : Listed e N) (hV : PTime e V)
    (hU : PTime e U) : PTime e fun a => revealed (V a) (U a) := by
  unfold revealed
  polytime

@[ptime] theorem ptime_onSubspace {E : ∀ a, Matrix (A a) ((T a ⊕ N a) × O a) F2} (hT : Listed e T) (hN : Listed e N)
    (hO : Listed e O) (hV : PTime e V) (hE : PTime e E) : PTime e fun a => onSubspace (V a) (E a) := by
  unfold onSubspace
  polytime

@[ptime] theorem ptime_factors [∀ a, DecidableEq (A a)] {R : ∀ a, Matrix (A a) (T a) F2}
    {Z : ∀ a, Matrix (A a × O a) ((T a ⊕ B a × H a) × O a) F2} (hA : Listed e A) (hB : Listed e B) (hH : Listed e H)
    (hT : Listed e T) (hO : Listed e O) (hω : PTime e ω) (hR : PTime e R) (hZ : PTime e Z) :
    PTime e fun a => factors (ω a) (R a) (Z a) := by
  unfold factors
  polytime

@[ptime] theorem ptime_equations {E : ∀ a, Matrix (A a) ((T a ⊕ B a × H a) × O a) F2}
    {σ : ∀ a, (T a × O a) × B a ⊕ H a × O a → F2} {k : ∀ a, A a × B a ⊕ H a × H a} (hA : Listed e A) (hB : Listed e B)
    (hH : Listed e H) (hT : Listed e T) (hO : Listed e O) (hω : PTime e ω) (hE : PTime e E) (hσ : PTime e σ)
    (hk : PTime e k) : PTime e fun a => equations (ω a) (E a) (σ a) (k a) := by
  have restricted : PTime e fun a => onSubspace (ω a).1 (E a) := by polytime
  unfold equations
  polytime

variable [∀ a, DecidableEq (B a)] [∀ a, DecidableEq (H a)]

@[ptime] theorem ptime_coefficients {E : ∀ a, Matrix (A a) ((T a ⊕ B a × H a) × O a) F2} (hA : Listed e A) (hB : Listed e B)
    (hH : Listed e H) (hT : Listed e T) (hO : Listed e O) (hω : PTime e ω) (hE : PTime e E) :
    PTime e fun a => coefficients (ω a) (E a) := by
  change PTime e fun a => of fun k i => equations (ω a) (E a) (Pi.single i 1) k
  polytime

@[ptime] theorem ptime_secrets [∀ a, DecidableEq (A a)] {U : ∀ a, Matrix (A a) (T a ⊕ B a × H a) F2}
    {Z : ∀ a, Matrix (A a × O a) ((T a ⊕ B a × H a) × O a) F2} (hA : Listed e A) (hB : Listed e B) (hH : Listed e H)
    (hT : Listed e T) (hO : Listed e O) (hω : PTime e ω) (hU : PTime e U) (hZ : PTime e Z) :
    PTime e fun a => secrets (ω a) (U a) (Z a) := by
  unfold secrets rightSides
  polytime

end PlantedXor.IdentityFactor
