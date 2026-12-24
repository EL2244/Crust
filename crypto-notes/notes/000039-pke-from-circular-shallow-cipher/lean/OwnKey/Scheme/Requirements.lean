import OwnKey.Definitions

/-! # The two requirements of the public-key scheme

These notions occur only inside the proofs. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Filter

/-! ## No efficient test recognizes the truth tables of shallow functions -/

/-- A circuit of size 2^μ accepts at least half of all truth tables on μ variables, and rejects all those of depth d. -/
def NaturalProperty (μ d : ℕ) : Prop :=
  ∃ D : (Str μ → F2) → F2, HasCirc D (2 ^ μ) ∧ 1 / 2 ≤ (unif _).pr (D · = 1) ∧ ∀ f, HasDepth f d → D f = 0

/-- Natural properties against NC¹ exist (Definition 7.4). -/
def NaturalPropertiesExist : Prop := ∀ c, ∃ᶠ μ in atTop, NaturalProperty μ (c * μ.log2)

/-! ## The hint problem is hard -/

variable {R I : Type} [Bits R] [Finite I] {L : ℕ}

/-- An instance of the hint problem has two strings for each hidden bit. The one that the bit selects is computed by φ
from all the hidden bits, and the other one is uniform. -/
def hintInstance (φ : (I → F2) → I → Str L) (hidden : I → F2) : Law (I → F2 → Str L) :=
  law fun (noise : I → Str L) q b => if b = hidden q then φ hidden q else noise q

/-- The map φ, which also reads a public parameter ρ, has a solver of size Z. For each position q, a random circuit of
size Z finds the hidden bit at q with probability at least 1/2 + 1/Z, whatever the parameter and the hidden bits are. -/
def HasSolver (φ : R → (I → F2) → I → Str L) (Z : ℕ) : Prop :=
  ∀ q, ∃ solver : Law (R × (I → F2 → Str L) → F2), (∀ A ∈ solver.support, HasCirc A Z) ∧ ∀ ρ hidden,
    1 / 2 + 1 / Z ≤ solver.ex fun A => (hintInstance (φ ρ) hidden).pr fun Y => A (ρ, Y) = hidden q

/-- Every map with a parameter for the length L has a solver of size Z. Such a map has at most L hidden bits, and its
size and the length of its parameter add up to at most L³. -/
def HintProblemIsSolved (L Z : ℕ) : Prop :=
  ∀ (R I : Type) [Bits R] [Fintype I] (φ : R → (I → F2) → I → Str L) (T : ℕ),
    Fintype.card I ≤ L → HasCirc (Function.uncurry φ) T → len R + T ≤ L ^ 3 → HasSolver φ Z

/-- The hint problem is hard for every quasi-polynomial size (Definition 7.6). -/
def HintProblemIsHard : Prop := ∀ γ : ℕ, ∀ᶠ L in atTop, ¬HintProblemIsSolved L (2 ^ L.log2 ^ γ)

end OwnKey
