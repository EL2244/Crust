import SecretSBoxes.Basic
import Shared.Complexity.Circuit.Boolean

/-!
# What the construction needs (Sections 2.1 and 2.4)

No step of the scheme runs the MAC or the cipher. They only supply two things to its proof of security: a short sum of
products that is slightly hard to predict, and a safe way to encrypt a secret under itself.
-/

noncomputable section
namespace SecretSBoxes
open Complexity Cryptography

/-! ## A short sum of products that is hard to predict -/

/-- Definition 7.3. Given `M` random examples of a function drawn from `F`, every circuit of size `Z` errs on a fresh
input with probability at least `error`. -/
def HardToPredict {X : Type} [Bits X] [Finite X] [Nonempty X] (F : Law (X → F2)) (M Z : ℕ) (error : ℝ) : Prop :=
  ∀ P : (Fin M → X × F2) × X → F2, HasCirc P Z →
    error ≤ F.ex fun f => (samples f M).ex fun data => (unif X).pr fun x => P (data, x) ≠ f x

/-- Equation (2.1). `f` is a sum of at most `Y` products of lookups, one at each of `K` pieces of its input. -/
def IsSumOfProducts {X P : Type} {K : ℕ} (piece : Fin K → X → P) (Y : ℕ) (f : X → F2) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (T : I → Fin K → P → F2), Fintype.card I ≤ Y ∧ ∀ x, f x = ∑ i, ∏ a, T i a (piece a x)

/-- **The first requirement.** Some random sum of `N ^ t` products of `K` lookups, in tables of `N ^ t` bits, cannot be
predicted from `M` examples with error below `1 / N ^ t`. The pieces just copy bits of the input. -/
def UnpredictableSum (K t w M Z : ℕ) : Prop :=
  ∃ (X : Type) (_ : Bits X) (_ : Finite X) (_ : Nonempty X) (piece : Fin K → X → Fin t → Word w) (F : Law (X → F2)),
    (∀ a, IsProj (piece a)) ∧ (∀ f ∈ F.support, IsSumOfProducts piece (N w ^ t) f) ∧ HardToPredict F M Z (1 / N w ^ t)

/-! ## Circular security -/

/-- Two strings for each hidden bit, one for each guess at it. The right guess gets the label, and the wrong one noise. -/
def plant {I Y : Type} (hidden : I → F2) (label noise : I → Y) : I → F2 → Y :=
  fun q guess => if guess = hidden q then label q else noise q

/-- Draw a public parameter and hidden bits from `μ`, and compute the labels from both by `φ`. The attacker is shown the
parameter and the pairs of strings, and the answer that it is asked for is the hidden bits. -/
def planted {R I Y : Type} [Finite I] [Finite Y] [Nonempty Y] (μ : Law (R × (I → F2))) (φ : R × (I → F2) → I → Y) :
    Law ((R × (I → F2 → Y)) × (I → F2)) :=
  μ.bind fun p => law fun noise : I → Y => ((p.1, plant p.2 (φ p) noise), p.2)

/-- Definition 6.6(c). There are at most `n` hidden bits, with labels of `m` bits that a circuit of size `T` computes, and
no circuit of size `Z` finds them all with probability above `3/4`. -/
def HardPlanted (n m T Z : ℕ) : Prop :=
  ∃ (R I : Type) (_ : Bits R) (_ : Fintype I) (μ : Law (R × (I → F2))) (φ : R × (I → F2) → I → Str m),
    Fintype.card I ≤ n ∧ len R ≤ T ∧ HasCirc φ T ∧ Unpredictable (planted μ φ) Z (3 / 4)

/-- **The second requirement.** `N ^ c` bits can be hidden behind labels of any length `m` up to `M / N ^ c`, at a cost of
`N ^ c` gates for each unit of length. -/
def HardLabels (c w M Z : ℕ) : Prop := ∀ m, 0 < m → m * N w ^ c ≤ M → HardPlanted (N w ^ c) m (m * N w ^ c) Z

/-- Both requirements, as an assumption on `M` samples and size `Z`. -/
def Requirements (K t c w M Z : ℕ) : Prop := UnpredictableSum K t w M Z ∧ HardLabels c w M Z

end SecretSBoxes
