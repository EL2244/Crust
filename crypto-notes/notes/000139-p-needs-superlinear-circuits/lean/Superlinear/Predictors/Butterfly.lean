import Superlinear.Definitions

/-! # Predictors in their full form (Section 16)

The permutation is now computed by butterfly networks with random switches. An address consists of `r` digits of `u`
bits, and the switches of layer `s` permute the values of digit `s`. For `r = 1` this is a uniform permutation of each
list. Only the linear systems need `r > 1`. -/

noncomputable section
namespace Superlinear
open Complexity Filter Matrix

/-- A position consists of the name of a list and an address of `r` digits. -/
abbrev Position (T : Type) (r u : ℕ) : Type := T × (Fin r → Word u)

variable {T : Type} {r u w : ℕ}

instance [Finite T] : Finite (Position T r u) := inferInstance

/-- The permutation changes digit `s` only. -/
def AlongDigit (s : Fin r) (σ : Equiv.Perm (Position T r u)) : Prop :=
  ∀ p, (σ p).1 = p.1 ∧ ∀ s' ≠ s, (σ p).2 s' = p.2 s'

/-- A setting of all switches: one permutation along each digit. -/
abbrev Switches (T : Type) (r u : ℕ) : Type := ∀ s : Fin r, {σ : Equiv.Perm (Position T r u) // AlongDigit s σ}

instance (s : Fin r) : Nonempty {σ : Equiv.Perm (Position T r u) // AlongDigit s σ} :=
  ⟨⟨Equiv.refl _, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩⟩

/-- The permutation that the networks compute. Layer 0 acts first. -/
def Switches.perm (σ : Switches T r u) : Equiv.Perm (Position T r u) :=
  (List.finRange r).foldl (fun π s => π.trans (σ s).1) (Equiv.refl _)

/-- One array of sort keys for each layer. -/
abbrev SortKeys (T : Type) (r u : ℕ) : Type := Fin r → Position T r u → Word (2 * u)

/-- A predictor reads sort keys and two arrays of words. -/
abbrev PredictorInput (T : Type) (r u w : ℕ) : Type :=
  SortKeys T r u × (Position T r u → Word w) × (Position T r u → Word w)

/-- **Definition 16.1.** The mean correlation of `e` with the sign of the inner product of `πY` and `Z`. Each layer is
described to `e` by what it does to a fixed array of sort keys. -/
def butterflyCorrelation [Fintype T] (keys : SortKeys T r u) (e : PredictorInput T r u w → ℝ) : ℝ :=
  (unif (Switches T r u)).ex fun σ =>
    |(unif ((Position T r u → Word w) × (Position T r u → Word w))).ex fun YZ =>
      e (fun s p => keys s ((σ s).1.symm p), YZ) * bitSign (∑ p, YZ.1 p ⬝ᵥ YZ.2 (σ.perm p))|

/-- No bounded signed sum with `d ^ K` gates for each bit has a correlation of 1/4 for each word, whether the address is
one digit or has digits of `d` bits. -/
def NoSignedPredictor (K d w : ℕ) : Prop :=
  ∀ (T : Type) [Fintype T] (r u : ℕ), (Fintype.card T).isPowerOfTwo → r * u = w → u = w ∨ u = d →
    ∀ (keys : SortKeys T r u) (e : PredictorInput T r u w → ℝ),
      IsSignedSum e (d ^ K * (Fintype.card T * w * 2 ^ w)) → (∀ x, |e x| ≤ 1) →
      butterflyCorrelation keys e < 1 / 4 ^ (Fintype.card T * 2 ^ w)

/-- The same for quantum circuits, with a correlation of 1/2 for each word. -/
def NoQuantumPredictor (k K d w : ℕ) : Prop :=
  ∀ (T : Type) [Fintype T] (r u : ℕ), (Fintype.card T).isPowerOfTwo → r * u = w → u = w ∨ u = d →
    ∀ (keys : SortKeys T r u) (guess : PredictorInput T r u w → Law F2),
      HasQuantumCirc k guess (d ^ K * (Fintype.card T * w * 2 ^ w)) →
      butterflyCorrelation keys (fun x => (guess x).ex bitSign) < 1 / 2 ^ (Fintype.card T * 2 ^ w)

/-- For all large `p`, some powers of two `p ^ δ ≤ d ≤ w ≤ p` have the property `Q`. -/
def AtSomeLength (δ : ℝ) (Q : ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ d w : ℕ, d.isPowerOfTwo ∧ w.isPowerOfTwo ∧ (p : ℝ) ^ δ ≤ d ∧ d ≤ w ∧ w ≤ p ∧ Q d w

/-- **Theorem 16.2**, for every exponent `K` and with a smaller bound on the correlation. -/
def SignedPredictorBound : Prop := ∀ K, ∃ δ > (0 : ℝ), AtSomeLength δ (NoSignedPredictor K)

/-- **Theorem 20.1**, likewise. -/
def QuantumPredictorBound : Prop := ∀ K, ∃ δ > (0 : ℝ), ∀ k, AtSomeLength δ (NoQuantumPredictor k K)

end Superlinear
