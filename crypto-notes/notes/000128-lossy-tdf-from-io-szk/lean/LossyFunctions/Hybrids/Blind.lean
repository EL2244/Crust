import LossyFunctions.Hybrids.Observers

/-!
# What an observer cannot see
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

/-- The two tables differ only in the names of their values. -/
def SameFibers {X Y Y' : Type} (g : X → Y) (g' : X → Y') : Prop := ∀ x x', g x = g x' ↔ g' x = g' x'

/-- The table of a permutation beside that of its inverse. -/
def withInverse {X : Type} (π : Equiv.Perm X) (x : X) : X × X := (π x, π.symm x)

variable [Regime] {K X Y : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (X i)] [∀ i, Bits (Y i)]

/-- `F` does not notice a swap of two entries of a small table. -/
def BlindToSwaps [∀ i, DecidableEq (X i)] (s : Scale) (F : ∀ i, (X i → Y i) → ℝ) : Prop :=
  ∀ g, Small s g → ∀ a b : ∀ i, X i, (fun i => F i (g i)) ~[s] fun i => F i fun x => g i (Equiv.swap (a i) (b i) x)

/-- The same for a table in two halves, and swaps within one half. -/
def BlindToSwapsInHalves [∀ i, DecidableEq (X i)] (s : Scale) (F : ∀ i, (Bool × X i → Y i) → ℝ) : Prop :=
  ∀ g, Small s g → ∀ (half : Bool) (a b : ∀ i, X i),
    (fun i => F i (g i)) ~[s] fun i => F i fun x => g i (Equiv.swap (half, a i) (half, b i) x)

/-- `F` does not notice a renaming of the values that turns one small table into another. -/
def BlindToNames (s : Scale) (F : ∀ i, (X i → Y i) → ℝ) : Prop :=
  ∀ g g' : ∀ i, X i → Y i, Small s g → Small s g' → (∀* i, SameFibers (g i) (g' i)) →
    (fun i => F i (g i)) ~[s] fun i => F i (g' i)

/-- What permuted keys are for: no observer of the permutation and its inverse notices a swap of two neighboring
outputs. The permutation is small in the scale `t`, and the error is measured in the scale `s`. -/
structure IsPermutable [Attackers] (s t : Scale) [∀ i, Data (K i)] {m : Index → ℕ} (π : ∀ i, K i → Equiv.Perm (Str (m i))) :
    Prop where
  forward : Small₂ t fun i k x => π i k x
  backward : Small₂ t fun i k x => (π i k).symm x
  neighbors (F : ∀ i, (Str (m i) → Str (m i) × Str (m i)) → ℝ) (hF : Observer t F) (y y' : ∀ i, Str (m i))
      (next : ∀* i, number (y' i) = number (y i) + 1) :
    (fun i => (unif (K i)).ex fun k => F i (withInverse (π i k))) ~[s]
      fun i => (unif (K i)).ex fun k => F i (withInverse ((π i k).trans (Equiv.swap (y i) (y' i))))

end LossyFunctions
