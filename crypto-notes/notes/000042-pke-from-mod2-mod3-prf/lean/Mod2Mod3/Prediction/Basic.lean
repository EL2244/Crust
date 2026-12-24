import Mod2Mod3.Definitions

/-! # Mildly unpredictable functions

The assumption is about the worst key. The proofs work with one random key that defeats every circuit on average, and they make
keys and inputs from uniform coins. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography

variable {Ω X Y Coins ι : Type}

/-- The inputs x, each with its value under f. -/
def examplesAt (f : X → Y) (x : ι → X) : ι → X × Y := fun i => (x i, f (x i))

/-- The inputs are uniform, whatever the key. -/
def uniformInputs : Ω → X → X := fun _ x => x

variable [Finite Ω] [Nonempty Ω] [Finite Coins] [Nonempty Coins]

/-- The probability that A, given examples of f and one more input, fails to output the value of f at that input. The
map `input` makes each input from fresh uniform coins. -/
def error [Finite ι] (A : (ι → X × Y) × X → Y) (f : X → Y) (input : Coins → X) : ℝ :=
  (unif ((ι → Coins) × Coins)).pr fun c => A (examplesAt f fun i => input (c.1 i), input c.2) ≠ f (input c.2)

variable [Bits X] [Bits Y]

/-- Definition 10.7. On average over the coins ω of the key, every circuit of size Z that is given at most Z examples of
`F ω` has error at least δ. -/
def MildlyUnpredictable (F : Ω → X → Y) (input : Ω → Coins → X) (Z : ℕ) (δ : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ Z → ∀ A : (ι → X × Y) × X → Y, HasCirc A Z →
    δ ≤ (unif Ω).ex fun ω => error A (F ω) (input ω)

theorem MildlyUnpredictable.mono {F : Ω → X → Y} {input : Ω → Coins → X} {Z Z' : ℕ} {δ δ' : ℝ}
    (h : MildlyUnpredictable F input Z δ) (hZ : Z' ≤ Z) (hδ : δ' ≤ δ) : MildlyUnpredictable F input Z' δ' :=
  fun ι _ few A ⟨s, small, circuit⟩ => hδ.trans (h ι (few.trans hZ) A ⟨s, small.trans hZ, circuit⟩)

end Mod2Mod3
