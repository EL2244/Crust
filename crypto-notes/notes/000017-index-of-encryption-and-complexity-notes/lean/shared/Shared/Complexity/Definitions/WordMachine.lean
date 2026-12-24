import Shared.Complexity.Definitions.WordRAM
import Shared.Probability.Definitions

/-!
# The word RAM with words of logarithmic length

A machine is a program together with the constant in "words of logarithmic length". The logarithm is that of the *scale* of
the input: its length or its largest entry, whichever is greater. So the input always fits into words, and the memory is
polynomial in the scale. The model is meant for polynomial running times.

A statement about a problem of size `n` presents it as a list whose scale lies between two powers of `n`. It has to bound the
entries itself, since one huge entry would give long words. A program can find out its word length without reading an entry,
so a lower bound is stated for inputs whose scale depends on their size alone.
-/

noncomputable section

namespace Complexity.WordRAM

/-- The distribution of what a program has printed after `t` steps, when it draws independent uniform words. It cannot
draw more than `t` of them. -/
def Program.outputLaw (p : Program) (w : ℕ) (x : List ℕ) (t : ℕ) : Law (List ℕ) :=
  law fun r : Fin t → Fin (2 ^ w) => (p.run w x (List.ofFn fun i => (r i).val) t).output

/-- The largest of the length of `x` and its entries. -/
def scale (x : List ℕ) : ℕ := x.foldr max x.length

/-- One machine serves all inputs. -/
structure Machine where
  program : Program
  factor : ℕ

namespace Machine

/-- A word has `factor + 1` times as many bits as the number `scale x`. -/
def wordLength (M : Machine) (x : List ℕ) : ℕ := (M.factor + 1) * ((scale x).log2 + 1)

/-- The deterministic run on `x`, in which every draw gives 0, halts within `t` steps with the output `y`. -/
def Outputs (M : Machine) (x y : List ℕ) (t : ℕ) : Prop := M.program.Outputs (M.wordLength x) x [] y t

/-- On the input `x`, the machine halts within `t` steps whatever it draws. -/
def HaltsWithin (M : Machine) (x : List ℕ) (t : ℕ) : Prop := ∀ r, ∃ y, M.program.Outputs (M.wordLength x) x r y t

/-- The randomized run on `x` always halts within `t` steps, and its output has exactly the distribution `μ`. The
probabilities of such a law are multiples of a power of `1 / 2`, so other laws can only be approximated. -/
def OutputsLaw (M : Machine) (x : List ℕ) (μ : Law (List ℕ)) (t : ℕ) : Prop :=
  M.HaltsWithin x t ∧ M.program.outputLaw (M.wordLength x) x t = μ

end Machine

end Complexity.WordRAM
