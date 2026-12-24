import Mathlib
import Shared.Probability.Definitions

/-!
# A dialogue

A dialogue is about a public bit `v`. Bob secretly decides whether to *ask* if Alice's bit `a` differs from `v`. The parties
then send numbers in turn, which they compute from what each of them knows about the values that one form took during the run.
Alice *copies* if `a = v`, and Bob if he asks. If both copy, a random error travels to the last number and the dialogue comes out
*open*. Alice sometimes *forces* it open, with errors that imitate this one.

The parity of a number `t`, as a bit, is `t.bodd`.
-/

noncomputable section
namespace EkexMemory
open PowerSeries

/-! ## What is public and what each party knows -/

/-- A probability, in units of 2⁻¹². -/
abbrev Chance : Type := Fin 4097

def Chance.value (c : Chance) : ℚ := (c : ℕ) / 4096

/-- A dialogue is about the bit `v`. Alice forces it with probability `γ` if her bit is `v`, and `φ` if not. -/
structure Topic where
  v : Bool
  γ : Chance
  φ : Chance

def Topic.force (Q : Topic) (a : Bool) : ℚ := (if a = Q.v then Q.γ else Q.φ).value

/-- A form takes values at the times `T, …, 0`, and has the offset `j`. -/
structure Form where
  T : ℕ
  j : Bool

/-- What Alice knows about a form. -/
structure AliceKnows (F : Type) where
  /-- At the times `t ≡ a + j` this is the value xₜ that she drew, and at the others her translation ξₜ. -/
  drew : ℕ → F
  /-- The number ŷ₀ that she decoded. It has no effect unless `a = j`. -/
  decoded : F

/-- What Bob knows about a form. He negated it at the times `t ≢ b`, and translated it by `o t`. -/
structure BobKnows (F : Type) where
  b : Bool
  o : ℕ → F

/-- After an open dialogue Bob says whether he asked. Alice discards the run if she did not force it and he did not ask. -/
inductive Ending
  | closed
  | opened (asked : Bool)
  | discard
  deriving DecidableEq

namespace Dialogue
variable {F : Type} [Field F]

/-! ## The public power series

Each number has a *true value*, a public linear function of the values of the form, and the true value of the last number is 0. A party
that does not copy knows the true values of its own numbers. One that copies knows only how each differs from the one before. The
series below are chosen to make this so, as `Dialogue/TrueValues.lean` proves. -/

/-- The coefficients of the series with 2Λ = X (1 - Λ²). -/
def lambda : ℕ → F
  | 0 => 0
  | i + 1 => ((if i = 0 then 1 else 0) - ∑ j : Fin (i + 1), lambda j * lambda (i - j)) / 2

def Λ : F⟦X⟧ := mk lambda

/-- The series X / 2. -/
def halfX : F⟦X⟧ := C 2⁻¹ * X

def ω : F⟦X⟧ := -(Λ * halfX)

/-- The series `ωˡ * even` for `i = 2l`, and `ωˡ * odd` for `i = 2l + 1`. -/
def series (even odd : F⟦X⟧) (i : ℕ) : F⟦X⟧ := ω ^ (i / 2) * if i.bodd then odd else even

/-- The sign (-1)^(gt), where `g` is Bob's first message. -/
def σ (g : Bool) (t : ℕ) : F := if g && t.bodd then -1 else 1

/-! ## The numbers that are sent -/

/-- A party that does not copy sends `value i` as number `i`. One that copies answers number `i` by adding `step i` to it. -/
structure Speaker (F : Type) where
  copies : Bool
  value : ℕ → F
  step : ℕ → F

/-- The numbers M₀, M₁, …, where `sender i` sends number `i`. If the first sender copies, it begins with `start`. -/
def exchange (sender : ℕ → Speaker F) (start : F) : ℕ → F
  | 0 => if (sender 0).copies then start else (sender 0).value 0
  | i + 1 => if (sender (i + 1)).copies then exchange sender start i + (sender (i + 1)).step i else (sender (i + 1)).value (i + 1)

/-- Alice's numbers Dₜ, as a series. -/
def aliceSeries (A : AliceKnows F) (g : Bool) : F⟦X⟧ :=
  let x' : ℕ → F := fun t => σ g t * A.drew t
  mk fun
    | 0 => σ g 1 * A.decoded - x' 0
    | t + 1 => -x' t - x' (t + 1) - coeff t (Λ * mk x')

/-- Bob's numbers O₀ and -Eₜ / 2, as a series. -/
def bobSeries (B : BobKnows F) (g : Bool) : F⟦X⟧ := (1 - halfX * (1 - Λ)) * mk fun t => σ g (t + 1) * B.o t

/-- Alice's rule. She adds the error ηₗ = `e (l + 1)` to her number `l`. -/
def alice (T : ℕ) (A : AliceKnows F) (g copies : Bool) (e : ℕ → F) : Speaker F where
  copies := copies
  value i := coeff T (series 1 (-halfX) i * aliceSeries A g) + e (i / 2 + 1)
  step i := coeff T (series (ω - 1) (-halfX) i * aliceSeries A g) + e ((i + 1) / 2 + 1)

/-- Bob's rule. -/
def bob (T : ℕ) (B : BobKnows F) (g copies : Bool) : Speaker F where
  copies := copies
  value i := coeff T (series 1 Λ i * bobSeries B g)
  step i := coeff T (series (-1) halfX i * bobSeries B g)

/-- Whether it is Alice who sends number `i` in a dialogue about `v`. -/
def aliceSends (f : Form) (v : Bool) (i : ℕ) : Bool := (f.T + i).bodd != (v ^^ f.j)

/-! ## Forcing -/

variable [Fintype F]

/-- The polynomial `k ↦ ∑ uₛ * (k choose s)`. -/
def newton (u : List F) (k : ℕ) : F := ∑ s ∈ Finset.range u.length, u.getD s 0 * (k.choose s : F)

/-- The first `n` entries of a random list. After each entry the list goes on with probability `ϱ`. The entries are uniform,
except that the last is not zero. -/
def coefficients (ϱ : ℝ) : ℕ → Law (List F)
  | 0 => pure []
  | n + 1 => do
    if ← coin ϱ then return (← unif F) :: (← coefficients ϱ n)
    else return [← (unif F).cond (· ≠ 0)]

/-- The errors with which Alice forces a dialogue. Only the first `T / 2 + 3` coefficients affect her messages (`cutoff_unseen`). -/
def forcingErrors (T : ℕ) (γ : ℝ) : Law (ℕ → F) :=
  (coefficients (γ / (γ + (1 - γ) * (1 - 1 / Fintype.card F))) (T / 2 + 3)).map newton

/-- How a dialogue ends, given whether Alice forced it, whether Bob asked, and whether the last number is zero. -/
def ending (forced asked zero : Bool) : Ending :=
  if !forced && zero then .closed else if forced || asked then .opened asked else .discard

end Dialogue

open Dialogue in
/-- The dialogue about `Q` on the form `f`, where Alice has the bit `a`. Its messages are Bob's bit `g`, the `T + 2` numbers, and
the ending. -/
def dialogue {F : Type} [Field F] [Fintype F] [DecidableEq F] (f : Form) (a : Bool) (A : AliceKnows F) (B : BobKnows F)
    (Q : Topic) (asks : Bool) : Law ((Bool × List F) × Ending) := do
  let g := Q.v ^^ f.j ^^ asks ^^ B.b
  let forced ← coin (Q.force a)
  let e ← (if forced then forcingErrors f.T Q.γ.value else pure 0)
  let start ← unif F
  let M := exchange (fun i => if aliceSends f Q.v i then alice f.T A g (a == Q.v) e else bob f.T B g asks) start
  return ((g, (List.range (f.T + 2)).map M), ending forced asks (M (f.T + 1) = 0))

end EkexMemory
