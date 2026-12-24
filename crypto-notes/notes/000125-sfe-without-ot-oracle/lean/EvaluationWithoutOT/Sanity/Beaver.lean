import EvaluationWithoutOT.Attacks.Dialogue
import Shared.Probability.Basic

/-!
# OT from a ready-made transfer of random bits

Alice is given two random pads, and Bob a random index with the pad that it selects. Beaver's protocol turns this into a
transfer of chosen bits: Bob says how his choice differs from his index, and Alice masks her bits accordingly.
-/

noncomputable section
namespace EvaluationWithoutOT.Sanity

/-- An index and two pads. -/
abbrev Pads := Bool × Bool × Bool

/-- What the party `p` is given. -/
def share (p : Party) : Pads → Bool × Bool
  | (index, pads) => if p = bob then (index, side pads index) else pads

/-- Bob's message, from his choice and his share, if he has one. -/
def shift (c : Bool) (mine : Option (Bool × Bool)) : Bool := mine.elim false fun (index, _) => c ^^ index

/-- Alice's answer to the message `e`, from her bits and her share. -/
def masked (s : Bool × Bool) (e : Bool) (mine : Option (Bool × Bool)) : BitString :=
  [mine.elim false fun pads => s.1 ^^ side pads e, mine.elim false fun pads => s.2 ^^ side pads !e]

/-- Bob's output, from his choice, Alice's answer and his share. -/
def unmask (c : Bool) (answer : BitString) (mine : Option (Bool × Bool)) : Bool :=
  answer.getD c.toNat false ^^ mine.elim false fun (_, pad) => pad

theorem beaver_correct : ∀ (z : Pads) (s : Bool × Bool) (c : Bool),
    unmask c (masked s (shift c (share bob z)) (share alice z)) (share bob z) = side s c := by decide

/-- Alice's two bits and Bob's choice. -/
abbrev Inputs := (Bool × Bool) × Bool

abbrev Inputs.bits (i : Inputs) : Bool × Bool := i.1

abbrev Inputs.choice (i : Inputs) : Bool := i.2

def Inputs.strings (i : Inputs) : BitString × BitString := ([i.bits.1, i.bits.2], [i.choice])

/-- The party `p` should not be able to tell these inputs apart. -/
abbrev Alike (p : Party) (i i' : Inputs) : Prop :=
  if p = bob then i.choice = i'.choice ∧ side i.bits i.choice = side i'.bits i.choice else i.bits = i'.bits

theorem Alike.input {p : Party} {i i' : Inputs} (h : Alike p i i') : side i.strings p = side i'.strings p := by
  cases p
  exacts [congrArg (fun s : Bool × Bool => [s.1, s.2]) h, congrArg ([·]) (And.left h)]

/-- A party's share, and the two messages. -/
def beaverView (p : Party) (i : Inputs) (z : Pads) : (Bool × Bool) × Bool × BitString :=
  (share p z, shift i.choice (share bob z), masked i.bits (shift i.choice (share bob z)) (share alice z))

/-- The change in the pads that explains the same view by the other inputs. For Bob it changes the pad that he was not
given, and for Alice the index. -/
private def excuse (p : Party) (i i' : Inputs) : Pads → Pads
  | (index, pad₀, pad₁) =>
    let δ := side i.bits (!i.choice) ^^ side i'.bits (!i.choice)
    if p = bob then (index, pad₀ ^^ (index && δ), pad₁ ^^ (!index && δ))
    else (index ^^ (i.choice ^^ i'.choice), pad₀, pad₁)

/-- Beaver's protocol is perfectly private. -/
theorem beaver_private {p : Party} {i i' : Inputs} (alike : Alike p i i') (F : _ → Prop) :
    ((unif Pads).pr fun z => F (beaverView p i z)) = (unif Pads).pr fun z => F (beaverView p i' z) := by
  have spec : ∀ z, excuse p i i' (excuse p i i' z) = z ∧ beaverView p i' (excuse p i i' z) = beaverView p i z := by
    obtain ⟨⟨a, b⟩, c⟩ := i
    obtain ⟨⟨a', b'⟩, c'⟩ := i'
    revert alike
    cases p <;> cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide
  rw [← pr_unif_comp (e := excuse p i i') (law_bijective (Function.Involutive.bijective fun z => (spec z).1))
    fun z => F (beaverView p i' z)]
  exact Law.pr_congr _ fun z => by rw [(spec z).2]

end EvaluationWithoutOT.Sanity
