import Shared.Cryptography.Definitions.Algorithms
import OTThreshold.Definitions.Sources

/-!
# Two-party protocols

A party's view holds its whole tape of fair coins, so nothing can be erased. Polynomial time is that of a Turing machine
without advice (`PolyTime`, `Efficient`), and the security parameter `κ` is written in unary.
-/

noncomputable section
namespace OTThreshold
open Complexity
open Cryptography (Str Efficient Negligible)

abbrev Tape := List F2

abbrev Message := List Bool

def randomTape (n : ℕ) : Law Tape := law fun r : Str n => List.ofFn r

/-- All that a party has seen. -/
structure View (Input : Type) where
  input : Input
  tape : Tape
  messages : List Message

instance {Input : Type} [Coded Input] : Coded (View Input) :=
  .comap (fun v : View Input => (v.input, v.tape, v.messages)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

/-- A protocol at one security parameter. Alice has an input in `A` and an output in `X`, and Bob has them in `B` and `Y`. -/
structure ProtocolWithInputs (A B X Y : Type) where
  /-- The length of each random tape. -/
  coins : ℕ
  /-- The number of messages. -/
  rounds : ℕ
  sayA : View A → Message
  sayB : View B → Message
  outA : View A → X
  outB : View B → Y

/-- A protocol without inputs. -/
abbrev Protocol := ProtocolWithInputs Unit Unit

variable {A B X Y X' Y' Z : Type}

/-- Both parties run in probabilistic polynomial time. The numbers of coins and of messages are polynomial, since they are
computed in unary. So is the length of a message, which could otherwise square in every round. -/
structure IsPPT [Coded A] [Coded B] [Coded X] [Coded Y] (π : ℕ → ProtocolWithInputs A B X Y) : Prop where
  coins : PolyTime fun κ => (π κ).coins
  rounds : PolyTime fun κ => (π κ).rounds
  sayA : Efficient fun κ => (π κ).sayA
  sayB : Efficient fun κ => (π κ).sayB
  outA : Efficient fun κ => (π κ).outA
  outB : Efficient fun κ => (π κ).outB
  short : ∃ c, ∀ κ, (∀ v, ((π κ).sayA v).length ≤ κ ^ c + c) ∧ ∀ v, ((π κ).sayB v).length ≤ κ ^ c + c

namespace ProtocolWithInputs

/-- The first `k` messages, for the inputs `x`, `y` and the tapes `r`, `s`. The parties take turns, starting with Alice. -/
def history (π : ProtocolWithInputs A B X Y) (x : A) (y : B) (r s : Tape) : ℕ → List Message
  | 0 => []
  | k + 1 =>
    let t := history π x y r s k
    t ++ [if k % 2 = 0 then π.sayA ⟨x, r, t⟩ else π.sayB ⟨y, s, t⟩]

/-- The two views at the end of an honest execution. -/
def views (π : ProtocolWithInputs A B X Y) (x : A) (y : B) : Law (View A × View B) :=
  ((randomTape π.coins).prod (randomTape π.coins)).map fun (r, s) =>
    let t := π.history x y r s π.rounds
    (⟨x, r, t⟩, ⟨y, s, t⟩)

/-- An honest execution of a protocol without inputs is a source. -/
abbrev source (π : Protocol X Y) : Source X Y := ⟨π.views () (), π.outA, π.outB⟩

/-- A run of `π` that *uses only the outputs* of `N` independent samples of `S` (Definition 9.6). A party's input is the list
of its outputs in the samples, but its final view includes its whole view of each sample. -/
abbrev onSamples (π : ProtocolWithInputs (List X) (List Y) X' Y') (N : ℕ) (S : Source X Y) : Source X' Y' where
  views := (S.views.iid (Fin N)).bind fun s =>
    (π.views (.ofFn fun i => S.outA (s i).1) (.ofFn fun i => S.outB (s i).2)).map fun v =>
      ((fun i => (s i).1, v.1), (fun i => (s i).2, v.2))
  outA v := π.outA v.2
  outB v := π.outB v.2

/-- The parties run `π` with `n` coins to spare, and Alice's output becomes `out` of her view. -/
def withNewOutput (π : Protocol X Y) (n : ℕ) (out : View Unit → X') : Protocol X' Y :=
  let old (v : View Unit) : View Unit := { v with tape := v.tape.take π.coins }
  ⟨π.coins + n, π.rounds, π.sayA ∘ old, π.sayB ∘ old, out, π.outB ∘ old⟩

/-- The results when, after an honest execution, Alice runs `f` on her view and Bob runs `g` on his, with fresh coins. -/
def results (π : Protocol X Y) (f g : View Unit → Law Z) : Law (Z × Z) :=
  (π.views () ()).bind fun v => (f v.1).prod (g v.2)

end ProtocolWithInputs

/-- A PPT protocol that is run on the outputs of polynomially many samples, and is meant to produce a random OT. -/
structure Amplifier (X Y : Type) [Coded X] [Coded Y] where
  samples : ℕ → ℕ
  protocol : ℕ → ProtocolWithInputs (List X) (List Y) Sent Received
  polyTime : PolyTime samples
  isPPT : IsPPT protocol

abbrev Amplifier.run [Coded X] [Coded Y] (Amp : Amplifier X Y) (κ : ℕ) (S : Source X Y) : Source Sent Received :=
  (Amp.protocol κ).onSamples (Amp.samples κ) S

/-- `Amp` makes a correct OT from every source of correlation at least `α`. It is secure against Alice if her mean-square
advantage is at most `a`, and against Bob if his is at most `b`. -/
def Amplifier.WorksAt (Amp : Amplifier F2 F2) (α a b : ℝ) : Prop :=
  ∀ (κ : ℕ) (S : Source F2 F2), α ≤ S.correlation →
    (Amp.run κ S).error ≤ 1 / 2 ^ κ ∧
    (adv₂ S.forAlice ≤ a → adv (Amp.run κ S).forSender ≤ 1 / 2 ^ κ) ∧
    (adv₂ S.forBob ≤ b → adv (Amp.run κ S).forReceiver ≤ 1 / 2 ^ κ)

/-- A PPT protocol makes a statistically secure OT from the source, using only its outputs. -/
def Source.GivesOT (S : Source F2 F2) : Prop :=
  ∃ (Amp : Amplifier F2 F2) (ε : ℕ → ℝ), Negligible ε ∧ ∀ κ, (Amp.run κ S).IsWeakOT (ε κ) (ε κ) (ε κ)

end OTThreshold
