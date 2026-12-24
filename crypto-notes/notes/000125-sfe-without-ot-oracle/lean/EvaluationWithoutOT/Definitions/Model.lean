import Shared.Complexity.Definitions.Oracle
import Shared.LinearAlgebra.Definitions.Growth
import Shared.Probability.Definitions

/-!
# Efficient protocols and adversaries relative to an oracle (Section 5.1)

An oracle is one fixed language, and polynomial time is that of a Turing machine that may query it (`PolyTimeWith`).
Numbers, the security parameter `κ` among them, are written in unary.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared

abbrev BitString := List Bool

abbrev Oracle := BitString → Bool

/-- Access to two oracles at once. -/
def join (O₁ O₂ : Oracle) : Oracle
  | [] => false
  | false :: z => O₁ z
  | true :: z => O₂ z

/-- A uniform string of `n` bits. -/
def randomString (n : ℕ) : Law BitString := law fun r : Fin n → Bool => List.ofFn r

/-! ## Efficiency -/

section
variable {α β : Type} [Coded α] [Coded β]

/-- A polynomial-time oracle machine computes `f κ` with at most `s κ` bits of advice, which may depend on the oracle.
The advice can describe any oracle circuit of about that size. -/
def WithAdvice (O : Oracle) (s : ℕ → ℕ) (f : ℕ → α → β) : Prop :=
  ∃ (g : ℕ × BitString × α → β) (advice : ℕ → BitString),
    PolyTimeWith O g ∧ ∀ κ, (advice κ).length ≤ s κ ∧ ∀ x, f κ x = g (κ, advice κ, x)

inductive Model
  | uniform
  | nonuniform

/-- An efficient function has no advice in the uniform model, and polynomial advice in the non-uniform one. -/
def Efficient : Model → Oracle → (ℕ → α → β) → Prop
  | .uniform, O, f => WithAdvice O (fun _ => 0) f
  | .nonuniform, O, f => ∃ s, PolyBounded s ∧ WithAdvice O s f

/-- An adversary is a random function, one for each value of its coins. It is efficient if it is an efficient function
of its input and of polynomially many fair coins. -/
def EfficientAdversary (m : Model) (O : Oracle) (A : ℕ → Law (α → β)) : Prop :=
  ∃ (c : ℕ) (f : ℕ → BitString × α → β), Efficient m O f ∧
    ∀ κ, A κ = (randomString (κ ^ c + c)).map fun r x => f κ (r, x)

/-- Concrete security `T`. For large `κ`, the claim `P κ A ε` holds for the adversaries `A` of every size, polynomial or
not, with `ε = poly(size, κ) / T κ`. So it protects against sizes up to some power of `T κ`. The size is the number of
bits of advice and of coins that a polynomial-time machine is given. -/
def WithSecurity (O : Oracle) (T : ℕ → ℕ) (P : ℕ → Law (α → β) → ℝ → Prop) : Prop :=
  ∀ g : ℕ × BitString × BitString × α → β, PolyTimeWith O g → ∃ c : ℕ, ∀ᶠ κ : ℕ in Filter.atTop, ∀ advice coins,
    P κ ((randomString coins).map fun r x => g (κ, advice, r, x)) ((advice.length + coins + κ : ℝ) ^ c / T κ)

end

/-! ## Protocols -/

abbrev Party := Bool
abbrev alice : Party := false
abbrev bob : Party := true

/-- What a party has seen. The answers to its queries are left out, since whoever has the oracle can recompute them. -/
structure View where
  input : BitString
  tape : BitString
  messages : List BitString

instance : Coded View :=
  .comap (fun v : View => (v.input, v.tape, v.messages)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

/-- A protocol at one security parameter, with outputs in `Z`. A round is one message. -/
structure Protocol (Z : Type) where
  rounds : ℕ
  /-- The length of each random tape, and the greatest length of a message. -/
  length : ℕ
  say : Party → View → BitString
  output : Party → View → Z

/-- A party's next message as a function of the messages so far, or `none` if it quits. -/
abbrev Strategy := List BitString → Option BitString

namespace Protocol
variable {Z : Type}

/-- Every part of the protocol is efficient. In particular `rounds` and `length` are polynomially bounded, since they
are computed in unary. -/
structure IsEfficient [Coded Z] (m : Model) (O : Oracle) (P : ℕ → Protocol Z) : Prop where
  rounds : Efficient m O fun κ (_ : Unit) => (P κ).rounds
  length : Efficient m O fun κ (_ : Unit) => (P κ).length
  say : Efficient m O fun κ (x : Party × View) => (P κ).say x.1 x.2
  output : Efficient m O fun κ (x : Party × View) => (P κ).output x.1 x.2

variable (P : Protocol Z)

def honest (p : Party) (input tape : BitString) : Strategy := fun t => some (P.say p ⟨input, tape, t⟩)

/-- One more round. The parties take turns, starting with Alice, and nothing is sent once a party has quit. -/
def extend (A B : Strategy) (t : List BitString) : List BitString :=
  match if t.length % 2 = 0 then A t else B t with
  | some m => t ++ [m.take P.length]
  | none => t

def transcript (A B : Strategy) : List BitString := (P.extend A B)^[P.rounds] []

/-- The final views of Alice and Bob in an honest execution on the inputs `x` and `y`. -/
def views (x y : BitString) : Law (View × View) :=
  ((randomString P.length).prod (randomString P.length)).map fun r =>
    let t := P.transcript (P.honest alice x r.1) (P.honest bob y r.2)
    (⟨x, r.1, t⟩, ⟨y, r.2, t⟩)

/-- Their outputs. -/
def outputs (x y : BitString) : Law (Z × Z) := (P.views x y).map fun v => (P.output alice v.1, P.output bob v.2)

end Protocol
end EvaluationWithoutOT
