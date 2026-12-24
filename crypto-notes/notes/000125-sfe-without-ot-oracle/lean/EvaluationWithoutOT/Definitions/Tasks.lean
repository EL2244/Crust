import EvaluationWithoutOT.Definitions.Model
import Shared.Cryptography.Definitions.Levels

/-! # Key agreement, oblivious transfer, secure evaluation and coin tossing (Sections 5.2 to 5.4) -/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Filter
open Cryptography (Negligible)

variable {α : Type}

/-- The probability that `A` guesses the bit from what comes with it, minus 1/2. -/
def guessingAdvantage (A : Law (α → Bool)) (μ : Law (α × Bool)) : ℝ :=
  (A.ex fun a => μ.pr fun x => a x.1 = x.2) - 1 / 2

def distinguishingAdvantage (D : Law (α → Bool)) (μ ν : Law α) : ℝ :=
  |D.ex fun d => μ.pr (d · = true) - ν.pr (d · = true)|

/-- `ε` is below each inverse polynomial infinitely often. We let the good values of `κ` depend on the adversary and on
the polynomial. This is weaker than the paper's infinitely-often security, so that ruling it out says more. -/
def OftenNegligible (ε : ℕ → ℝ) : Prop := ∀ c : ℕ, ∃ᶠ κ : ℕ in atTop, ε κ ≤ 1 / (κ : ℝ) ^ c

/-! ## Key agreement and oblivious transfer -/

/-- The larger of the error in agreeing on a bit and Eve's advantage in guessing Bob's bit from the messages. -/
def Protocol.agreementFailure (P : Protocol Bool) (eve : Law (List BitString → Bool)) : ℝ :=
  max ((P.outputs [] []).pr fun k => k.1 ≠ k.2)
    (guessingAdvantage eve ((P.views [] []).map fun v => (v.2.messages, P.output bob v.2)))

/-- `P` is an infinitely-often secure key agreement. -/
def IsKeyAgreement (m : Model) (O : Oracle) (P : ℕ → Protocol Bool) : Prop :=
  ∀ eve, EfficientAdversary m O eve → OftenNegligible fun κ => (P κ).agreementFailure (eve κ)

/-- An execution in which Alice has the bits `s false` and `s true`, and Bob has the choice `c`. -/
structure Transfer where
  s : Bool → Bool
  c : Bool
  aliceView : View
  bobView : View

/-- An honest execution on uniform inputs. -/
def Protocol.transfer (P : Protocol Bool) : Law Transfer :=
  (unif (Bool → Bool)).bind fun s => (unif Bool).bind fun c =>
    (P.views [s false, s true] [c]).map fun v => ⟨s, c, v.1, v.2⟩

/-- The largest of: the probability that Bob does not output the bit he chose, Alice's advantage in guessing his
choice, and Bob's advantage in guessing the other bit. -/
def Protocol.transferFailure (P : Protocol Bool) (A B : Law (View → Bool)) : ℝ :=
  max (P.transfer.pr fun t => P.output bob t.bobView ≠ t.s t.c)
    (max (guessingAdvantage A (P.transfer.map fun t => (t.aliceView, t.c)))
      (guessingAdvantage B (P.transfer.map fun t => (t.bobView, t.s !t.c))))

/-- `P` is an infinitely-often secure oblivious transfer for semi-honest parties. -/
def IsOT (m : Model) (O : Oracle) (P : ℕ → Protocol Bool) : Prop :=
  ∀ A B, EfficientAdversary m O A → EfficientAdversary m O B →
    OftenNegligible fun κ => (P κ).transferFailure (A κ) (B κ)

/-- There is no key agreement relative to `O`, in either model, even infinitely often. -/
def NoKeyAgreement (O : Oracle) : Prop := ∀ m P, Protocol.IsEfficient m O P → ¬IsKeyAgreement m O P

/-- There is no oblivious transfer relative to `O`, in either model, even infinitely often. -/
def NoOT (O : Oracle) : Prop := ∀ m P, Protocol.IsEfficient m O P → ¬IsOT m O P

/-! ## Evaluating a table -/

/-- No 2 × 2 submatrix has exactly three equal entries. -/
def NoEmbeddedOR {X Y Z : Type} (f : X → Y → Z) : Prop :=
  ∀ x y x' y', f x' y = f x y → f x y' = f x y → f x' y' = f x y

/-- Kushilevitz's table, whose five tiles form a pinwheel. -/
def kushilevitz : Fin 3 → Fin 3 → ℕ := ![![0, 0, 1], ![3, 4, 1], ![3, 2, 2]]

section
variable {a b : ℕ}

/-- Both parties always output `f x y`. -/
def Protocol.Computes (P : Protocol ℕ) (f : Fin a → Fin b → ℕ) : Prop :=
  ∀ x y, P.outputs (encode x) (encode y) = .pure (f x y, f x y)

/-- Security against semi-honest parties (Definition 5.2). From the view of one party, `D` cannot tell apart two inputs
of the other party that give the same output. -/
def Protocol.Hides (P : Protocol ℕ) (f : Fin a → Fin b → ℕ) (D : Law (View → Bool)) (ε : ℝ) : Prop :=
  let views (x : Fin a) (y : Fin b) := P.views (encode x) (encode y)
  (∀ x y y', f x y = f x y' → distinguishingAdvantage D ((views x y).map (·.1)) ((views x y').map (·.1)) ≤ ε) ∧
  (∀ x x' y, f x y = f x' y → distinguishingAdvantage D ((views x y).map (·.2)) ((views x' y).map (·.2)) ≤ ε)

/-- `P` is a uniform protocol for `f` with at most `R κ` rounds. For large `κ` it has no error, and non-uniform
adversaries have negligible advantage. -/
structure SecurelyEvaluates (O : Oracle) (R : ℕ → ℕ) (P : ℕ → Protocol ℕ) (f : Fin a → Fin b → ℕ) : Prop where
  efficient : Protocol.IsEfficient .uniform O P
  rounds : ∀ κ, (P κ).rounds ≤ R κ
  correct : ∀ᶠ κ in atTop, (P κ).Computes f
  secure : ∀ D, EfficientAdversary .nonuniform O D → ∀ c : ℕ, ∀ᶠ κ : ℕ in atTop, (P κ).Hides f (D κ) (1 / (κ : ℝ) ^ c)

end

/-! ## Tossing a coin -/

/-- In an honest execution the outputs are equal and uniform, up to a negligible statistical distance. -/
def TossesCoin (P : ℕ → Protocol Bool) : Prop :=
  Negligible fun κ => statDist ((P κ).outputs [] []) (law fun b : Bool => (b, b))

/-- The output of the honest party `p`, with the tape `r`, when the other party plays the strategy `C`. -/
def Protocol.outputAgainst (P : Protocol Bool) (p : Party) (C : Strategy) (r : BitString) : Bool :=
  P.output p ⟨[], r, if p = alice then P.transcript (P.honest p [] r) C else P.transcript C (P.honest p [] r)⟩

/-- The bias that a cheater, who may send anything and may quit, gives to the output of the honest party `p`. -/
def Protocol.bias (P : Protocol Bool) (p : Party) (cheater : Law Strategy) : ℝ :=
  |(cheater.ex fun C => (randomString P.length).pr (P.outputAgainst p C · = true)) - 1 / 2|

/-- A fail-stop cheater in the place of `p` follows the protocol until `quits` tells it, from its view, to stop. -/
def Protocol.failStop (P : Protocol Bool) (p : Party) (quits : View → Bool) : Law Strategy :=
  (randomString P.length).map fun r t => if quits ⟨[], r, t⟩ then none else P.honest p [] r t

/-- `P` is a uniform coin-tossing protocol with at most `R κ` rounds. -/
structure IsCoinToss (O : Oracle) (R : ℕ → ℕ) (P : ℕ → Protocol Bool) : Prop where
  efficient : Protocol.IsEfficient .uniform O P
  rounds : ∀ κ, (P κ).rounds ≤ R κ
  tosses : TossesCoin P

/-- Moreover, the honest outputs are equal and exactly uniform for every `κ`, as in the definition of Haitner,
Makriyannis and Omri. -/
structure IsExactCoinToss (O : Oracle) (R : ℕ → ℕ) (P : ℕ → Protocol Bool) : Prop extends IsCoinToss O R P where
  exact : ∀ κ, (P κ).outputs [] [] = law fun b : Bool => (b, b)

/-- Every efficient non-uniform cheater achieves a bias of at most `β κ`, for all large `κ`. -/
def BiasAtMost (O : Oracle) (P : ℕ → Protocol Bool) (β : ℕ → ℝ) : Prop :=
  ∀ p C, EfficientAdversary .nonuniform O C → ∀ᶠ κ in atTop, (P κ).bias p (C κ) ≤ β κ

/-- What a fully black-box construction of OT from coin tossing with `R` rounds and bias `β` would give. For any box
`coin` that implements the coin toss there is an OT protocol that uses only this box, and any box `attacker` that helps
to break the OT also helps to bias the coin. This asks less than the definition of Reingold, Trevisan and Vadhan, since
the construction and the reduction may depend on the boxes, and need to work only for coin tosses without error. -/
def BlackBoxOTFromCoin (m : Model) (R : ℕ → ℕ) (β : ℕ → ℝ) : Prop :=
  ∀ coin P, IsExactCoinToss coin R P → ∃ ot, Protocol.IsEfficient m coin ot ∧
    ∀ attacker, BiasAtMost (join coin attacker) P β → IsOT m (join coin attacker) ot

end EvaluationWithoutOT
