import OTThreshold.Definitions.Protocols

/-!
# Oblivious transfer against efficient semi-honest parties

Attackers are uniform and run in probabilistic polynomial time (`PPT`). Security is relative to a set `I` of security
parameters, which is the same for all attackers.
-/

noncomputable section
namespace OTThreshold
open Complexity Filter
open Cryptography (PPT)

/-- `∀ᶠ κ in along I, …` means "for all large `κ` in `I`". -/
def along (I : Set ℕ) : Filter ℕ := atTop ⊓ 𝓟 I

/-- For every `c`, the product `κ ^ c * x κ` tends to zero along `I`. -/
def NegligibleOn (I : Set ℕ) (x : ℕ → ℝ) : Prop := Asymptotics.SuperpolynomialDecay (along I) (fun κ : ℕ => (κ : ℝ)) x

/-- Every PPT algorithm guesses the bit from the view with a probability that is negligibly close to a half. -/
def Hidden (I : Set ℕ) {V : ℕ → Type} [∀ κ, Coded (V κ)] (μ : ∀ κ, Law (V κ × F2)) : Prop :=
  ∀ D : ∀ κ, V κ → Law F2, PPT D → NegligibleOn I fun κ => ((μ κ).ex fun p => (D κ p.1).pr (· = p.2)) - 1 / 2

/-- On `I`, the views and outputs `S` are those of a correct and secure random OT (Definition 9.2). -/
structure IsOTOn (I : Set ℕ) (S : ℕ → Source Sent Received) [∀ κ, Coded (S κ).ViewA] [∀ κ, Coded (S κ).ViewB] : Prop where
  sender : Hidden I fun κ => (S κ).forSender
  receiver : Hidden I fun κ => (S κ).forReceiver
  error : NegligibleOn I fun κ => (S κ).error

def OTExistsOn (I : Set ℕ) : Prop := ∃ π : ℕ → Protocol Sent Received, IsPPT π ∧ IsOTOn I fun κ => (π κ).source

def OTExists : Prop := OTExistsOn Set.univ

/-- Infinitely-often OT exists. -/
def IoOTExists : Prop := ∃ I : Set ℕ, I.Infinite ∧ OTExistsOn I

end OTThreshold
