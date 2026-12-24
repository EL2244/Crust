import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.KeyAgreement
import WhiteBox.Definitions.Settings

/-!
# Key agreement, oblivious transfer and encryption (start of Section 5)

`Protocol` and `Encryption` are the shared library's. Here coins, messages and keys are plain strings, and the agreed key and
the plaintext are single bits.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Function

/-! ## Key agreement -/

section
variable {a b m : ℕ → ℕ} (s : Setting) (P : ∀ t, Protocol (Str (a t)) (Str (b t)) (Str (m t)) F2)

/-- Each party's secret is its string of fair coins, and each of its steps takes polynomial time. -/
structure IsEfficientProtocol : Prop where
  coins : ∀ t, (P t).secretA = unif _ ∧ (P t).secretB = unif _
  sizes : PolyTime fun t => (a t, b t, m t, (P t).messages)
  sayA : s.Deterministic fun t => uncurry (P t).sayA
  sayB : s.Deterministic fun t => uncurry (P t).sayB
  keyA : s.Deterministic fun t => uncurry (P t).keyA
  keyB : s.Deterministic fun t => uncurry (P t).keyB

/-- The parties almost always output the same bit, and it is pseudorandom given the messages. -/
structure IsKeyAgreement : Prop where
  efficient : IsEfficientProtocol s P
  correct : Negligible fun t => (P t).error
  secure : s.Pseudorandom fun t => (P t).session

end

/-! ## Oblivious transfer -/

/-- The sender has two bits `μ 0`, `μ 1` and `a` coins. The receiver has a bit `σ` and `b` coins. They send messages of `m`
bits in turn, starting with the sender. Each step depends on the party's input, its coins and the messages so far. -/
structure Transfer (a b m : ℕ) where
  messages : ℕ
  sender : (F2 → F2) → Str a → List (Str m) → Str m
  receiver : F2 → Str b → List (Str m) → Str m
  output : F2 → Str b → List (Str m) → F2

namespace Transfer
variable {a b m : ℕ} (T : Transfer a b m) (μ : F2 → F2) (σ : F2)

/-- The protocol on given inputs. Its error is the probability that the receiver does not output `μ σ`. -/
def run : Protocol (Str a) (Str b) (Str m) F2 where
  secretA := unif _
  secretB := unif _
  messages := T.messages
  sayA := T.sender μ
  sayB := T.receiver σ
  keyA _ _ := μ σ
  keyB := T.output σ

/-- The sender's coins and all the messages. -/
def senderView : Law (Str a × (Fin T.messages → Str m)) :=
  (unif (Str a × Str b)).map fun (x, y) => (x, (T.run μ σ).view x y)

/-- The receiver's coins and all the messages. -/
def receiverView : Law (Str b × (Fin T.messages → Str m)) :=
  (unif (Str a × Str b)).map fun (x, y) => (y, (T.run μ σ).view x y)

end Transfer

/-- Oblivious transfer for semi-honest parties: the view of each can be simulated from its input and output. -/
structure IsTransfer {a b m : ℕ → ℕ} (s : Setting) (T : ∀ t, Transfer (a t) (b t) (m t)) : Prop where
  efficient : ∀ μ σ, IsEfficientProtocol s fun t => (T t).run μ σ
  correct : ∀ μ σ, Negligible fun t => ((T t).run μ σ).error
  sender : ∃ simulate : ∀ t, (F2 → F2) → Law (Str (a t) × (Fin (T t).messages → Str (m t))), s.Randomized simulate ∧
    ∀ μ σ, s.Indistinguishable (fun t => (T t).senderView μ σ) fun t => simulate t μ
  receiver : ∃ simulate : ∀ t, F2 × F2 → Law (Str (b t) × (Fin (T t).messages → Str (m t))), s.Randomized simulate ∧
    ∀ μ σ, s.Indistinguishable (fun t => (T t).receiverView μ σ) fun t => simulate t (σ, μ σ)

/-! ## Encryption -/

/-- Public-key encryption of one bit that is secure against chosen plaintexts: given the public key, an encryption of 0 looks
like an encryption of 1. -/
structure IsEncryption {pk sk c : ℕ → ℕ} (s : Setting) (E : ∀ t, Encryption (Str (pk t)) (Str (sk t)) F2 (Str (c t))) :
    Prop where
  sizes : PolyTime fun t => (pk t, sk t, c t)
  gen : s.Randomized fun t (_ : Unit) => (E t).gen
  enc : s.Randomized fun t => uncurry (E t).enc
  dec : s.Deterministic fun t => uncurry (E t).dec
  correct : ∃ ε, Negligible ε ∧ ∀ t, (E t).Correct (ε t)
  secure : s.Indistinguishable (fun t => (E t).view fun _ => 0) fun t => (E t).view fun _ => 1

/-! ## What exists in a setting -/

namespace Setting
variable (s : Setting)

def HasKeyAgreement : Prop :=
  ∃ (a b m : ℕ → ℕ) (P : ∀ t, Protocol (Str (a t)) (Str (b t)) (Str (m t)) F2), IsKeyAgreement s P

def HasTransfer : Prop := ∃ (a b m : ℕ → ℕ) (T : ∀ t, Transfer (a t) (b t) (m t)), IsTransfer s T

def HasEncryption : Prop :=
  ∃ (pk sk c : ℕ → ℕ) (E : ∀ t, Encryption (Str (pk t)) (Str (sk t)) F2 (Str (c t))), IsEncryption s E

def HasOneWayFunction : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ t, Str t → Str (m t)), PolyTime m ∧ s.Deterministic f ∧
    ∀ A : ∀ t, Str (m t) → Law (Str t), s.Adversary A →
      Negligible fun t => (unif (Str t)).ex fun x => (A t (f t x)).pr (f t · = f t x)

end Setting
end WhiteBox
