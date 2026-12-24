import Shared.Complexity.Definitions.Netlist
import Shared.Cryptography.Definitions.Algorithms

/-! # Secret-key functional encryption (Definition 12.2) -/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-- A scheme for messages of `τ` bits and circuits with `τ` gates and one output. The owner of a master key in `MK` issues
functional keys in `FK` and ciphertexts in `C`. -/
structure FunctionalEncryption (τ : ℕ) (MK FK C : Type) where
  setup : Law MK
  keyGen : MK → Gates (Fin τ) Unit τ → Law FK
  enc : MK → Str τ → Law C
  dec : FK → C → F2

namespace FunctionalEncryption
variable {τ : ℕ} {MK FK C : Type} (F : FunctionalEncryption τ MK FK C)

/-- A key for `f` always decrypts an encryption of `x` to `f x`. -/
def Correct : Prop :=
  ∀ k ∈ F.setup.support, ∀ f x, ∀ fk ∈ (F.keyGen k f).support, ∀ c ∈ (F.enc k x).support, F.dec fk c = f.run x ()

/-- Keys for all the circuits `f i` and encryptions of all the messages `x j`, under one random master key. -/
def view {m n : ℕ} (f : Fin m → Gates (Fin τ) Unit τ) (x : Fin n → Str τ) : Law ((Fin m → FK) × (Fin n → C)) :=
  F.setup.bind fun k => (Law.pi fun i => F.keyGen k (f i)).prod (Law.pi fun j => F.enc k (x j))

/-- Weakly selective security for `q` keys and `q` ciphertexts, against circuits of size `q`. Two lists of messages are
indistinguishable if none of the circuits tells them apart. -/
def Secure [Bits FK] [Bits C] (q : ℕ) (ε : ℝ) : Prop :=
  ∀ m ≤ q, ∀ n ≤ q, ∀ (f : Fin m → Gates (Fin τ) Unit τ) (x x' : Fin n → Str τ),
    (∀ i j, (f i).run (x j) = (f i).run (x' j)) → F.view f x ≈[q, ε] F.view f x'

end FunctionalEncryption

/-- **Collusion-resistant secret-key functional encryption** exists. One perfectly correct scheme, whose four algorithms
run in polynomial time, is secure for every number of keys and ciphertexts that the level `L` allows. -/
def FunctionalEncryptionExists (L : Level) : Prop :=
  ∃ (a b c : ℕ → ℕ) (F : ∀ τ, FunctionalEncryption τ (Str (a τ)) (Str (b τ)) (Str (c τ))),
    Samplable (fun τ => (F τ).setup) ∧ PPT (fun τ => Function.uncurry (F τ).keyGen) ∧
      PPT (fun τ => Function.uncurry (F τ).enc) ∧ Efficient (fun τ => Function.uncurry (F τ).dec) ∧
      (∀ τ, (F τ).Correct) ∧ L fun τ => (F τ).Secure

end PathHiding
