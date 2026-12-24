import Foundations.Notions.Agreement
import Foundations.Notions.Kdm

/-! # Public-key encryption of strings and the chosen-ciphertext game -/

noncomputable section
namespace Notions
open Crypto Fin Filter

/-- Public-key encryption of `μ t`-bit strings, where the coins of key generation serve as the secret key.
The first bit output by decryption tells whether the ciphertext is accepted. -/
structure StringEncryption (μ : ℕ → ℕ) : Type where
  (coins keyLen encCoins ctLen : ℕ → ℕ)
  key : Algorithm coins keyLen
  enc : Algorithm (keyLen + μ + encCoins) ctLen
  dec : Algorithm (coins + ctLen) (1 + μ)

namespace StringEncryption
variable {μ : ℕ → ℕ} (E : StringEncryption μ)

/-- The encryption of `m` with key coins `ρ` and encryption coins `r`. -/
def ct (t : ℕ) (m : Bits (Fin (μ t))) (ρ : Bits (Fin (E.coins t))) (r : Bits (Fin (E.encCoins t))) :
    Bits (Fin (E.ctLen t)) := E.enc t (append (append (E.key t ρ) m) r)

/-- The type of decryption oracles. -/
abbrev Oracle (t : ℕ) : Type := Bits (Fin (E.ctLen t)) → Bits (Fin (1 + μ t))

/-- The probability that `A` accepts in the following game. `M` gets the key, may ask for the decryption of
any string, and outputs two messages and a state. `A` gets the state and an encryption `c` of message
number `b`, and may ask for the decryption of any string other than `c`; the query `c` is answered by 0. -/
noncomputable def accept (t σ : ℕ) (M : E.Oracle t → Bits (Fin (E.keyLen t)) → Bits (Fin 2 × Fin (μ t) ⊕ Fin σ))
    (A : E.Oracle t → Bits (Fin σ ⊕ Fin (E.ctLen t)) → Bits Unit) (b : Fin 2) : ℚ :=
  prob fun (ρ, r) =>
    let y := M (fun q => E.dec t (append ρ q)) (E.key t ρ)
    let c := E.ct t (fun j => y (.inl (b, j))) ρ r
    A (fun q => if q = c then 0 else E.dec t (append ρ q)) (Sum.elim (fun j => y (.inr j)) c) = 1

end StringEncryption

end Notions
