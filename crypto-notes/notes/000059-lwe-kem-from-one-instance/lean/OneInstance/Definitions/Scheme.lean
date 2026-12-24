import OneInstance.Definitions.LWE
import Shared.Cryptography.Definitions.Encryption

/-!
# The encryption scheme and its eavesdroppers (Section 4)
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography Matrix

/-- The number of the sender's secret vectors. -/
abbrev ℓB : ℕ := 16

namespace Parameters
variable (P : Parameters)

/-- The number of secret vectors of both parties. -/
def ℓ : ℕ := P.ℓA + ℓB

/-- The number of bits in a message. -/
def m : ℕ := P.ℓA * ℓB

/-- The algorithm Sample attaches a uniform 30-bit number to each entry of `L`, sorts by these numbers, and chooses
uniform signs. The sort is stable, so in a tie the smaller entry goes first. -/
def sample : Law P.Pair := do
  let numbers ← unif (Fin (P.n + P.n) → Fin (2 ^ 30))
  let signs ← unif (Fin P.n ⊕ Fin P.n → Bool)
  let sorted := ((List.ofFn numbers).zip P.L).mergeSort fun a b => a.1 ≤ b.1
  pure (shuffle (1, signs) (P.pairOfList (sorted.map Prod.snd)))

/-- The factor that the ties in Sample cost. -/
def ρ : ℝ := ∏ i ∈ Finset.range (P.n + P.n), (1 + (i : ℝ) / 2 ^ 30)

/-- The matrix `A` and the vectors `y i`. -/
abbrev PublicKey := Matrix (Fin P.n) (Fin P.n) Zq × (Fin P.ℓA → Fin P.n → Zq)

/-- The secret vectors `(u i, v i)`. -/
abbrev SecretKey := Fin P.ℓA → P.Pair

/-- One bit for each pair of secret vectors, one from each party. -/
abbrev Message := Fin ℓB → Fin P.ℓA → Bool

/-- The vectors `z j` and `b j`. -/
abbrev Ciphertext := Fin ℓB → (Fin P.n → Zq) × (Fin P.ℓA → Zq)

/-- Construction 4.1, with a uniform matrix `A`. -/
def scheme : Encryption P.PublicKey P.SecretKey P.Message P.Ciphertext where
  gen := do
    let A ← unif (Matrix (Fin P.n) (Fin P.n) Zq)
    let key ← P.sample.iid (Fin P.ℓA)
    let u i := key i ∘ .inl
    let v i := key i ∘ .inr
    pure ((A, fun i => u i + A *ᵥ v i), key)
  enc := fun (A, y) μ => do
    let secret ← P.sample.iid (Fin ℓB)
    let x j := secret j ∘ .inl
    let w j := secret j ∘ .inr
    pure fun j => (x j + Aᵀ *ᵥ w j, fun i => y i ⬝ᵥ w j + if μ j i then 4096 else 0)
  dec key c := some fun j i =>
    let (z, b) := c j
    decide ((b i - z ⬝ᵥ (key i ∘ .inr)).val ∈ Finset.Icc 2048 6143)

/-- An eavesdropper receives the public key and one ciphertext, and outputs `N` guesses for the message. -/
abbrev Eavesdropper (N : ℕ) := P.PublicKey × P.Ciphertext → Law (Fin N → P.Message)

/-- The probability that some guess is right, for a uniform message. -/
def finds {N : ℕ} (E : P.Eavesdropper N) : ℝ :=
  (unif P.Message).ex fun μ => ((P.scheme.view fun _ => μ).bind E).pr fun guess => ∃ k, guess k = μ

end Parameters
end OneInstance
