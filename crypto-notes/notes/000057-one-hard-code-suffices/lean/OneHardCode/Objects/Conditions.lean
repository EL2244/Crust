import OneHardCode.Objects.Masks
import OneHardCode.Objects.MinRank
import OneHardCode.Rules.Scale

/-! # What the ring is built from, and what Step 2 proves

The size parameter is `2 ^ s`. -/

noncomputable section
namespace OneHardCode
open Complexity Cryptography

/-- A number that is `2 ^ o(s)`, even after it is raised to any power of `log log s`. -/
def few (s : ℕ) : ℕ := 2 ^ (s / (Nat.log 2 s).sqrt)

/-- The number of segments in a short key. Each has `s` bits. -/
def segments (s : ℕ) : ℕ := Nat.log 2 (Nat.log 2 s)

/-- **Long codes with few errors.** Syndromes of few errors mask strings of any feasible length. -/
def LongCodes : Prop := ∀ C : ℕ, ∃ C' : ℕ, Negligibly fun s => Masks (2 ^ (C' * s)) (2 ^ (C * s)) (few s)

/-- Any family of `Q` matrices can be hidden as the sum of at most `w` out of `n` public families, up to rank `r` in each member. -/
def SparsePad (Q l n w r : ℕ) (ε : ℝ) : Prop :=
  Hides ε fun (U : Fin Q → Square l) (Ξ : Fin n → Fin Q → Square l) =>
    ∃ e, hammingNorm e ≤ w ∧ ∀ q, (U q + codeword Ξ e q).rank ≤ r

/-- **The condition (Sparse-pad).** The length of the list does not depend on the number of members or on their size. -/
def SparsePads : Prop :=
  ∃ χ : ℕ, ∀ C : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, Negligibly fun s ε =>
    ∀ l, A₀ * s ≤ l → l ≤ A * s → SparsePad (2 ^ (C * s)) l (2 ^ (χ * s)) (few s + 1) (2 ^ (l - s)) ε

/-- A formula of sums and products with at most `n` leaves computes `f`. A leaf is an affine function. -/
inductive Formula {X : Type} [AddCommGroup X] : (X → F2) → ℕ → Prop
  | leaf {f} : Affine f → Formula f 1
  | add {f g m n} : Formula f m → Formula g n → Formula (fun x => f x + g x) (m + n)
  | mul {f g m n} : Formula f m → Formula g n → Formula (fun x => f x * g x) (m + n)
  | mono {f m n} : Formula f m → m ≤ n → Formula f n

/-- There is a one-time cipher with keys of `k` bits and messages of `ℓ` bits, each of which a formula of this size decrypts. -/
def FormulaCipher (k ℓ size : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : Space) (decrypt : Fin ℓ → P × Str k → F2), (∀ i, Formula (decrypt i) size) ∧
    Hides ε fun (message : Str ℓ) (ciphertext : P) => ∃ key, ∀ i, decrypt i (ciphertext, key) = message i

/-- **The condition (Short-key),** for messages that are long enough to list the errors of a long code. -/
def ShortKeys : Prop := ∃ C : ℕ, Negligibly fun s => FormulaCipher (segments s * s) (few s ^ 2) (few s ^ C)

/-- A uniform list of `n` matrices looks the same if one appends the sum of at most `w` of them and of noise of rank at most `r`.
The summands and the noise are chosen independently of the list. -/
def PlantedList (l n w r : ℕ) (ε : ℝ) : Prop :=
  ∃ relation : Law (Str n × Square l), (∀ F ∈ relation.support, hammingNorm F.1 ≤ w ∧ F.2.rank ≤ r) ∧
    Pseudorandom ε ((unif (Fin n → Square l)).prod relation) (fun p => p.1) fun p => codeword p.1 p.2.1 + p.2.2

/-- **What the ring and the garbling prove.** A planted relation of length `2 ^ o(s)` is hard to detect. -/
def PlantedLists : Prop :=
  ∃ χ A₀ : ℕ, ∀ A ≥ A₀, ∀ M > 0,
    Negligibly fun s => PlantedList ((A + 1) * s) (2 ^ (χ * s)) (2 ^ (s / M)) (2 ^ (A * s + s / M))

end OneHardCode
