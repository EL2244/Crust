import QuantumEvenMansour.Basic.Paths

/-! # The attacker's state as a function of the permutations

The proof keeps little of an attacker. In the Fourier basis of the response register, a query multiplies each amplitude by
a sign that depends on one value of one permutation. Everything else that the attacker does is a linear contraction.
So each estimate can be made for one amplitude at a time, and that is a real function of the permutations. -/

noncomputable section
namespace QuantumEvenMansour
open Equiv Finset Matrix
open Fintype (card)
open scoped BigOperators
variable {ρ X ι κ : Type}

/-- A query. In the basis state `i` it asks for the point `x i`, and multiplies by `φ i` of the answer. -/
def query (x : ι → Point ρ X) (φ : ι → X → ℝ) (ψ : (ρ → Perm X) → ι → ℝ) : (ρ → Perm X) → ι → ℝ :=
  fun P i => φ i (answer P (x i)) * ψ P i

/-- The states that can be prepared with at most `t` queries. -/
inductive Computable : (t : ℕ) → {ι : Type} → [Fintype ι] → ((ρ → Perm X) → ι → ℝ) → Prop
  | start (t : ℕ) {ι : Type} [Fintype ι] (v : ι → ℝ) : sqLen v ≤ 1 → Computable t fun _ => v
  | map {t : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {ψ : (ρ → Perm X) → ι → ℝ} (M : Matrix κ ι ℝ) :
    IsContraction M → Computable t ψ → Computable t fun P => M *ᵥ ψ P
  | query {t : ℕ} {ι : Type} [Fintype ι] {ψ : (ρ → Perm X) → ι → ℝ} (x : ι → Point ρ X) (φ : ι → X → ℝ) :
    (∀ i y, |φ i y| ≤ 1) → Computable t ψ → Computable (t + 1) (query x φ ψ)

variable [Fintype X] [DecidableEq X]

/-! ## Classical queries

In the Q1 model the state has a component for each transcript `τ`. A transcript is a set of entries of the inverse of the
cipher, which the paper calls round 0: its inputs are ciphertexts and its outputs are plaintexts. -/

/-- A classical query to a lazily sampled permutation. The basis states `inr i` ask for the new point `x i`, and each
possible answer `y` gets the amplitude 1 / √N. The basis states `inl i` ask nothing. -/
def classicalQuery (x : κ → Bool × X) (v : Table X → ι ⊕ κ → ℝ) (τ : Table X) : ι ⊕ κ × X → ℝ
  | .inl i => v τ (.inl i)
  | .inr (i, y) =>
    if IsMatching τ ∧ entry (x i) y ∈ τ then v (τ.erase (entry (x i) y)) (.inr i) / √(card X) else 0

/-- The states that can be prepared with at most `t` queries of the two kinds together. -/
inductive ComputableQ1 : (t : ℕ) → {ι : Type} → [Fintype ι] → (Table X → (ρ → Perm X) → ι → ℝ) → Prop
  | start (t : ℕ) {ι : Type} [Fintype ι] (v : ι → ℝ) :
    sqLen v ≤ 1 → ComputableQ1 t fun τ _ => if τ = ∅ then v else 0
  | map {t : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {ψ : Table X → (ρ → Perm X) → ι → ℝ} (M : Table X → Matrix κ ι ℝ) :
    (∀ τ, IsContraction (M τ)) → ComputableQ1 t ψ → ComputableQ1 t fun τ P => M τ *ᵥ ψ τ P
  | query {t : ℕ} {ι : Type} [Fintype ι] {ψ : Table X → (ρ → Perm X) → ι → ℝ} (x : ι → Point ρ X) (φ : ι → X → ℝ) :
    (∀ i y, |φ i y| ≤ 1) → ComputableQ1 t ψ → ComputableQ1 (t + 1) fun τ => query x φ (ψ τ)
  | classical {t : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {ψ : Table X → (ρ → Perm X) → ι ⊕ κ → ℝ} (x : κ → Bool × X) :
    ComputableQ1 t ψ → ComputableQ1 (t + 1) fun τ P => classicalQuery x (ψ · P) τ

/-! ## The two arrangements of rounds to which every model is reduced

Both definitions say that √p_real ≤ √p_ideal + δ. The attacker accepts with probability ‖`M K` ψ‖². -/

variable [AddCommGroup X] {Key : Type} [Fintype Key] [Nonempty Key]

/-- With `q` queries, the rounds of two segments look uniform even when they are conditioned to compute a given
permutation `E K`. -/
def TwoSegmentsSecure (k : Key → Bool → ℕ → X) (ℓ q : ℕ) (δ : ℝ) : Prop :=
  ∀ (E : Key → Perm X) (ι κ : Type) [Fintype ι] [Fintype κ] (ψ : (Bool × Fin ℓ → Perm X) → ι → ℝ)
    (M : Key → Matrix κ ι ℝ), Computable q ψ → (∀ K, IsContraction (M K)) →
    √(𝔼 K : Key, 𝔼 P : Bool × Fin ℓ → Perm X,
        if twoSegments (k K) P = E K then card (Perm X) * sqLen (M K *ᵥ ψ P) else 0) ≤
      √(𝔼 K : Key, 𝔼 P : Bool × Fin ℓ → Perm X, sqLen (M K *ᵥ ψ P)) + δ

/-- The squared length of the state `v`, given that the classical queries are answered by the cipher `E`. -/
def sqLenGiven [Fintype ι] (E : Perm X) (v : Table X → ι → ℝ) : ℝ :=
  ∑ τ : Table X, if Extends E⁻¹ τ then (card X : ℝ) ^ #τ * sqLen (v τ) else 0

/-- With `q` queries, of which those to the cipher are classical, `r` rounds look like a random permutation. -/
def CycleSecure (k : Key → ℕ → X) (r q : ℕ) (δ : ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ψ : Table X → (Fin r → Perm X) → ι → ℝ) (M : Key → Matrix κ ι ℝ),
    ComputableQ1 q ψ → (∀ K, IsContraction (M K)) →
    √(𝔼 K : Key, 𝔼 P : Fin r → Perm X,
        sqLenGiven (Equiv.addRight (k K r) * segment (k K) P) fun τ => M K *ᵥ ψ τ P) ≤
      √(𝔼 K : Key, 𝔼 P : Fin r → Perm X, 𝔼 E : Perm X, sqLenGiven E fun τ => M K *ᵥ ψ τ P) + δ

theorem TwoSegmentsSecure.weaken {k : Key → Bool → ℕ → X} {ℓ q : ℕ} {δ δ' : ℝ} (h : TwoSegmentsSecure k ℓ q δ)
    (le : δ ≤ δ') : TwoSegmentsSecure k ℓ q δ' :=
  fun E ι κ _ _ ψ M run hM => (h E ι κ ψ M run hM).trans (add_le_add le_rfl le)

theorem CycleSecure.weaken {k : Key → ℕ → X} {r q : ℕ} {δ δ' : ℝ} (h : CycleSecure k r q δ) (le : δ ≤ δ') :
    CycleSecure k r q δ' :=
  fun ι κ _ _ ψ M run hM => (h ι κ ψ M run hM).trans (add_le_add le_rfl le)

end QuantumEvenMansour
