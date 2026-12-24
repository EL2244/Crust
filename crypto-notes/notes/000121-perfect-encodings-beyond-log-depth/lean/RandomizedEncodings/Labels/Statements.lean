import RandomizedEncodings.Labels.Definitions

/-! # Three results on the way to the theorem -/

noncomputable section

namespace RandomizedEncodings

open Complexity Filter

/-- **Proposition 8.3.** A long key for any sum `ψ` of `N` predicates can be replaced by labels of the symbols of a
family that represents them, at a rate polylogarithmic in `N`.

(a) With public state the encoding is linear, the list of symbols does not depend on `ψ`, and the entries of the
decoder's matrix have small depth in the symbols. (b) The same rate is possible without public state. -/
def LongSums : Prop :=
  ∃ C : ℕ, ∀ (Y Ω : Type) [Fintype Ω] (n r N : ℕ) (q : Ω → Y → F2) (v : Fin N → Y → F2),
    1 ≤ n → 1 ≤ r → 1 ≤ N → IsFamily q n r v →
    let p := C * r ^ 4 * Nat.log 2 (2 * N) ^ 2
    (∃ B, 1 ≤ B ∧ B ≤ 2 ^ (n * p) ∧ ∃ m' ≤ p * B, ∃ ω : Fin m' → Ω, ∀ ψ ∈ Submodule.span F2 (Set.range v),
      ∃ (E : LabelEncoding (fun _ : Fin B => ψ) fun j => q (ω j)) (M : Y → Matrix (Fin B) (Fin m') F2),
        IsLinearMap F2 E.encoder ∧ (∀ y, E.decoder y = (M y).mulVec) ∧
        ∀ i j, HasDepth (Set.range q) (n * p) fun y => M y i j) ∧
    ∃ B, 1 ≤ B ∧ B ≤ 2 ^ (n * p) ∧ ∀ ψ ∈ Submodule.span F2 (Set.range v),
      Replaceable (fun _ : Fin B => ψ) (Set.range q) (p * B) (n * p)

/-- **Proposition 9.4: long keys grow slowly.** For a circuit of size `2 ^ d` and depth `d`, a key of length
`2 ^ poly(d)` for the output can be replaced by labels of linear forms from a fixed list of length `2 ^ poly(d)`, with
rate and depth `poly(d)`. -/
def SmallCircuits : Prop :=
  ∃ C : ℕ, ∀ d ≥ 2, ∀ ℓ ≤ 2 ^ d, ∃ Z : Finset (Str ℓ → F2), ↑Z ⊆ linearForms ℓ ∧ Z.card ≤ 2 ^ d ^ C ∧
    ∀ f : Str ℓ → Str 1, HasSizeDepth f (2 ^ d) (d : ℕ) →
      ∃ B, 1 ≤ B ∧ B ≤ 2 ^ d ^ C ∧ Replaceable (fun _ : Fin B => outputBit f 0) Z (d ^ C * B) (d ^ C)

/-- **Theorem 7.7.** For a circuit of size `2 ^ u` and depth `u ^ (1 + c)`, at most `u ^ δ` steps of depth `u` lead from
the outputs to linear forms in the input. Their paddings are `2 ^ O(u)`, and the product of their rates is at most
`2 ^ u`. The paper takes `δ = 0.01`. -/
def FewSteps : Prop :=
  ∀ δ > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ c < δ ∧ ∃ C : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (ℓ k : ℕ) (f : Str ℓ → Str k),
    HasSizeDepth f (2 ^ u) ((u : ℝ) ^ (1 + c)) →
    ∃ (r : ℕ) (S : ℕ → Set (Str ℓ → F2)) (ρ : ℕ → ℕ), 1 ≤ r ∧ (r : ℝ) ≤ (u : ℝ) ^ δ ∧
      S r = Set.range (outputBit f) ∧ S 0 ⊆ linearForms ℓ ∧
      (∀ i < r, 1 ≤ ρ i ∧ HasStep (ρ i) (2 ^ (C * u)) u (S (i + 1)) (S i)) ∧
      ∏ i ∈ Finset.range r, ρ i ≤ 2 ^ u

end RandomizedEncodings
