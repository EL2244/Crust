import LogDepthKeys.Circuits.Depth

/-!
# Labels and the chain of decoders (Sections 2.2 and 7.2)

The reduction does not know the input `z`. It describes a bit that it cannot compute as a label `α ψ z + β`, by choosing
the pair `(α, β)`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix

variable {Z ι κ : Type}

/-- The labels of the predicates `ψ i` with the given pairs, at the state `z`. -/
def labels (ψ : ι → Z → F2) (pairs : ι → F2 × F2) (z : Z) : ι → F2 := fun i => (pairs i).1 * ψ i z + (pairs i).2

/-- The decoder `d` maps a uniform string to a uniform string. Given the pairs of labels of the `ψ i`, and with no
knowledge of the state, one can choose pairs whose labels of the `φ j` are a uniform preimage of those labels. -/
def IsLink [Finite ι] [Finite κ] (ψ : ι → Z → F2) (φ : κ → Z → F2) (d : (κ → F2) → ι → F2) : Prop :=
  ∃ preimage : (ι → F2) → Law (κ → F2),
    (law fun x => (d x, x)) = ((unif (ι → F2)).bind fun a => (preimage a).map fun x => (a, x)) ∧
    ∀ pairs, ∃ ν : Law (κ → F2 × F2), ∀ z, ν.map (labels φ · z) = preimage (labels ψ pairs z)

/-- `HasChain τ u n r ψ`: a chain of `r` links leads from the list `ψ` to a list of linear forms. Each list is repeated
`τ` times before the next link is attached. The decoders have depth `u`, and the lists have at most `2 ^ n` entries. -/
inductive HasChain {Z : Type} [Fintype Z] (τ u n : ℕ) : ℕ → ∀ {ι : Type} [Fintype ι], (ι → (Z → F2) → F2) → Prop
  | linear {ι : Type} [Fintype ι] {ψ : ι → (Z → F2) → F2} :
      Fintype.card ι ≤ 2 ^ n → (∀ i, ∃ c : Z → F2, ∀ z, ψ i z = c ⬝ᵥ z) → HasChain τ u n 0 ψ
  | link {r : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {ψ : ι → (Z → F2) → F2} {φ : κ → (Z → F2) → F2}
      {d : (κ → F2) → ι × Fin τ → F2} : Fintype.card ι ≤ 2 ^ n → IsLink (fun p : ι × Fin τ => ψ p.1) φ d →
      (∀ p, HasDepth (coords κ) u fun x => d x p) → HasChain τ u n r φ → HasChain τ u n (r + 1) ψ

theorem HasChain.mono [Fintype Z] [Fintype ι] {ψ : ι → (Z → F2) → F2} {τ u n k r : ℕ} (h : HasChain τ u n r ψ)
    (hu : u ≤ k) (hn : n ≤ k) : HasChain τ k k r ψ := by
  have more := Nat.pow_le_pow_right two_pos hn
  induction h with
  | linear few linear => exact .linear (few.trans more) linear
  | link few link shallow _ ih => exact .link (few.trans more) link (fun p => (shallow p).mono hu) ih

/-- **Theorem 7.7, with the lists of Section 8.2.** For `f` of size `2 ^ u` and depth `u ^ (1 + c)`, a list of copies of
`f` has a chain of at most `u ^ δ` links. -/
def ShortChains : Prop :=
  ∀ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C : ℕ, ∀ᶠ u : ℕ in Filter.atTop, ∀ (ℓ : ℕ) (f : Str ℓ → F2),
    HasCircuit f (2 ^ u) ((u : ℝ) ^ (1 + c)) → ∀ τ ≤ u ^ 3, ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 2 ^ u →
      ∃ r : ℕ, r ≤ (u : ℝ) ^ δ ∧ HasChain τ u (C * u) r fun _ : ι => f

end LogDepthKeys
