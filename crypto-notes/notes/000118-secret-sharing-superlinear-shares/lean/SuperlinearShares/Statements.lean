import SuperlinearShares.Definitions

/-!
# The main results

Each statement is proved with no hypotheses, under its own name in lower case: `SuperlinearBound` by
`superlinear_bound`, and so on. `Main.lean` imports all the proofs.
-/

namespace SuperlinearShares

open Filter Finset AccessStructure

/-- The logarithm to base two. -/
scoped notation "log₂" => Real.logb 2

/-! ## Superlinear shares -/

/-- In every perfect scheme for `Γ n`, whatever its secret, the average share has `Ω(bound n)` bits. -/
def NeedsOnAverage (Γ : ∀ n, AccessStructure (Fin n)) (bound : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (K : Type) (σ : Scheme (Fin n) K), σ.IsPerfectFor (Γ n) → c * bound n ≤ σ.totalSize / n

/-- **Theorem 1.1**, first part. Some access structures need shares of `Ω(n log n / log log n)` bits on average.
As in Remark 11.2, the secret may be one bit or anything longer. -/
def SuperlinearBound : Prop :=
  ∃ Γ, NeedsOnAverage Γ fun n => n * log₂ n / log₂ (log₂ n)

/-- **Theorem 1.1**, second part. Some explicit ones need `Ω(n log n / (log log n)²)`. -/
def ExplicitBound : Prop :=
  ∃ Γ, Explicit Γ ∧ NeedsOnAverage Γ fun n => n * log₂ n / log₂ (log₂ n) ^ 2

/-- In every scheme that realizes `Γ` with errors `2δ + ε ≤ 1 - γ`, the shares have a total entropy of at least `size`
bits, and so a total size of at least as much. -/
def NeedsInTotal {n : ℕ} (Γ : AccessStructure (Fin n)) (γ size : ℝ) : Prop :=
  ∀ δ ε : ℝ, 0 ≤ δ → 0 ≤ ε → 2 * δ + ε ≤ 1 - γ →
    ∀ σ : Scheme (Fin n) Bool, σ.Realizes Γ δ ε → size ≤ ∑ v, σ.shareEntropy v

/-- **Theorem 10.1 (a)**, the bound for schemes with errors. -/
def SuperlinearBoundWithErrors : Prop :=
  ∃ Γ : ∀ n, AccessStructure (Fin n), ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ᶠ n : ℕ in atTop,
    NeedsInTotal (Γ n) γ (c * γ ^ 2 * (n ^ 2 * log₂ n / log₂ (log₂ n)))

/-- **Theorem 10.1 (b)**, the explicit bound for schemes with errors. -/
def ExplicitBoundWithErrors : Prop :=
  ∃ Γ, Explicit Γ ∧ ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ᶠ n : ℕ in atTop,
    NeedsInTotal (Γ n) γ (c * γ ^ 2 * (n ^ 2 * log₂ n / log₂ (log₂ n) ^ 2))

/-! ## Points and lines -/

/-- **Theorem 12.1.** Let the parties be points and lines in the real plane, and let every edge join a point to a line
through it. Then the shares have a total entropy of at least one secret for each edge. -/
def PointsAndLines : Prop :=
  ∀ (P : Finset (ℝ × ℝ)) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))) (E : Finset (P × L)),
    (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) → (∀ e ∈ E, e.1.val ∈ e.2.val) →
    ∀ (K : Type) (σ : Scheme (P ⊕ L) K), σ.IsPerfectFor (ofGraph (bipartiteGraph E)) →
      #E * σ.secretEntropy ≤ ∑ v, σ.shareEntropy v

/-- **Theorem 1.2**, first part, which says the same in terms of lengths: a `k`-bit secret costs `k` bits for each
edge. -/
def PointsAndLinesInBits : Prop :=
  ∀ (P : Finset (ℝ × ℝ)) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))) (E : Finset (P × L)),
    (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) → (∀ e ∈ E, e.1.val ∈ e.2.val) →
    ∀ (k : ℕ) (σ : Scheme (P ⊕ L) (Fin k → Bool)), σ.law.map σ.secret = unif (Fin k → Bool) →
      σ.IsPerfectFor (ofGraph (bipartiteGraph E)) → #E * k ≤ σ.totalSize

open Classical in
/-- The graphs are bipartite, their adjacency matrices can be written down in polynomial time, and their information
ratio is `Ω(n^{1/3})`. -/
def IsHardFamily (G : ∀ n, SimpleGraph (Fin n)) : Prop :=
  Complexity.PolyTime (fun (n : ℕ) (v w : Fin n) => decide ((G n).Adj v w)) ∧
  ∀ n : ℕ, 3 ≤ n →
    let Δ : ℝ := ⌊((n : ℝ) / 3) ^ (1 / 3 : ℝ)⌋₊
    (G n).IsBipartite ∧ Δ ^ 4 ≤ (ofGraph (G n)).totalInformationRatio ∧ Δ / 3 ≤ (ofGraph (G n)).informationRatio

/-- **Corollary 12.2**, and with it the second part of Theorem 1.2. -/
def HardGraphs : Prop := ∃ G, IsHardFamily G

end SuperlinearShares
