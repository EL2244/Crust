import DegreeFalls.MinRank.Definitions
import Shared.Probability.Definitions

/-!
# The results on MinRank (Sections 8 to 11)

An instance consists of `M × M` matrices `T₀` and `T 0, …, T (K - 1)`, and `r` is the target rank. Only the list `T` is
random. `T₀`, the number of kernel vectors and the guesses may all depend on it. The basis for `x` and the basis that all
kernel vectors share may not.
-/

namespace DegreeFalls.MinRank
open Finset

variable {M K : ℕ}

/-- **One kernel vector (Section 8).** For `K + r ≪ M ≪ Kr`, the Kipnis–Shamir system for one kernel vector has no
degree fall up to the total degree `(1 - ε) Kr / (2M)`. This is the threshold of Theorem 1.2. -/
def OneKernelVector : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ K r M : ℕ, 0 < M → C * (K + r) ≤ M → M ≤ (K * r : ℝ) / C →
    (unif (Fin K → Matrix (Fin M) (Fin M) 𝔽₂)).pr
        (fun T => ∃ T₀, HasDegreeFall (kipnisShamir r 1 T₀ T 0) ⌊(1 - ε) * (K * r / (2 * M))⌋₊)
      ≤ (2 : ℝ) ^ (-(ε * M / 4))

/-- The conclusion of Theorem 9.2. For any number of kernel vectors and any guess `τ`, a Macaulay matrix of cost below
`2 ^ θ` (a) contains no degree fall, and (b) gives Crossbred no advantage: if one of its polynomials has cheap degrees
`ℰ` in the unknowns that a further guess `σ` leaves free, then after that guess plain XL finds it in the degrees `ℰ`. -/
def NoCheapFall (r θ : ℕ) (T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂) : Prop :=
  ∀ (T₀ : Matrix (Fin M) (Fin M) 𝔽₂) (κ : ℕ), r + κ ≤ M →
    let g := kipnisShamir r κ T₀ T
    ∀ (τ : Subcube K r κ) (𝒟 : Set (Multidegree κ)), IsLowerSet 𝒟 → τ.cost 𝒟 < 2 ^ θ → ∀ P ∈ τ.Mac g 𝒟,
      ¬ τ.IsDegreeFall g P ∧
      ∀ (σ : Subcube K r κ) (ℰ : Set (Multidegree κ)), σ.points ⊆ τ.points → IsLowerSet ℰ → σ.cost ℰ < 2 ^ θ →
        σ.Deg P ⊆ ℰ → σ.restrict P ∈ σ.Mac g ℰ

/-- **Theorem 9.2.** At `(M, K, r) = (9764, 1176, 284)`, there is no degree fall of cost below `2²¹⁴`, except on a
fraction `2⁻²²⁵` of the instances. -/
def ConcreteBound : Prop :=
  (unif (Fin 1176 → Matrix (Fin 9764) (Fin 9764) 𝔽₂)).pr (fun T => ¬ NoCheapFall 284 214 T) ≤ 1 / 2 ^ 225

/-- For any number of kernel vectors, and after any guess of at most `w` unknowns, there is no degree fall up to the
total degree `D`. -/
def NoLowFall (r w : ℕ) (D : ℝ) (T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂) : Prop :=
  ∀ (T₀ : Matrix (Fin M) (Fin M) 𝔽₂) (κ : ℕ), r + κ ≤ M →
    let g := kipnisShamir r κ T₀ T
    ∀ τ : Subcube K r κ, #τ.fixed ≤ w → ∀ P ∈ τ.Mac g {d | (d.1 + ∑ j, d.2 j : ℕ) ≤ D}, ¬ τ.IsDegreeFall g P

/-- **Theorem 9.3.** If `K ≪ M ≪ Kr` and `Kr² ≤ M²`, then except on a fraction `2⁻ᴷ` of the instances there is no degree
fall of cost below `2 ^ θ`, and none up to the total degree `Kr / (3M)` after at most `θ` unknowns are guessed. -/
def AsymptoticBound : Prop :=
  ∃ C : ℕ, ∀ M K r : ℕ, 0 < M → C * K ≤ M → C * M ≤ K * r → K * r ^ 2 ≤ M ^ 2 →
    let θ := ⌊2 * K * r / (3 * M : ℝ) * Real.logb 2 (M / (max K r : ℕ))⌋₊
    (unif (Fin K → Matrix (Fin M) (Fin M) 𝔽₂)).pr
      (fun T => ¬ (NoCheapFall r θ T ∧ NoLowFall r θ (K * r / (3 * M)) T)) ≤ 1 / 2 ^ K

end DegreeFalls.MinRank
