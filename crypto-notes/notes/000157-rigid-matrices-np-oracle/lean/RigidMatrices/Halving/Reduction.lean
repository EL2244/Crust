import RigidMatrices.Halving.System
import RigidMatrices.Prover.OrAborts

/-!
# What a halving reduction is

A round replaces a system by one whose families are `k = 2 ^ κ` times shorter, and which has only `k / 2` times as many
equations. The verifier checks the replacement without multiplying any matrices. In the paper it computes the new system
from a witness. Here the witness is the new system itself. `Round.lean` constructs such rounds.
-/

noncomputable section

namespace RigidMatrices

variable (K : Type) [Field K] [Fintype K]

/-- The prover decomposes any matrix over `K` that it can write down, with rank `N / c` and sparsity `N ^ (1/33)`, or
aborts. -/
def Decomposes {F : Type} [Data F] (Hard : ℕ → ∀ n, Square n F → Prop) (c : ℕ) : Prop :=
  ∀ ⦃Γ : Type⦄ [Context Γ] (M : ∀ γ : Γ, Square (2 ^ logOrder γ) K), PolyAccessible M →
    OrAborts Hard fun γ => Decomposable (2 ^ logOrder γ / c) (2 ^ (logOrder γ / 33)) (M γ)

/-- The sizes `W`, `V` of the old system and `W'`, `V'` of the new one. The few dense equations are not halved. -/
structure RoundSizes (κ c ν W V W' V' : ℕ) : Prop where
  halved : 2 ^ κ * W ≤ 2 * W'
  dense : 2 ^ κ * (V + (ν + 2) ^ c) ≤ V'
  few_dense : c * V' ≤ W

/-- A way to halve every system over `K`. -/
structure HalvingReduction where
  φ : Format
  /-- A round packs `k = 2 ^ κ` thin factors into one matrix. -/
  κ : ℕ
  /-- A large constant. In particular, the prover decomposes with rank `N / c`. -/
  c : ℕ
  /-- The precomputed tables are as they should be. -/
  Valid : ∀ ⦃ν n : ℕ⦄, Tables K φ (2 ^ ν) n → Prop
  /-- The verifier accepts the second system in place of the first. -/
  Reduces : ∀ ⦃ν n j W V W' V' : ℕ⦄, Tables K φ (2 ^ ν) n → System K φ ν n (j + κ) W V → System K φ ν n j W' V' → Prop
  pos : 0 < κ ∧ 0 < c
  /-- There are tables with `O(log N)` places, -/
  exists_valid : ∀ ν, 33 ∣ ν → ∃ (n : ℕ) (T : Tables K φ (2 ^ ν) n), 0 < n ∧ n ≤ c * (ν + 1) ∧ Valid T
  /-- and the oracle can find them. -/
  valid_inNP : ∀ {Γ : Type} [Context Γ] {n : Γ → ℕ} {T : ∀ γ, Tables K φ (2 ^ logOrder γ) (n γ)},
    PolyAccessible n → Logarithmic n → PolyAccessible T → InNP fun γ => Valid (T γ)
  /-- The verifier spends `N ^ 1.9` on each matrix of the new system, and `N²` on each that is prescribed in full. -/
  checks : ∀ {Γ : Type} [Context Γ] {n j W V W' V' : Γ → ℕ} {T : ∀ γ, Tables K φ (2 ^ logOrder γ) (n γ)}
    {s : ∀ γ, System K φ (logOrder γ) (n γ) (j γ + κ) (W γ) (V γ)}
    {s' : ∀ γ, System K φ (logOrder γ) (n γ) (j γ) (W' γ) (V' γ)},
    Accessible n → Accessible j → Accessible W → Accessible V → Accessible W' → Accessible V' →
    Accessible T → Accessible s → Accessible s' →
    Checks .polylog (fun γ => W' γ * 2 ^ (j γ + 19 * logOrder γ / 10) + V' γ * 2 ^ (j γ + 2 * logOrder γ))
      fun γ => Reduces (T γ) (s γ) (s' γ)
  /-- If the new system has a solution, so has the old one. -/
  sound : ∀ {ν n j W V W' V' T} {s : System K φ ν n (j + κ) W V} {s' : System K φ ν n j W' V'},
    Valid T → Reduces T s s' → s'.Satisfiable T → s.Satisfiable T
  /-- Conversely, for systems of size `2 ^ O(√log N)` and large `N`, the prover finds a satisfiable new system for a
  satisfiable old one, or aborts. -/
  complete : ∀ C : ℕ, ∃ ν₀ : ℕ, ∀ {F : Type} [Data F] {Hard : ℕ → ∀ n, Square n F → Prop}, Decomposes K Hard c →
    ∀ {Γ : Type} [Context Γ] {n j W V W' V' : Γ → ℕ} {T : ∀ γ, Tables K φ (2 ^ logOrder γ) (n γ)}
      {s : ∀ γ, System K φ (logOrder γ) (n γ) (j γ + κ) (W γ) (V γ)},
      PolyAccessible n → PolyAccessible j → PolyAccessible W → PolyAccessible V → PolyAccessible W' →
      PolyAccessible V' → PolyAccessible T → PolyAccessible s →
      OrAborts Hard fun γ => ν₀ ≤ logOrder γ → n γ ≤ c * (logOrder γ + 1) → Valid (T γ) →
        RoundSizes κ c (logOrder γ) (W γ) (V γ) (W' γ) (V' γ) → W' γ * 2 ^ j γ ≤ 2 ^ (C * ((logOrder γ).sqrt + 1)) →
        (s γ).Satisfiable (T γ) →
        ∃ s' : System K φ (logOrder γ) (n γ) (j γ) (W' γ) (V' γ), Reduces (T γ) (s γ) s' ∧ s'.Satisfiable (T γ)

end RigidMatrices
