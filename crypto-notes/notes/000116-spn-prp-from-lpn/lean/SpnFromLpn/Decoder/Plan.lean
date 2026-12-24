import SpnFromLpn.Definitions

/-!
# What the decoder has to achieve (Lemma 7.4)

The reduction holds noisy samples indexed by `ι`. For each parity of each cut it adds up some of them, and may flip the
result on purpose. It cannot see the errors `e` of the samples, but the cuts that go wrong are then `flips + sums *ᵥ e`.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Matrix

/-- The choices that the reduction makes for one deck. -/
structure Plan (Γ ρ ι : Type) (m : ℕ) where
  shuffles : Fin m → Γ
  /-- The final order that it announces. -/
  announced : Γ
  /-- The parities that it flips. -/
  flips : Fin m × ρ → F2
  /-- The samples that it adds up for each parity. -/
  sums : Matrix (Fin m × ρ) ι F2

variable {Γ ρ ι : Type} [Group Γ] {m : ℕ}

/-- The order of the deck after the shuffles `h` and the cuts `z`. -/
def order (τ : (ρ → F2) → Γ) (h : Fin m → Γ) (z : Fin m × ρ → F2) : Γ :=
  (List.ofFn fun j => h j * τ fun i => z (j, i)).prod

/-- A random plan that survives any `t` errors. -/
structure CancelsNoise [Finite Γ] [Finite ρ] [Fintype ι] (τ : (ρ → F2) → Γ) (t : ℕ) (plan : Law (Plan Γ ρ ι m)) : Prop where
  /-- The shuffles and the announced order are uniform and independent. -/
  uniform : (plan.map fun p => (p.shuffles, p.announced)) = unif _
  /-- The sums are linearly independent. -/
  independent : ∀ p ∈ plan.support, Function.Surjective (p.sums *ᵥ ·)
  /-- The announced order is right, and the decoder does not show in the shuffles and cuts. -/
  cancels : ∀ e : ι → F2, hammingNorm e ≤ t →
    Close (1 / 2 ^ t) (plan.map fun p => ((p.shuffles, p.flips + p.sums *ᵥ e), p.announced))
      (law fun x : (Fin m → Γ) × (Fin m × ρ → F2) => (x, order τ x.1 x.2))

end SpnFromLpn
