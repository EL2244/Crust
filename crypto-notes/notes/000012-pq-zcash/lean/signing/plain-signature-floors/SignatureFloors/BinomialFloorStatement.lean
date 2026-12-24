import SignatureFloors.ForgerStatements
import Mathlib.Data.Nat.Choose.Basic
/-! # `ForgerBoundSmallMsg` and the binomial form of a conjecture (plain game) -/
noncomputable section
namespace PlainSigFloors

def P0 (Q0 q v : ℕ) (η δ Λ : ℝ) : ℝ :=
  q * kP q v η Λ * (Λ + Real.log (1 + Q0) + Real.log (1 / δ)) / η

/-- `ForgerBoundSmallMsg`.  The message space need only be as large as the bound on calls. -/
def ForgerBoundSmallMsg : Prop :=
  ∃ c : ℕ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q : ℕ) (η δ Λ : ℝ),
    sc.Bounds Q0 qS v → 1 ≤ v → qS + v ≤ q → 0 < η → η ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 → 1 ≤ Λ →
    (1 + Q0) * Real.exp Λ * P0 Q0 q v η δ Λ ^ (c * kP q v η Λ) / δ ^ 2 ≤ Fintype.card M →
    ∃ (T : ℕ) (A : PK → Early X Y M S),
      T ≤ (1 + Q0) * Real.exp Λ * P0 Q0 q v η δ Λ ^ (c * kP q v η Λ) / δ ^ 2 ∧
      (∀ k, (A k).Plain ∧ (A k).Calls T T) ∧
      sc.prGoodWorld η - δ ≤ sc.adv A

/-- Conjecture 5.9 of Chayet, Haitner, Marty and Yogev (ePrint 2026/2237)
at eta(v) = ceil(a sqrt v), whenever eta(v) ≤ v.
Gen and Sign make at most q calls each, Ver at most v ≤ q/2; every δ, μ in (0, 1]. -/
def BinomialFloor : Prop :=
  ∃ a c : ℕ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (v q : ℕ) (δ μ : ℝ),
    sc.Bounds q q v → 1 ≤ v → 2 * v ≤ q → ⌈a * √v⌉₊ ≤ v → sc.alpha = 1 →
    0 < δ → δ ≤ 1 → 0 < μ → μ ≤ 1 →
    c * q ^ 2 * q.choose ⌈a * √v⌉₊ / (μ * δ ^ 2) ≤ Fintype.card M →
    ∃ (T : ℕ) (A : PK → Early X Y M S), T ≤ c * q ^ 2 * q.choose ⌈a * √v⌉₊ / (μ * δ ^ 2) ∧
      (∀ k, (A k).Plain ∧ (A k).Calls T T) ∧ 1 - (δ + μ) < sc.adv A
end PlainSigFloors
