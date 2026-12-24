import SignatureFloors.ForgerStatements
import RedrawFloors.RewindStatements
/-! # Statements `LengthFloorRepeated` and `LengthFloorSingle`: signature length in the PLAIN game -/
open scoped Classical
noncomputable section
namespace PlainSigFloors

def PL (Q0 q k J : ℕ) (γ η δ : ℝ) : ℝ := q * k * J * (γ + Real.log (1 + Q0)) / (η * δ)
def RL (q J : ℕ) (η : ℝ) : ℕ := 1 + ⌈64 * q * J / η⌉₊

/-- At most 2^(l+1) strings; the set of Ver's cells is fixed by (pk, m, s). -/
def LengthFloorSingle : Prop :=
  ∃ c : ℕ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype S] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q k J l : ℕ)
    (η δ γ : ℝ),
    sc.Bounds Q0 qS v → sc.DetQuery → Fintype.card S ≤ 2 ^ (l + 1) → 2 ≤ v → qS + v ≤ q →
    0 < η → η ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 → 2 ≤ k → 1 ≤ J → 1 ≤ γ →
    l + 1 + Real.logb 2 (32 / η) ≤ J * k * γ →
    (1 + Q0) * RL q J η ^ J * PL Q0 q k J γ η δ ^ (c * k) ≤ Fintype.card M →
    δ ≤ sc.prGoodWorld η →
    ∃ (N T : ℕ) (A : PK → Early X Y M S),
      N ≤ (1 + Q0) * RL q J η ^ J * PL Q0 q k J γ η δ ^ c ∧
      T ≤ N ^ 2 * 2 ^ γ * PL Q0 q k J γ η δ ^ (c * k) ∧
      (∀ p, (A p).Plain ∧ (A p).Calls N T) ∧
      1 / PL Q0 q k J γ η δ ^ (c * k) ≤ sc.adv A

def LengthFloorRepeated : Prop :=
  ∃ c : ℕ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype S] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q k J l : ℕ)
    (η δ γ : ℝ),
    sc.Bounds Q0 qS v → sc.DetQuery → Fintype.card S ≤ 2 ^ (l + 1) → 2 ≤ v → qS + v ≤ q →
    0 < η → η ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 → 2 ≤ k → 1 ≤ J → 1 ≤ γ →
    l + 1 + Real.logb 2 (32 / η) ≤ J * k * γ →
    (1 + Q0) * RL q J η ^ J * PL Q0 q k J γ η δ ^ (c * k) ≤ Fintype.card M →
    ∃ (N T : ℕ) (A : PK → Early X Y M S),
      N ≤ (1 + Q0) * RL q J η ^ J * PL Q0 q k J γ η δ ^ (c * k) ∧
      T ≤ N ^ 2 * 2 ^ γ * PL Q0 q k J γ η δ ^ (c * k) ∧
      (∀ p, (A p).Plain ∧ (A p).Calls N T) ∧
      sc.prGoodWorld η - δ ≤ sc.adv A
end PlainSigFloors
