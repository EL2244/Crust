import SignatureFloors.BinomialFloorStatement
import SignatureFloors.JointCoinStatements
noncomputable section
namespace PlainSigFloors
/-- The conjecture with the function φ and the constant c, wherever φ v ≤ v.  The bounds are on the cells
read in honest executions only (`Scheme.Joint`): Gen ≤ q, Sign and Ver together ≤ q, Ver ≤ v. -/
def BinomialFloorAt (φ : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (v q : ℕ) (δ μ : ℝ),
    sc.Joint q q v → 1 ≤ v → 2 * v ≤ q → φ v ≤ v → sc.alpha = 1 →
    0 < δ → δ ≤ 1 → 0 < μ → μ ≤ 1 →
    c * q ^ 2 * q.choose (φ v) / (μ * δ ^ 2) ≤ Fintype.card M →
    ∃ (T : ℕ) (A : PK → Early X Y M S), T ≤ c * q ^ 2 * q.choose (φ v) / (μ * δ ^ 2) ∧
      (∀ k, (A k).Plain ∧ (A k).Calls T T) ∧ 1 - (δ + μ) < sc.adv A

/-- Main theorem (a): the conjecture holds with φ v = ⌈a √v⌉. -/
def BinomialFloorJoint : Prop := ∃ a c : ℕ, BinomialFloorAt (fun v => ⌈a * √v⌉₊) c

/-- The conjecture fails for every φ that is below (n - 12)/6 at some v = n(n+1). -/
def BinomialTight : Prop :=
  ∀ (φ : ℕ → ℕ) (c : ℕ), BinomialFloorAt φ c → ∀ n, n ≤ 6 * φ (n * (n + 1)) + 12

/-- Corollary 3, second claim: ln T = O(sqrt(v ln(1 + q/v) ln q) + ln q) + 3 ln(1/δ). -/
def PerfectForgerCost : Prop :=
  ∃ c : ℕ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (v q : ℕ) (δ : ℝ),
    sc.Joint q q v → 1 ≤ v → v ≤ q → 2 ≤ q → sc.alpha = 1 → 0 < δ → δ ≤ 1 / 2 →
    Real.exp (c * (√(v * Real.log (1 + q / v) * Real.log q) + Real.log q)) / δ ^ 3 ≤ Fintype.card M →
    ∃ (T : ℕ) (A : PK → Early X Y M S),
      T ≤ Real.exp (c * (√(v * Real.log (1 + q / v) * Real.log q) + Real.log q)) / δ ^ 3 ∧
      (∀ k, (A k).Plain ∧ (A k).Calls T T) ∧ 1 - δ ≤ sc.adv A
end PlainSigFloors
