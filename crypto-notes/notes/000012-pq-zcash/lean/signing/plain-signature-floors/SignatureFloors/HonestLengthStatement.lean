import SignatureFloors.JointCoinStatements
import RedrawFloors.RewindStatements
/-! # Main theorem (c): the length of honest signatures, fixed queries, plain game -/
noncomputable section
namespace PlainSigFloors

/-- Honest signatures lie in a set `S0` of at most 2^(l+1) strings; the verifier takes any string of `S`.
Gen reads at most Q0 cells, Sign and Ver together at most q. -/
def HonestLengthFloor : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (S0 : Finset S) (Q0 q qs l : ℕ) (lam : ℝ),
    sc.Joint Q0 q q → sc.DetQuery →
    (∀ r0 f m r, (sc.Sign (sc.sk r0 f) m r).run f ∈ S0) → S0.card ≤ 2 ^ (l + 1) →
    2 ≤ q → 1 ≤ qs → 1 / 2 ≤ sc.alpha → lam ≤ q → c * Real.logb 2 q ≤ lam →
    (2 : ℝ) ^ lam ≤ Fintype.card M →
    (∀ (A : PK → Early X Y M S) (N T : ℕ), N ≤ qs → 1 ≤ T → (∀ k, (A k).Plain ∧ (A k).Calls N T) →
      sc.adv A ≤ (N + T) / 2 ^ lam) →
    1 / c * lam ^ 2 * Real.logb 2 (min (qs : ℝ) (2 ^ (lam / 8)) / ((1 + Q0) * q ^ c))
      / Real.logb 2 q ^ 2 - c ≤ l
end PlainSigFloors
