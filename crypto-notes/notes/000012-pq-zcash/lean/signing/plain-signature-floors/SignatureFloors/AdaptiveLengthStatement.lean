import SignatureFloors.PolynomialCostStatements
import SignatureFloors.LengthStatements
/-! # The length of signatures for adaptive verifiers, plain game -/
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-- (Ans): every cell that Ver can read has at most 2^a possible values. -/
def Scheme.Ans {X Y M R0 R SK PK S : Type} [Fintype Y] [Fintype R0] [Fintype R]
    (sc : Scheme X Y M R0 R SK PK S) (a : ℕ) : Prop :=
  ∀ k m s f, (∀ x, (sc.μ x).p (f x) ≠ 0) → ∀ x ∈ (sc.Ver k m s).calls f,
    (Finset.univ.filter fun y => (sc.μ x).p y ≠ 0).card ≤ 2 ^ a

/-- The level form.  Honest signatures lie in a set `S0` of at most 2^(l+1) strings.
Gen reads at most Q0 cells, Sign and Ver together at most q, and Ver at most v. -/
def AdaptiveLengthFloor : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (S0 : Finset S) (Q0 q v qs l : ℕ) (lam : ℝ),
    sc.Joint Q0 q v → sc.Ans q →
    (∀ r0 f m r, (sc.Sign (sc.sk r0 f) m r).run f ∈ S0) → S0.card ≤ 2 ^ (l + 1) →
    2 ≤ q → 1 ≤ qs → 1 / 2 ≤ sc.alpha → lam ≤ q → c * Real.logb 2 q ≤ lam →
    (2 : ℝ) ^ lam ≤ Fintype.card M →
    (∀ (A : PK → Early X Y M S) (N T : ℕ), N ≤ qs → 1 ≤ T → (∀ k, (A k).Plain ∧ (A k).Calls N T) →
      sc.adv A ≤ (N + T) / 2 ^ lam) →
    1 / c * lam ^ 2 * Real.logb 2 (min (qs : ℝ) (2 ^ (lam / 16)) / ((1 + Q0) * q ^ c))
      / Real.logb 2 q ^ 2 - c ≤ l + 6 * v * Real.logb 2 q

/-- At polynomial cost, l + v log lam = Omega(lam^3 / log^2 lam). -/
def PolyAdaptive : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ c lam0 : ℝ, 0 < c ∧
    ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (S0 : Finset S) (Q0 q v qs l : ℕ) (lam : ℝ),
    lam0 ≤ lam → PolyRange d ε lam Q0 q qs M → sc.Joint Q0 q v → sc.Ans q → 1 / 2 ≤ sc.alpha →
    HasLevel sc.euf lam qs →
    (∀ r0 f m r, (sc.Sign (sc.sk r0 f) m r).run f ∈ S0) → S0.card ≤ 2 ^ (l + 1) →
    c * lam ^ 3 / Real.logb 2 lam ^ 2 ≤ l + v * Real.logb 2 lam

/-- The forger that tries once.  A message, a signature and v + 1 answers take at most b bits. -/
def AdaptiveFloorSingle : Prop :=
  ∃ c : ℕ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype S] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q a b k J l : ℕ)
    (η δ γ P N0 : ℝ),
    sc.Bounds Q0 qS v → sc.Ans a → Fintype.card S ≤ 2 ^ (l + 1) → qS + v < q → 2 ≤ q → 1 ≤ b →
    Fintype.card M * Fintype.card S * (2 ^ a) ^ (v + 1) ≤ 2 ^ b →
    0 < η → η ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 → 2 ≤ k → 1 ≤ J → 1 ≤ γ →
    P = PL Q0 (q * b) k J γ η δ → N0 = (1 + Q0) * P ^ (c * (J + 1)) →
    l + 1 + v * Real.logb 2 (4 * k ^ 2 * q ^ 3) + Real.logb 2 (32 / η) ≤ J * k * (γ - 2 * Real.logb 2 N0) →
    N0 * P ^ (c * k) ≤ Fintype.card M → δ ≤ sc.prGoodWorld η →
    ∃ (N T : ℕ) (A : PK → Early X Y M S), N ≤ N0 ∧ T ≤ N ^ 2 * 2 ^ γ * P ^ (c * k) ∧
      (∀ p, (A p).Plain ∧ (A p).Calls N T) ∧ 1 / P ^ (c * k) ≤ sc.adv A
end PlainSigFloors
