import RedrawFloors.LevelFloorStatements
import SignatureFloors.JointBinomialStatement
import SignatureFloors.HonestLengthStatement
import RedrawFloors.RewindStatements
/-! # Non-vacuity of the level hypotheses (witness: TREE with L = k = n, b = w^2) -/
noncomputable section
namespace PlainSigFloors

/-- Lower side of `PerfectForgerCost` and `NoRewindExplicit`: for every message space, n ≥ 2, w ≥ 2n, with v = n(n+1), q = w^6,
a perfectly complete scheme on which every late-redraw (so every plain) forger with at most
q^((sqrt v - 1)/6) signatures and T calls wins with probability ≤ 4(T+v)/q^((sqrt v - 1)/6). -/
def LowerSide : Prop :=
  ∀ (M : Type) [Fintype M] [Nonempty M] (n w v q : ℕ), 2 ≤ n → 2 * n ≤ w → v = n * (n + 1) → q = w ^ 6 →
  ∃ (X Y R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R0) (_ : Fintype R)
    (sc : Scheme X Y M R0 R SK PK S) (Q0 qS : ℕ),
    sc.Bounds Q0 qS v ∧ qS + v ≤ q ∧ Q0 ≤ q ∧ sc.alpha = 1 ∧
    ∀ (N T : ℕ) (A : PK → Early X Y M S), N ≤ (q : ℝ) ^ ((√v - 1) / 6) → (∀ k, (A k).Calls N T) →
      sc.adv A ≤ 4 * (T + v) / (q : ℝ) ^ ((√v - 1) / 6)

/-- All hypotheses of NoRewindLevel, left side positive, at arbitrarily large lam. -/
def InstLevel : Prop := ∀ lam0 : ℝ,
  ∃ (X Y M R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M)
    (_ : Fintype R0) (_ : Fintype R) (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v qs J : ℕ) (q lam : ℝ),
    lam0 ≤ lam ∧ sc.Bounds Q0 qS v ∧ 1 ≤ v ∧ (qS : ℝ) ≤ q ∧ (v : ℝ) ≤ q ∧
    4 ≤ lam ∧ (2 : ℝ) ^ (2 * lam) ≤ Fintype.card M ∧ sc.Level lam qs ∧
    J = ⌊Real.logb 2 (min (qs : ℝ) (0.3 * sc.alpha * 2 ^ lam / (lam * v))
          / (max 1 ⌈Q0 / q⌉₊ : ℕ))⌋₊ ∧ 1 ≤ J ∧
    0 < 2 * J * (lam - Real.logb 2 (40 * lam * q / sc.alpha ^ 2))

/-- Whatever the constants, all hypotheses of `BinomialFloorJoint`, for a scheme that withstands
z = q^((sqrt v - 1)/6) signatures as in `LowerSide`, with z at least B v. -/
def InstBinomial : Prop := ∀ (a c B : ℕ) (δ μ : ℝ),
  ∃ (X Y M R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M)
    (_ : Fintype R0) (_ : Fintype R) (sc : Scheme X Y M R0 R SK PK S) (v q : ℕ),
    sc.Joint q q v ∧ 1 ≤ v ∧ 2 * v ≤ q ∧ ⌈a * √v⌉₊ ≤ v ∧ sc.alpha = 1 ∧
    c * q ^ 2 * q.choose ⌈a * √v⌉₊ / (μ * δ ^ 2) ≤ Fintype.card M ∧
    B * v ≤ (q : ℝ) ^ ((√v - 1) / 6) ∧
    ∀ (N T : ℕ) (A : PK → Early X Y M S), N ≤ (q : ℝ) ^ ((√v - 1) / 6) → (∀ k, (A k).Calls N T) →
      sc.adv A ≤ 4 * (T + v) / (q : ℝ) ^ ((√v - 1) / 6)

/-- For every c > 0, all hypotheses of `ForgerCostLevelCalls`, with the lower bound at least B. -/
def InstLevelCalls : Prop := ∀ c B : ℕ, 0 < c →
  ∃ (X Y M R0 R C SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M)
    (_ : Fintype R0) (_ : Fintype R) (_ : Fintype C) (sc : CScheme X Y M R0 R C SK PK S)
    (Q0 v q qs : ℕ) (lam : ℝ),
    sc.Joint Q0 q v ∧ 1 ≤ v ∧ v ≤ q ∧ 2 ≤ q ∧ 1 ≤ qs ∧ 1 / 2 ≤ sc.alpha ∧
    lam ≤ q ∧ c * Real.logb 2 q ≤ lam ∧ (2 : ℝ) ^ lam ≤ Fintype.card M ∧
    (∀ (A : PK → Early X Y M S) (N T : ℕ), N ≤ qs → 1 ≤ T → (∀ k, (A k).Plain ∧ (A k).Calls N T) →
      sc.adv A ≤ (N + T) / 2 ^ lam) ∧
    B ≤ 1 / c * lam * Real.logb 2 (min (qs : ℝ) (2 ^ (lam / 2)) / ((1 + Q0) * q ^ c))
      / Real.logb 2 q ^ 2

/-- For every c > 0, all hypotheses of `HonestLengthFloor`, with the lower bound at least B. -/
def InstLength : Prop := ∀ c B : ℕ, 0 < c →
  ∃ (X Y M R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M)
    (_ : Fintype R0) (_ : Fintype R) (sc : Scheme X Y M R0 R SK PK S) (S0 : Finset S)
    (Q0 q qs l : ℕ) (lam : ℝ),
    sc.Joint Q0 q q ∧ sc.DetQuery ∧
    (∀ r0 f m r, (sc.Sign (sc.sk r0 f) m r).run f ∈ S0) ∧ S0.card ≤ 2 ^ (l + 1) ∧
    2 ≤ q ∧ 1 ≤ qs ∧ 1 / 2 ≤ sc.alpha ∧ lam ≤ q ∧ c * Real.logb 2 q ≤ lam ∧
    (2 : ℝ) ^ lam ≤ Fintype.card M ∧
    (∀ (A : PK → Early X Y M S) (N T : ℕ), N ≤ qs → 1 ≤ T → (∀ k, (A k).Plain ∧ (A k).Calls N T) →
      sc.adv A ≤ (N + T) / 2 ^ lam) ∧
    B ≤ 1 / c * lam ^ 2 * Real.logb 2 (min (qs : ℝ) (2 ^ (lam / 8)) / ((1 + Q0) * q ^ c))
      / Real.logb 2 q ^ 2 - c

/-- Whatever the exponent and the threshold, all hypotheses of `TotalCallFloor`, with perfect completeness. -/
def InstTotal : Prop := ∀ (E : ℕ) (s0 : ℝ),
  ∃ (X Y M R0 R C SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M)
    (_ : Fintype R0) (_ : Fintype R) (_ : Fintype C) (sc : CScheme X Y M R0 R C SK PK S) (q T : ℕ) (sec : ℝ),
    sc.Total q ∧ 1 ≤ q ∧ sc.alpha = 1 ∧ s0 ≤ sec ∧
    Real.log sec ^ E ≤ T ∧ (T : ℝ) ^ 2 ≤ sec ∧ sec ≤ Fintype.card M ∧
    ∀ (A : PK → Early X Y M S) (N t : ℕ), N ≤ T → 1 ≤ t → (∀ k, (A k).Plain ∧ (A k).Calls N t) →
      sc.adv A ≤ (N + t) / sec

/-- All hypotheses of KeySigLenFloorLevel (the last makes its left side positive), at arbitrarily large lam. -/
def InstKeySig : Prop := ∀ lam0 : ℝ,
  ∃ (X Y M R0 R SK PK S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype M) (_ : Nonempty M)
    (_ : Fintype R0) (_ : Fintype R) (_ : Fintype PK) (_ : Fintype S)
    (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v : ℕ) (L lam : ℝ),
    lam0 ≤ lam ∧ sc.Bounds Q0 qS v ∧ sc.DetQuery ∧
    (Fintype.card PK * Fintype.card S : ℝ) ≤ 2 ^ (L + 2) ∧ 2 ≤ Q0 ∧ 0 < sc.alpha ∧
    (2 : ℝ) ^ lam ≤ Fintype.card M ∧
    (∀ (A : PK → EarlyR X Y M S) (T : ℕ), 1 ≤ T → (∀ k, (A k).Calls 1 T) →
      sc.advR sc.verPay A ≤ T / 2 ^ lam) ∧
    3 * Real.logb 2 (10 * (Q0 + qS + v) / sc.alpha) < lam
end PlainSigFloors
