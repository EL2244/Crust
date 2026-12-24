import SignatureFloors.ForgerStatements
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
/-! # Joint call bounds, verifiers with coins: Theorem 1(ii), main theorem (b), total calls.  Plain game. -/
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-- A scheme whose verifier tosses coins c : C, which may steer its calls. -/
structure CScheme (X Y M R0 R C SK PK S : Type) [Fintype Y] [Fintype R0] [Fintype R] [Fintype C] where
  μ : X → Law Y
  coin0 : Law R0
  coin : Law R
  coinV : Law C
  Gen : R0 → Q X Y (SK × PK)
  Sign : SK → M → R → Q X Y S
  Ver : PK → M → S → C → Q X Y Bool

section
variable {X Y M R0 R C SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] [Fintype C]

/-- The hypothesis: bounds on the CELLS read in HONEST executions only. -/
structure Scheme.Joint (sc : Scheme X Y M R0 R SK PK S) (Q0 q v : ℕ) : Prop where
  gen : ∀ r0 f, ((sc.Gen r0).calls f).toFinset.card ≤ Q0
  run : ∀ r0 f (ρ : M × R),
    (((sc.Sign (sc.sk r0 f) ρ.1 ρ.2).calls f).toFinset ∪ sc.V r0 f ρ f).card ≤ q
  ver : ∀ r0 f ρ, (sc.V r0 f ρ f).card ≤ v

namespace CScheme
variable (sc : CScheme X Y M R0 R C SK PK S)

/-- The scheme with the verifier's coin fixed. -/
def fix (c : C) : Scheme X Y M R0 R SK PK S :=
  ⟨sc.μ, sc.coin0, sc.coin, sc.Gen, sc.Sign, fun k m s => sc.Ver k m s c⟩

/-- The challenger's coin is independent of everything and the forger A does not see it. -/
def adv (A : PK → Early X Y M S) : ℝ := sc.coinV.E fun c => (sc.fix c).adv A
def alpha : ℝ := sc.coinV.E fun c => (sc.fix c).alpha
/-- Pr[alpha_w ≥ η], acceptance taken over the verifier's coins too. -/
def prGoodWorld (η : ℝ) : ℝ := sc.coin0.E fun r0 => (Law.pi sc.μ).E fun f =>
  ind (η ≤ sc.coinV.E fun c => (sc.fix c).rho.E fun ρ => ind ((sc.fix c).Acc r0 f ρ f))
def Joint (Q0 q v : ℕ) : Prop := ∀ c, (sc.fix c).Joint Q0 q v
/-- Gen, Sign and Ver together read at most q cells in an honest execution. -/
def Total (q : ℕ) : Prop := ∀ c r0 f (ρ : M × R), (((sc.Gen r0).calls f).toFinset ∪
  (((sc.Sign ((sc.fix c).sk r0 f) ρ.1 ρ.2).calls f).toFinset ∪ (sc.fix c).V r0 f ρ f)).card ≤ q
end CScheme
end

/-- Theorem 1(ii) under the joint bound, for every verifier. -/
def ForgerBoundSingleAll : Prop :=
  ∃ c : ℕ, ∀ (X Y M R0 R C SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype C] (sc : CScheme X Y M R0 R C SK PK S) (Q0 v q : ℕ)
    (η δ Λ : ℝ),
    sc.Joint Q0 q v → 1 ≤ v → v ≤ q → 0 < η → η ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 → 1 ≤ Λ →
    (1 + Q0) * Real.exp Λ * PP Q0 q v η δ Λ ^ (c * kP q v η Λ) ≤ Fintype.card M →
    δ ≤ sc.prGoodWorld η →
    ∃ (N T : ℕ) (A : PK → Early X Y M S),
      N ≤ (1 + Q0) * Real.exp Λ * PP Q0 q v η δ Λ ^ c ∧
      T ≤ N * PP Q0 q v η δ Λ ^ (c * kP q v η Λ) ∧
      (∀ k, (A k).Plain ∧ (A k).Calls N T) ∧
      1 / PP Q0 q v η δ Λ ^ (c * kP q v η Λ) ≤ sc.adv A

/-- Main theorem (b) for every verifier: joint bound, both kinds of calls counted, completeness ≥ 1/2. -/
def ForgerCostLevelCalls : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (X Y M R0 R C SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype C] (sc : CScheme X Y M R0 R C SK PK S) (Q0 v q qs : ℕ) (lam : ℝ),
    sc.Joint Q0 q v → 1 ≤ v → v ≤ q → 2 ≤ q → 1 ≤ qs → 1 / 2 ≤ sc.alpha →
    lam ≤ q → c * Real.logb 2 q ≤ lam → (2 : ℝ) ^ lam ≤ Fintype.card M →
    (∀ (A : PK → Early X Y M S) (N T : ℕ), N ≤ qs → 1 ≤ T → (∀ k, (A k).Plain ∧ (A k).Calls N T) →
      sc.adv A ≤ (N + T) / 2 ^ lam) →
    1 / c * lam * Real.logb 2 (min (qs : ℝ) (2 ^ (lam / 2)) / ((1 + Q0) * q ^ c))
      / Real.logb 2 q ^ 2 ≤ v

/-- Total calls: q = Omega(log T log sec / log log sec), every verifier, any constant completeness a. -/
def TotalCallFloor : Prop :=
  ∃ E : ℕ, ∀ a : ℝ, 0 < a → ∃ c s0 : ℝ, 0 < c ∧
    ∀ (X Y M R0 R C SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype C] (sc : CScheme X Y M R0 R C SK PK S) (q T : ℕ) (sec : ℝ),
    sc.Total q → 1 ≤ q → a ≤ sc.alpha → s0 ≤ sec →
    Real.log sec ^ E ≤ T → (T : ℝ) ^ 2 ≤ sec → sec ≤ Fintype.card M →
    (∀ (A : PK → Early X Y M S) (N t : ℕ), N ≤ T → 1 ≤ t → (∀ k, (A k).Plain ∧ (A k).Calls N t) →
      sc.adv A ≤ (N + t) / sec) →
    Real.log T * Real.log sec / Real.log (Real.log sec) ≤ c * q
end PlainSigFloors
