import RedrawFloors.FloorStatements
import Mathlib.Analysis.SpecialFunctions.Log.Base
/-! # Statements: `PrGood`, `NoRewindExplicit` (explicit bound) and `NoRewindLevel` -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

/-- y = ln(12 q Lam/(eta v)), Lam = J ln 2. -/
def yA (η q : ℝ) (v J : ℕ) : ℝ := Real.log (12 * q * (J * Real.log 2) / (η * v))
/-- h = v y^2/(2 Lam). -/
def hA (η q : ℝ) (v J : ℕ) : ℝ := v * yA η q v J ^ 2 / (2 * (J * Real.log 2))
/-- R = max(v y, h + 2). -/
def RA (η q : ℝ) (v J : ℕ) : ℝ := max (v * yA η q v J) (hA η q v J + 2)
/-- eps = eta e^(-h)/11. -/
def epsA (η q : ℝ) (v J : ℕ) : ℝ := η * Real.exp (-hA η q v J) / 11

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

def alphaW (r0 : R0) (f : X → Y) : ℝ := sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f)
/-- Pr[alpha_w ≥ eta]. -/
def prGood (η : ℝ) : ℝ := sc.EW fun r0 f => ind (η ≤ sc.alphaW r0 f)

def NoRewindFloor : Prop :=
  ∀ (Q0 qS v J t0 : ℕ) (q η δ : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → (qS : ℝ) ≤ q → (v : ℝ) ≤ q →
    0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → 1 ≤ J → 1 ≤ t0 → (Q0 : ℝ) ≤ q * t0 →
    4 * RA η q v J ^ 2 * Real.log (1 / δ) / (J * η) ^ 2 ≤ t0 →
    3 * Real.log (1 / δ) / (J * η) ≤ t0 →
    2 * (t0 * 2 ^ J : ℕ) / epsA η q v J ≤ Fintype.card M →
    ∃ A : PK → Early X Y M S,
      (∀ k, (A k).Calls (t0 * 2 ^ J)
        (t0 * 2 ^ J * v + ⌈2 * Real.log (1 / δ) / epsA η q v J⌉₊ * (qS + v))) ∧
      sc.prGood η - 3 * δ ≤ sc.adv A

/-- Pr[alpha_w ≥ eta] ≥ alpha - eta, and it is 1 if alpha = 1. -/
def PrGood : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → sc.alpha - η ≤ sc.prGood η ∧ (sc.alpha = 1 → sc.prGood η = 1)

/-- The explicit bound.  Any ys ≥ 2 with ys ≥ ln(8.5 (q/√v) ys/eta) serves, the root
among them; the message space has at least t^2 elements. -/
def NoRewindExplicit : Prop :=
  ∀ (Q0 qS v : ℕ) (q η δ ys t : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → (Q0 : ℝ) ≤ q → (qS : ℝ) + v ≤ q →
    0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → 2 ≤ ys → Real.log (8.5 * (q / √v) * ys / η) ≤ ys →
    t = 24 * (v ^ 2 + q) * (1 + Real.log (1 / δ)) / η ^ 2 * Real.exp (ys * √(v / 2)) →
    t ^ 2 ≤ Fintype.card M →
    ∃ (A : PK → Early X Y M S) (N T : ℕ), (∀ k, (A k).Calls N T) ∧ (N : ℝ) ≤ t ∧ (T : ℝ) ≤ t ∧
      sc.prGood η - 3 * δ ≤ sc.adv A

/-- Level lam for qs signatures (against Rewind-free forgers: a weaker hypothesis). -/
def Level (lam : ℝ) (qs : ℕ) : Prop :=
  ∀ (A : PK → Early X Y M S) (T : ℕ), 1 ≤ T → (∀ k, (A k).Calls qs T) →
    sc.adv A ≤ T * (2 : ℝ) ^ (-lam)

def NoRewindLevel : Prop :=
  ∀ (Q0 qS v qs J : ℕ) (q lam : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → (qS : ℝ) ≤ q → (v : ℝ) ≤ q →
    4 ≤ lam → (2 : ℝ) ^ (2 * lam) ≤ Fintype.card M → sc.Level lam qs →
    J = ⌊Real.logb 2 (min (qs : ℝ) (0.3 * sc.alpha * 2 ^ lam / (lam * v))
          / (max 1 ⌈Q0 / q⌉₊ : ℕ))⌋₊ → 1 ≤ J →
    2 * J * (lam - Real.logb 2 (40 * lam * q / sc.alpha ^ 2))
      ≤ v * Real.logb 2 (8.4 * q * J / (sc.alpha * v)) ^ 2
end Scheme
end PlainSigFloors
