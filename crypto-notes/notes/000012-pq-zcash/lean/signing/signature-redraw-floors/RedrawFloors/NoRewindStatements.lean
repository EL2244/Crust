import RedrawFloors.FloorStatements
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Statements for `LogRatioFloor` and `NoRewindFloorTheta` (late-redraw game, no Rewind) -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

/-- The pinned cells along a list of calls: first readings outside Z whose value the rule marks.
The rule sees the past of the run (newest first). -/
def pinset (rule : List (X × Y) → X → Y → Prop) (Z : Finset X) (f : X → Y) :
    List X → List (X × Y) → Finset X
  | [], _ => ∅
  | x :: xs, past =>
      (if x ∉ Z ∧ x ∉ past.map Prod.fst ∧ rule past x (f x) then {x} else ∅)
        ∪ pinset rule Z f xs ((x, f x) :: past)

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

/-- Expectation over the world and n runs. -/
def En (n : ℕ) (G : R0 → (X → Y) → List (M × R) → ℝ) : ℝ :=
  sc.EW fun r0 f => sc.rho.iid n [] (G r0 f)

/-- The calls of a run (Sign, then Ver) with the keys of (r0, f) on the oracle g. -/
def Qc (r0 : R0) (f : X → Y) (ρ : M × R) (g : X → Y) : List X :=
  (sc.Sign (sc.sk r0 f) ρ.1 ρ.2).calls g ++ (sc.verT r0 f ρ g).calls g

/-- The core: D_0 and the cells read by at least two runs. -/
def Core (r0 : R0) (f : X → Y) (l : List (M × R)) : Finset X :=
  sc.D r0 f [] ∪ univ.filter fun x => 2 ≤ l.countP fun ρ => x ∈ sc.Qc r0 f ρ f

/-- K without r0: the core with its values (these hold H_0), and its seen part. -/
def Kn (r0 : R0) (f : X → Y) (l : List (M × R)) : (X → Option Y) × Finset X :=
  (fun x => if x ∈ sc.Core r0 f l then some (f x) else none, sc.Core r0 f l ∩ sc.Seen r0 f l)

/-- The union of V_i cap D_(i-1). -/
def Re (r0 : R0) (f : X → Y) : List (M × R) → Finset X
  | [] => ∅
  | ρ :: l => Re r0 f l ∪ sc.V r0 f ρ f ∩ sc.D r0 f l

/-- For a cell of D: the number of the run that first reads it (0 for Gen). -/
def tm (r0 : R0) (f : X → Y) : List (M × R) → X → ℕ
  | [], _ => 0
  | _ :: l, x => if x ∈ sc.D r0 f l then tm r0 f l x else l.length + 1

def betaStar (r0 : R0) (f : X → Y) (l : List (M × R)) (Bad : Finset X) : ℝ :=
  sc.EFresh r0 f l fun ρ g => ind (sc.Acc r0 f ρ g ∧ Disjoint (sc.V r0 f ρ g) (Bad ∩ sc.D r0 f l))

/-- sum_i A_i ln(1/max(beta*_i, e)). -/
def sumLog (e : ℝ) (r0 : R0) (f : X → Y) (Bad : Finset X) : List (M × R) → ℝ
  | [] => 0
  | ρ :: l => ind (sc.Acc r0 f ρ f) * Real.log (1 / max (sc.betaStar r0 f l Bad) e)
      + sumLog e r0 f Bad l

def coreE (n : ℕ) : ℝ := sc.En n fun r0 f l => (sc.Core r0 f l).card

def CoreMassSum : Prop :=
  ∀ (Q0 qS v q N : ℕ), sc.Bounds Q0 qS v → qS + v ≤ q →
    ∑ n ∈ Icc 2 N, (sc.En n fun r0 f l => (sc.Core r0 f l \ sc.D r0 f []).card) / (n * (n - 1)) ≤ q

/-- `PinningRuleBound` for EVERY pinning rule that is fixed by r0, K, the earlier views and the run's past and
marks values of mass at most 2^-γ.  Run i+1 of n = i+1+j. -/
def PinningRuleBound : Prop :=
  ∀ (Q0 qS v q i j : ℕ) (d γ : ℝ)
    (rule : R0 → (X → Option Y) × Finset X → List (M × R) → (X → Y) → M × R →
      List (X × Y) → X → Y → Prop),
    sc.Bounds Q0 qS v → qS + v ≤ q → 1 ≤ q → Q0 + q * (i + 1 + j) ≤ d →
    0 < γ * Real.log 2 - Real.log q →
    (∀ r0 K l, sc.OfHist r0 l (rule r0 K l)) →
    (∀ r0 K l f ρ p x, ((sc.μ x).E fun y => ind (rule r0 K l f ρ p x y)) ≤ (2 : ℝ) ^ (-γ)) →
    (sc.En i fun r0 f l1 => sc.rho.E fun ρ => sc.rho.iid j (ρ :: l1) fun l =>
        (pinset (rule r0 (sc.Kn r0 f l) l1 f ρ) (sc.Core r0 f l) f (sc.Qc r0 f ρ f) []).card)
      ≤ (3 * (sc.coreE (i + 1 + j) / (i + 1 + j)) * Real.log d + 3) / (γ * Real.log 2 - Real.log q)

/-- The main inequality, times n, for EVERY random set Bad that misses Re; odds u(first reading time);
beta* floored at any e > 0. -/
def IneqBadSet : Prop :=
  ∀ (n : ℕ) (u : ℕ → ℝ) (e : ℝ) (Bad : R0 → (X → Y) → List (M × R) → Finset X),
    (∀ t, 0 < u t) → 0 < e → (∀ r0 f l, Disjoint (Bad r0 f l) (sc.Re r0 f l)) →
    (sc.En n fun r0 f l => sc.sumLog e r0 f (Bad r0 f l) l) ≤ n * Real.log 2 +
      sc.En n fun r0 f l => ∑ x ∈ sc.Re r0 f l, Real.log (1 / u (sc.tm r0 f l x))
        + ∑ x ∈ sc.Re r0 f l ∪ Bad r0 f l, Real.log (1 + u (sc.tm r0 f l x))

/-- n signatures and at most n v + 4 n q 2^γ + ⌈2 e^(h+1)⌉ q calls win with
probability at least 0.38 alpha/(h+1). -/
def PlantForges (v q n : ℕ) (γ h : ℝ) : Prop :=
  ∃ (A : PK → Early X Y M S) (T : ℕ),
    (T : ℝ) ≤ n * v + 4 * n * q * 2 ^ γ + (⌈2 * Real.exp (h + 1)⌉₊ : ℕ) * q ∧
    (∀ k, (A k).Calls n T) ∧ 0.38 * (sc.alpha / (h + 1)) ≤ sc.adv A

/-- The forger: the right side of `IneqBadSet`, with `PinningRuleBound` put in for B. -/
def ForgerExplicit : Prop :=
  ∀ (Q0 qS v q n : ℕ) (d γ h : ℝ) (u : ℕ → ℝ), sc.Bounds Q0 qS v → qS + v ≤ q → 1 ≤ q → 1 ≤ n →
    Q0 + q * n ≤ d → 0 < γ * Real.log 2 - Real.log q → (∀ t, 0 < u t) → 0 ≤ h →
    Real.log 2 + ((sc.En n fun r0 f l => ∑ x ∈ sc.Re r0 f l, Real.log (1 / u (sc.tm r0 f l x))
          + ∑ x ∈ sc.Core r0 f l, Real.log (1 + u (sc.tm r0 f l x)))
        + (∑ i ∈ Icc 1 n, Real.log (1 + u i))
          * ((3 * (sc.coreE n / n) * Real.log d + 3) / (γ * Real.log 2 - Real.log q))) / n
      ≤ sc.alpha * h →
    2 * n * Real.exp (h + 1) ≤ Fintype.card M → sc.PlantForges v q n γ h

/-- Theorem 12, first claim. -/
def LogRatioFloor : Prop :=
  ∀ (Q0 qS v q n0 N : ℕ) (γ h : ℝ), sc.Bounds Q0 qS v → qS + v ≤ q → 1 ≤ q → 1 ≤ n0 → n0 < N →
    let Λ := Real.log (N / n0)
    let d : ℝ := Q0 + q * N
    let c := (q + Q0 / n0) / Λ
    let γ' := γ * Real.log 2 - Real.log q
    0 < γ' → (1 + c + (3 * c * Real.log d + 3) / γ') * Real.log 2 ≤ sc.alpha * h →
    2 * N * Real.exp (h + 1) ≤ Fintype.card M → ∃ n, n0 < n ∧ n ≤ N ∧ sc.PlantForges v q n γ h

/-- Theorem 13, first claim. -/
def NoRewindFloorTheta : Prop :=
  ∀ (Q0 qS v q n0 N : ℕ) (γ h θ : ℝ), sc.Bounds Q0 qS v → qS + v ≤ q → 1 ≤ q → 1 ≤ n0 → n0 < N →
    0 < θ → θ ≤ 1 →
    let y := Real.log (1 / θ)
    let Λ := Real.log (N / n0)
    let d : ℝ := Q0 + q * N
    let c := (q + Q0 / n0) / Λ
    let γ' := γ * Real.log 2 - Real.log q
    0 < γ' →
    Real.log 2 + 3 * θ * (1 + y) / γ' + (v * y ^ 2 / 2 + θ * q * (y + 2) ^ 2 / 2 + Q0 / n0) / Λ
      + 3 * θ * (1 + y) * c * Real.log d / γ' ≤ sc.alpha * h →
    2 * N * Real.exp (h + 1) ≤ Fintype.card M → ∃ n, n0 < n ∧ n ≤ N ∧ sc.PlantForges v q n γ h
end Scheme
end PlainSigFloors
