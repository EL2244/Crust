import RedrawFloors.FloorStatements
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
/-! # Statement of `KeySigLenFloor`: the late-redraw game with Rewind -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-- The forger after its last signing call; Rewind tells whether it took effect. -/
inductive LateR (X Y M S : Type) : Type 1
  | giveup : LateR X Y M S
  | out (m : M) (s : S) : LateR X Y M S
  | query (x : X) (k : Y → LateR X Y M S) : LateR X Y M S
  | sample (x : X) (k : Y → LateR X Y M S) : LateR X Y M S
  | rewind (x : X) (y : Y) (k : Bool → LateR X Y M S) : LateR X Y M S
  | coin (Ω : Type) [Fintype Ω] (L : Law Ω) (k : Ω → LateR X Y M S) : LateR X Y M S

/-- The forger while it may still sign: no Sample, no Rewind. -/
inductive EarlyR (X Y M S : Type) : Type 1
  | late (a : LateR X Y M S) : EarlyR X Y M S
  | query (x : X) (k : Y → EarlyR X Y M S) : EarlyR X Y M S
  | sign (m : M) (k : S → EarlyR X Y M S) : EarlyR X Y M S
  | coin (Ω : Type) [Fintype Ω] (L : Law Ω) (k : Ω → EarlyR X Y M S) : EarlyR X Y M S

variable {X Y M R0 R SK PK S : Type}

/-- At most T calls (Query, Sample or Rewind) on every branch. -/
def LateR.Calls : LateR X Y M S → ℕ → Prop
  | .giveup, _ => True
  | .out _ _, _ => True
  | .query _ k, T => 1 ≤ T ∧ ∀ y, (k y).Calls (T - 1)
  | .sample _ k, T => 1 ≤ T ∧ ∀ y, (k y).Calls (T - 1)
  | .rewind _ _ k, T => 1 ≤ T ∧ ∀ b, (k b).Calls (T - 1)
  | @LateR.coin _ _ _ _ _ _ _ k, T => ∀ ω, (k ω).Calls T

def EarlyR.Calls : EarlyR X Y M S → ℕ → ℕ → Prop
  | .late a, _, T => a.Calls T
  | .query _ k, N, T => 1 ≤ T ∧ ∀ y, (k y).Calls N (T - 1)
  | .sign _ k, N, T => 1 ≤ N ∧ ∀ s, (k s).Calls (N - 1) T
  | @EarlyR.coin _ _ _ _ _ _ _ k, N, T => ∀ ω, (k ω).Calls N T

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

/-- pay m s f = the chance that the final verifier accepts (m, s) on the oracle f.
tab = the pairs returned by the forger's Sample calls; Rewind works only to these. -/
def winLateR (pay : M → S → (X → Y) → ℝ) (signed : List M) :
    LateR X Y M S → (X → Y) → List (X × Y) → ℝ
  | .giveup, _, _ => 0
  | .out m s, f, _ => if m ∈ signed then 0 else pay m s f
  | .query x k, f, tab => winLateR pay signed (k (f x)) f tab
  | .sample x k, f, tab =>
      (sc.μ x).E fun y => winLateR pay signed (k y) (Function.update f x y) ((x, y) :: tab)
  | .rewind x y k, f, tab =>
      if (x, y) ∈ tab then winLateR pay signed (k true) (Function.update f x y) tab
      else winLateR pay signed (k false) f tab
  | @LateR.coin _ _ _ _ _ _ L k, f, tab => L.E fun ω => winLateR pay signed (k ω) f tab

def winEarlyR (pay : M → S → (X → Y) → ℝ) (sk : SK) (f : X → Y) : EarlyR X Y M S → List M → ℝ
  | .late a, signed => sc.winLateR pay signed a f []
  | .query x k, signed => winEarlyR pay sk f (k (f x)) signed
  | .sign m k, signed =>
      sc.coin.E fun r => winEarlyR pay sk f (k ((sc.Sign sk m r).run f)) (m :: signed)
  | @EarlyR.coin _ _ _ _ _ _ L k, signed => L.E fun ω => winEarlyR pay sk f (k ω) signed

def advR (pay : PK → M → S → (X → Y) → ℝ) (A : PK → EarlyR X Y M S) : ℝ :=
  sc.EW fun r0 f => sc.winEarlyR (pay (sc.pk r0 f)) (sc.sk r0 f) f (A (sc.pk r0 f)) []

/-- The coinless verifier of the scheme. -/
def verPay (k : PK) (m : M) (s : S) (f : X → Y) : ℝ := ind ((sc.Ver k m s).run f = true)

/-- The set of cells Ver reads is fixed by (pk, m, s). -/
def DetQuery : Prop :=
  ∀ k m s f g, ((sc.Ver k m s).calls f).toFinset = ((sc.Ver k m s).calls g).toFinset

def sKeySig (L γ δ : ℝ) (Q0 : ℕ) : ℝ := (L + 5 + Real.logb 2 (1 / δ)) / (γ - Real.logb 2 Q0)

def callsKeySig (L γ δ : ℝ) (Q0 qS v : ℕ) : ℝ :=
  v + Q0 * 2 ^ γ / δ
    + (⌈2 ^ (sKeySig L γ δ Q0 + 1) * Real.log (1 / δ) / δ⌉₊ : ℕ) * (qS + v : ℝ)
    + v * (v * 2 ^ γ / δ + 2)

variable [Fintype PK] [Fintype S]

/-- `KeySigLenFloor`, coinless verifier.  At most 2^(L+2) pairs (pk, s), as for strings of at most
|pk| and l bits with L = |pk| + l. -/
def KeySigLenFloor : Prop :=
  ∀ (Q0 qS v : ℕ) (L γ δ : ℝ), sc.Bounds Q0 qS v → sc.DetQuery →
    (Fintype.card PK * Fintype.card S : ℝ) ≤ 2 ^ (L + 2) →
    2 ≤ Q0 → Real.logb 2 Q0 < γ → 0 < δ → δ ≤ 1 →
    2 ^ (sKeySig L γ δ Q0 + 1) / δ ≤ Fintype.card M →
    ∃ (A : PK → EarlyR X Y M S) (T : ℕ), (T : ℝ) ≤ callsKeySig L γ δ Q0 qS v ∧
      (∀ k, (A k).Calls 1 T) ∧ sc.alpha - 5 * δ ≤ sc.advR sc.verPay A

/-- `KeySigLenFloor`, coins in the decision.  The verifier reads the list cells k m s (at most v cells)
and decides by dec from its coin and the answers; sc.Ver is not used.
alphaC = completeness on a uniform message. -/
def KeySigLenFloorCoins : Prop :=
  ∀ (C : Type) [Fintype C] (lawC : Law C) (cells : PK → M → S → List X)
    (dec : C → PK → M → S → List Y → Bool) (Q0 qS v : ℕ) (L γ δ av : ℝ),
    let pay : PK → M → S → (X → Y) → ℝ := fun k m s f =>
      lawC.E fun c => ind (dec c k m s ((cells k m s).map f) = true)
    let honest : R0 → (X → Y) → M × R → ℝ := fun r0 f ρ =>
      pay (sc.pk r0 f) ρ.1 ((sc.Sign (sc.sk r0 f) ρ.1 ρ.2).run f) f
    let alphaC : ℝ := sc.EW fun r0 f => sc.rho.E fun ρ => honest r0 f ρ
    let alpha' : ℝ := sc.EW fun r0 f => sc.rho.E fun ρ => ind (av ≤ honest r0 f ρ)
    (∀ r0, (sc.Gen r0).Depth Q0) → (∀ k m r, (sc.Sign k m r).Depth qS) →
    (∀ k m s, (cells k m s).length ≤ v) →
    (Fintype.card PK * Fintype.card S : ℝ) ≤ 2 ^ (L + 2) →
    2 ≤ Q0 → Real.logb 2 Q0 < γ → 0 < δ → δ ≤ 1 → 0 ≤ av →
    2 ^ (sKeySig L γ δ Q0 + 1) / δ ≤ Fintype.card M →
    alphaC - av ≤ alpha' ∧
    ∃ (A : PK → EarlyR X Y M S) (T : ℕ), (T : ℝ) ≤ callsKeySig L γ δ Q0 qS v ∧
      (∀ k, (A k).Calls 1 T) ∧ av * (alpha' - 5 * δ) ≤ sc.advR pay A

/-- The level form: if no one-signature forger with T ≥ 1 calls beats T 2^-lam, and messages have
lam bits, then |pk| + l ≥ (lam - O(log q + log Q0 + log 1/alpha))^2, with explicit constants. -/
def KeySigLenFloorLevel : Prop :=
  ∀ (Q0 qS v : ℕ) (L lam : ℝ), sc.Bounds Q0 qS v → sc.DetQuery →
    (Fintype.card PK * Fintype.card S : ℝ) ≤ 2 ^ (L + 2) → 2 ≤ Q0 → 0 < sc.alpha →
    (2 : ℝ) ^ lam ≤ Fintype.card M →
    (∀ (A : PK → EarlyR X Y M S) (T : ℕ), 1 ≤ T → (∀ k, (A k).Calls 1 T) →
      sc.advR sc.verPay A ≤ T / 2 ^ lam) →
    3 * Real.logb 2 (10 * (Q0 + qS + v) / sc.alpha) < lam →
    (lam - 3 * Real.logb 2 (10 * (Q0 + qS + v) / sc.alpha)) ^ 2
      ≤ L + 5 + Real.logb 2 (10 / sc.alpha)

end Scheme
end PlainSigFloors
