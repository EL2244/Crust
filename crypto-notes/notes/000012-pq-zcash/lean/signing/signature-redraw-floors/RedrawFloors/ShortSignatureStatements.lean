import RedrawFloors.LevelFloorStatements
import RedrawFloors.RewindStatements
/-! # Statements on signature length: Theorems 16 and 20, and large key generation
Signatures of at most l bits: a finite type S with at most 2^(l+1) elements. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

def Q.map {α β : Type} (g : α → β) : Q X Y α → Q X Y β
  | .ret a => .ret (g a)
  | .ask x k => .ask x fun y => (k y).map g

def LateR.NoRew : LateR X Y M S → Prop
  | .giveup => True
  | .out _ _ => True
  | .query _ k => ∀ y, (k y).NoRew
  | .sample _ k => ∀ y, (k y).NoRew
  | .rewind _ _ _ => False
  | @LateR.coin _ _ _ _ _ _ _ k => ∀ ω, (k ω).NoRew

def EarlyR.NoRew : EarlyR X Y M S → Prop
  | .late a => a.NoRew
  | .query _ k => ∀ y, (k y).NoRew
  | .sign _ k => ∀ s, (k s).NoRew
  | @EarlyR.coin _ _ _ _ _ _ _ k => ∀ ω, (k ω).NoRew

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] [Fintype S]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

/-- Some forger with at most N signatures and T calls wins with probability at least p. -/
def Forges (pay : PK → M → S → (X → Y) → ℝ) (N : ℕ) (T p : ℝ) (noRewind : Prop) : Prop :=
  ∃ (A : PK → EarlyR X Y M S) (T' : ℕ), (T' : ℝ) ≤ T ∧ (∀ k, (A k).Calls N T') ∧
    (noRewind → ∀ k, (A k).NoRew) ∧ p ≤ sc.advR pay A

/-- `CoinlessFloor`, coinless verifier. -/
def CoinlessFloor : Prop :=
  ∀ (Q0 qS v J t0 s : ℕ) (q l γ d1 η δ : ℝ), sc.Bounds Q0 qS v → sc.DetQuery → 1 ≤ v →
    (qS : ℝ) ≤ q → (v : ℝ) ≤ q → 0 ≤ l → (Fintype.card S : ℝ) ≤ 2 ^ (l + 1) →
    0 < d1 → d1 ≤ 1 → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → 0 < γ →
    s = min v ⌈(l + 1 + Real.logb 2 (1 / d1)) / γ⌉₊ →
    1 ≤ J → 1 ≤ t0 → (Q0 : ℝ) ≤ q * t0 →
    4 * RA η q s J ^ 2 * Real.log (1 / δ) / (J * η) ^ 2 ≤ t0 →
    3 * Real.log (1 / δ) / (J * η) ≤ t0 →
    Q0 * (J * Real.log 2) / (η * s) ≤ t0 →
    2 * (t0 * 2 ^ J : ℕ) / epsA η q s J ≤ Fintype.card M →
    sc.Forges sc.verPay (t0 * 2 ^ J)
      ((t0 * 2 ^ J * v + ⌈2 * Real.log (1 / δ) / epsA η q s J⌉₊ * (qS + v) : ℕ)
        + v * (v * 2 ^ γ / δ + 2))
      (sc.alpha - d1 - η - 4 * δ) False

/-- The conclusion of Lemma 5 for N signatures, d planted steps, α₀ = a and the bound h, with
`extra` more calls and success w p.  The two choices of (p, ε) are written with ε = exp (-H). -/
def Assembled (pay : PK → M → S → (X → Y) → ℝ) (N v q : ℕ) (d γ a h extra w : ℝ) (noRewind : Prop) :
    Prop :=
  ∀ H p : ℝ, (H = h + 1 ∧ p = a / (h + 1) ∨ H = 2 * h ∧ p = a / 2) →
    2 * N * Real.exp H ≤ Fintype.card M →
    sc.Forges pay N (N * v + 4 * d * 2 ^ γ / p + (⌈2 * Real.exp H⌉₊ : ℕ) * q + extra) (w * p) noRewind

/-- Theorem 16, first claim: ζ j is the drop and w j the verifier's share at scale j.
For a coinless verifier, pay = sc.verPay and av = 1. -/
def ScaleFloor (pay : PK → M → S → (X → Y) → ℝ) (av : ℝ) : Prop :=
  ∀ (Q0 qS v q g0 r : ℕ) (l δ : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → qS + v ≤ q →
    (Fintype.card S : ℝ) ≤ 2 ^ (l + 1) → 1 ≤ g0 → Q0 ≤ q * g0 → 0 < δ → δ < sc.alpha →
    r = ⌈2 * q * v / δ⌉₊ →
    ∃ ζ w : ℕ → ℝ, (∀ j, 0 ≤ ζ j ∧ 0 ≤ w j) ∧
      (∀ J, ∑ j ∈ range J, ζ j ≤ (sc.alpha * (l + 1) + 1) * Real.log 2 ∧
        ∑ j ∈ range J, w j ≤ sc.alpha * v) ∧
      ∀ (j n : ℕ) (γ γ2 θ h : ℝ), n = 2 * q * (g0 * r ^ j) →
        γ2 = γ * Real.log 2 - Real.log (v * r) → 0 < γ2 → 0 < θ →
        (ζ j + 2) / γ2 * Real.log (1 + 1 / θ) + θ * w j + 2 * Real.log 2 ≤ (sc.alpha - δ) * h →
        sc.Assembled pay n v q (n * r / 2) γ (sc.alpha - δ) h 0 (0.38 * av) True

/-- Theorem 16, second claim: the best of J scales. -/
def BestScaleFloor (pay : PK → M → S → (X → Y) → ℝ) (av : ℝ) : Prop :=
  ∀ (Q0 qS v q g0 r J : ℕ) (l δ γ γ2 s h : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → qS + v ≤ q → 0 ≤ l →
    (Fintype.card S : ℝ) ≤ 2 ^ (l + 1) → 1 ≤ g0 → Q0 ≤ q * g0 → 0 < δ → δ < sc.alpha →
    r = ⌈2 * q * v / δ⌉₊ → 1 ≤ J → γ2 = γ * Real.log 2 - Real.log (v * r) → 0 < γ2 →
    s = ((sc.alpha * (l + 1) + 1) * Real.log 2 + 2 * J) / γ2 →
    s / J * Real.log (Real.exp 1 + Real.exp 1 * sc.alpha * v / s) + 2 * Real.log 2
      ≤ (sc.alpha - δ) * h →
    ∃ j < J, ∀ n : ℕ, n = 2 * q * (g0 * r ^ j) →
      sc.Assembled pay n v q (n * r / 2) γ (sc.alpha - δ) h 0 (0.38 * av) True

/-- Theorem 20. -/
def FixedScaleFloor (pay : PK → M → S → (X → Y) → ℝ) (av : ℝ) : Prop :=
  ∀ (Q0 qS v q g0 r : ℕ) (l δ γ0 l' : ℝ), sc.Bounds Q0 qS v → sc.DetQuery → 1 ≤ v → qS + v ≤ q →
    (Fintype.card S : ℝ) ≤ 2 ^ (l + 1) → 1 ≤ g0 → Q0 ≤ q * g0 → 0 < δ → δ < sc.alpha → 2 ≤ γ0 →
    l' = (sc.alpha * (l + 2) + 1) * Real.log 2 →
    r = ⌈2 * q * max 1 (l' / ((γ0 - 1) * Real.log 2)) / δ⌉₊ →
    ∃ ζ ι : ℕ → ℝ, (∀ j, 0 ≤ ζ j ∧ 0 ≤ ι j) ∧
      (∀ J, ∑ j ∈ range J, (ζ j + (γ0 - 1) * Real.log 2 * ι j) ≤ l') ∧
      ∀ (j n : ℕ) (γ γ2 h : ℝ), n = 2 * q * (g0 * r ^ j) →
        γ2 = γ * Real.log 2 - Real.log (v * r) → 0 < γ2 →
        ((ζ j + 2) / γ2 + ι j + 2) * Real.log 2 ≤ (sc.alpha - δ) * h →
        sc.Assembled pay n v q (n * r / 2) γ (sc.alpha - δ) h (v * (8 * v * 2 ^ γ0 + 2)) (0.3 * av) False

/-- Coins in the decision only.  pay = the chance that the real verifier accepts; sc.Ver is any
coinless tree that accepts only 'accepting' answers (pay ≥ av), and accepts all of them.  Then
alpha' = sc.alpha ≥ alpha - av, and every forger against sc.Ver wins with av times its chance. -/
def CoinTransfer : Prop :=
  ∀ (pay : PK → M → S → (X → Y) → ℝ) (av : ℝ), 0 ≤ av → (∀ k m s f, 0 ≤ pay k m s f) →
    (∀ k m s f, pay k m s f ≤ 1) →
    (∀ k m s f, (sc.Ver k m s).run f = true ↔ av ≤ pay k m s f) →
    (sc.EW fun r0 f => sc.rho.E fun ρ =>
      pay (sc.pk r0 f) ρ.1 ((sc.Sign (sc.sk r0 f) ρ.1 ρ.2).run f) f) - av ≤ sc.alpha ∧
    ∀ N T p nr, sc.Forges sc.verPay N T p nr → sc.Forges pay N T (av * p) nr

/-- The chance that a verifier whose coin enters only its decision (VerC, a tree that ends in a map from coins to verdicts) accepts, over the coin law lawC. -/
def coinPay {C : Type} [Fintype C] (lawC : Law C) (VerC : PK → M → S → Q X Y (C → Bool))
    (k : PK) (m : M) (s : S) (f : X → Y) : ℝ :=
  lawC.E fun c => ind ((VerC k m s).run f c = true)

/-- The scheme whose verifier makes the calls of VerC and accepts the 'accepting' answers. -/
def thresh {C : Type} [Fintype C] (lawC : Law C) (VerC : PK → M → S → Q X Y (C → Bool)) (av : ℝ) :
    Scheme X Y M R0 R SK PK S :=
  { sc with Ver := fun k m s =>
      (VerC k m s).map fun d => decide (av ≤ lawC.E fun c => ind (d c = true)) }

/-- Theorems 16 and 20 against VerC: α' is the completeness of thresh, and success is scaled by av. -/
def CoinScaleFloors : Prop :=
  ∀ (C : Type) [Fintype C] (lawC : Law C) (VerC : PK → M → S → Q X Y (C → Bool)) (av : ℝ), 0 ≤ av →
    let sc' := sc.thresh lawC VerC av
    let pay := coinPay lawC VerC
    (∀ k m s, (∀ f, (sc'.Ver k m s).calls f = (VerC k m s).calls f) ∧
      ∀ n, (sc'.Ver k m s).Depth n ↔ (VerC k m s).Depth n) ∧
    (∀ A, sc'.advR pay A = sc.advR pay A) ∧
    (sc.EW fun r0 f => sc.rho.E fun ρ =>
      pay (sc.pk r0 f) ρ.1 ((sc.Sign (sc.sk r0 f) ρ.1 ρ.2).run f) f) - av ≤ sc'.alpha ∧
    sc'.ScaleFloor pay av ∧ sc'.BestScaleFloor pay av ∧ sc'.FixedScaleFloor pay av
end Scheme

/-- Corollary 17(i).  Read o(·) as: for all ε > 0 and c there are η > 0 and K. -/
def ShortSigForged : Prop :=
  ∀ (ε : ℝ) (c : ℕ), 0 < ε → ∃ η K : ℝ, 0 < η ∧ ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y]
    [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] [Fintype S] (sc : Scheme X Y M R0 R SK PK S)
    (Q0 qS v q : ℕ) (lam l : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → qS + v ≤ q →
    (q : ℝ) ≤ lam ^ c → (Q0 : ℝ) ≤ lam ^ c → 1 / 2 ≤ sc.alpha → (2 : ℝ) ^ lam ≤ Fintype.card M →
    K ≤ lam → 0 ≤ l → (Fintype.card S : ℝ) ≤ 2 ^ (l + 1) → l ≤ η * lam ^ 3 / Real.logb 2 lam ^ 2 →
    ∃ N : ℕ, (N : ℝ) ≤ 2 ^ (ε * lam) ∧ sc.Forges sc.verPay N (2 ^ (ε * lam)) 0.04 True

/-- Corollary 21(i), for a verifier VerC with fixed calls and a randomized decision; sc.Ver is not used. -/
def ShortSigForgedFixed : Prop :=
  ∀ (ε : ℝ) (c : ℕ), 0 < ε → ∃ η K : ℝ, 0 < η ∧ ∀ (X Y M R0 R SK PK S C : Type) [Fintype X] [Fintype Y]
    [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] [Fintype S] [Fintype C]
    (sc : Scheme X Y M R0 R SK PK S) (lawC : Law C) (VerC : PK → M → S → Q X Y (C → Bool))
    (Q0 qS v q : ℕ) (lam l : ℝ),
    (∀ r0, (sc.Gen r0).Depth Q0) → (∀ k m r, (sc.Sign k m r).Depth qS) → (∀ k m s, (VerC k m s).Depth v) →
    (∀ k m s f g, ((VerC k m s).calls f).toFinset = ((VerC k m s).calls g).toFinset) →
    1 ≤ v → qS + v ≤ q → (q : ℝ) ≤ lam ^ c → (Q0 : ℝ) ≤ lam ^ c →
    1 / 2 ≤ (sc.EW fun r0 f => sc.rho.E fun ρ =>
      Scheme.coinPay lawC VerC (sc.pk r0 f) ρ.1 ((sc.Sign (sc.sk r0 f) ρ.1 ρ.2).run f) f) →
    (2 : ℝ) ^ lam ≤ Fintype.card M →
    K ≤ lam → 0 ≤ l → (Fintype.card S : ℝ) ≤ 2 ^ (l + 1) → l ≤ η * lam ^ 3 / Real.logb 2 lam →
    ∃ N : ℕ, (N : ℝ) ≤ 2 ^ (ε * lam) ∧
      sc.Forges (Scheme.coinPay lawC VerC) N (2 ^ (ε * lam)) (1 / 250) False
end PlainSigFloors
