import LpnToLwe.Definitions

/-!
# LPN implies LWE with a small modulus

The modulus and the width are arbitrary functions of the dimension `n`, so each statement covers the worst choice at
every `n`. A modulus that is a power of two is written `2 ^ J n`.
-/

noncomputable section
namespace LpnToLwe
open Cryptography Filter Real

/-! ## The conclusions -/

/-- LWE is hard for every power of two `Q ≤ bound n` and every width `s ≥ 1`. -/
def LWEHardUpTo (bound : ℕ → ℝ) : Prop :=
  ∀ (J : ℕ → ℕ) (s : ℕ → ℝ), (∀ᶠ n in atTop, 2 ^ J n ≤ bound n ∧ 1 ≤ s n) → LWEHard (fun n => 2 ^ J n) s

/-- LWE is hard for every modulus `q ≤ 2 ^ poly(n)` and every width `s ≥ max (n ^ ε) (q / n ^ (1/2 - ε))`. -/
def LWEHardForEveryModulus (ε : ℝ) : Prop :=
  ∀ (q : ℕ → ℕ) [∀ n, NeZero (q n)] (s : ℕ → ℝ) (C : ℕ),
    (∀ᶠ n : ℕ in atTop, q n ≤ 2 ^ n ^ C ∧ max ((n : ℝ) ^ ε) (q n / (n : ℝ) ^ (1 / 2 - ε)) ≤ s n) → LWEHard q s

/-- Learning with rounding is hard from every power of two `Q ≤ bound n` to every power of two `Q' ≤ Q / √(log n)`. -/
def LWRHardUpTo (bound : ℕ → ℝ) : Prop :=
  ∀ J J' : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 2 ^ J n ≤ bound n ∧ 2 ^ J' n ≤ 2 ^ J n / √(logb 2 n)) →
    LWRHard (fun n => 2 ^ J n) fun n => 2 ^ J' n

/-! ## The three theorems -/

/-- **Theorem 1.1.** If LPN is hard at one noise rate `k ^ (-φ)`, then for every `C`, LWE is hard up to the modulus
`2 ^ (C √(log n))`. -/
def FromLPNAlone : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ → ∀ C : ℝ, LWEHardUpTo fun n => 2 ^ (C * √(logb 2 n))

/-- **Theorem 1.2.** If moreover a subexponentially hard one-way function exists, then for some `c > 0`, LWE is hard up
to the modulus `n ^ c`. -/
def WithOneWayFunction : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ → OneWayFunctionExists Subexponentially →
    ∃ c : ℝ, 0 < c ∧ LWEHardUpTo fun n => n ^ c

/-- The one-way function of Theorem 1.2 can be LPN itself, at this or any other rate (Lemma 14.2). -/
def FromSubexponentialLPN : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ → ∀ ψ : ℝ, 0 < ψ → ψ < 1 → SubexponentialLPN ψ →
    ∃ c : ℝ, 0 < c ∧ LWEHardUpTo fun n => n ^ c

/-- **Theorem 1.3.** If LPN is hard at every noise rate `k ^ (-φ)`, and an exponentially hard one-way function runs in
linear space, then LWE is hard (a) up to the modulus `n ^ (1/2 - ε)`, and (b) with wider errors, for every modulus. -/
def NearlySquareRoot : Prop :=
  (∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ) → LinearSpaceOneWay → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    LWEHardUpTo (fun n => n ^ (1 / 2 - ε)) ∧ LWEHardForEveryModulus ε

/-! ## Learning with rounding (Proposition 11.3) -/

/-- Theorem 1.1 also holds for learning with rounding. -/
def RoundingFromLPNAlone : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ → ∀ C : ℝ, LWRHardUpTo fun n => 2 ^ (C * √(logb 2 n))

/-- So does Theorem 1.2. -/
def RoundingWithOneWayFunction : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ → OneWayFunctionExists Subexponentially →
    ∃ c : ℝ, 0 < c ∧ LWRHardUpTo fun n => n ^ c

/-! ## Weak one-wayness is enough (Section 14.1) -/

/-- Theorem 1.2 and its version for rounding, with the hypothesis of Section 14.1. -/
def WithWeakOneWayFunction : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ → WeakSubexponentialOneWay →
    ∃ c : ℝ, 0 < c ∧ LWEHardUpTo (fun n => n ^ c) ∧ LWRHardUpTo fun n => n ^ c

/-- Theorem 1.3, with the hypothesis of Section 14.1. -/
def NearlySquareRootWithWeakOneWayFunction : Prop :=
  (∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ) → WeakLinearSpaceOneWay → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    LWEHardUpTo (fun n => n ^ (1 / 2 - ε)) ∧ LWEHardForEveryModulus ε

end LpnToLwe
