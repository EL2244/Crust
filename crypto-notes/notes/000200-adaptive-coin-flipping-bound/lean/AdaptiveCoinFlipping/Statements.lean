import AdaptiveCoinFlipping.Definitions

/-!
# What is proved

`P.CanForce k b p` says that an adaptive adversary with at most `k` corruptions can make the outcome of `P` equal to
`b` with probability at least `p`.
-/

namespace AdaptiveCoinFlipping

open Filter Real Topology

/-! ## No coin flip beats majority by much -/

/-- **Theorem 1.1.** In every finite protocol, `5 √(n ln(1/ε))` adaptive corruptions force one of the two outcomes
with probability at least `1 - 2ε`. -/
def MainTheorem : Prop :=
  ∀ (n : ℕ) (M : Type) [Nonempty M] (P : Protocol n M) (ε : ℝ), 0 < ε → ε < 1 / 2 →
    ∃ b, P.CanForce (5 * √(n * log (1 / ε))) b (1 - 2 * ε)

/-- The headline: `12 √n` corruptions force one of the two outcomes 99% of the time. -/
def TwelveRootN : Prop :=
  ∀ (n : ℕ) (M : Type) [Nonempty M] (P : Protocol n M), ∃ b, P.CanForce (12 * √n) b 0.99

/-- **The conjecture of Ben-Or and Linial.** No finite protocol withstands more than `O(√n)` adaptive corruptions. -/
def BenOrLinialConjecture : Prop :=
  ∀ (M : ℕ → Type) [∀ n, Nonempty (M n)] (P : ∀ n, Protocol n (M n)) (k : ℕ → ℝ),
    Withstands P k → ∃ C : ℝ, ∀ᶠ n in atTop, k n ≤ C * √n

/-! ## Majority shows that the bound is tight -/

/-- Against majority, the best use of `k` corruptions is to add `k` votes for `b` to `n - k` fair ones. -/
def MajorityBestAttack : Prop :=
  ∀ (n k : ℕ) (b : Bool) (p : ℝ), k ≤ n →
    ((majority n).CanForce k b p ↔
      p ≤ (binomial (n - k) (1 / 2)).pr fun heads => if b then n < 2 * (heads + k) else 2 * heads ≤ n)

open ProbabilityTheory in
/-- The standard normal distribution function. -/
noncomputable def Φ (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- As `n` grows, the best probability that `c √n` corruptions attain against majority tends to `Φ c`. -/
def MajorityLimit : Prop :=
  ∀ (c p : ℝ) (b : Bool), 0 ≤ c →
    (p < Φ c → ∀ᶠ n in atTop, (majority n).CanForce (c * √n) b p) ∧
    (Φ c < p → ∀ᶠ n in atTop, ¬(majority n).CanForce (c * √n) b p)

/-- Majority withstands any constant multiple of `√n` corruptions. -/
def MajorityWithstands : Prop := ∀ C : ℝ, 0 ≤ C → Withstands majority fun n => C * √n

/-- For large `n`, the number of corruptions that forces an outcome of majority 99% of the time lies between `2.3 √n`
and `2.4 √n`. -/
def MajorityNinetyNinePercent : Prop :=
  ∀ b, ∀ᶠ n in atTop, ¬(majority n).CanForce (2.3 * √n) b 0.99 ∧ (majority n).CanForce (2.4 * √n) b 0.99

/-- Theorem 1.1 has the correct dependence on `ε`: for every small `ε`, it is false without the factor 5. -/
def DependenceOnEpsilon : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
    ∀ᶠ n in atTop, ¬∃ b, (majority n).CanForce (√(n * log (1 / ε))) b (1 - 2 * ε)

/-! ## The protocol decides which outcome can be forced -/

/-- The veto protocol is nearly fair. One corruption forces tails, but forcing heads means corrupting almost
everyone. -/
def VetoIsOneSided : Prop :=
  Tendsto (fun n => ((veto n).outcome .idle).mass true) atTop (𝓝 (1 / 2)) ∧
  (∀ n ≥ 1, (veto n).CanForce 1 false 1) ∧
  ∀ (n : ℕ) (k ε : ℝ), (veto n).CanForce k true (1 - ε) → (1 - 2 * ε) * n ≤ k

/-! ## What the model includes -/

/-- Without corruptions the adversary has no influence. -/
def NoCorruptions : Prop :=
  ∀ (n : ℕ) (M : Type) [Nonempty M] (P : Protocol n M) (b : Bool) (p : ℝ),
    P.CanForce 0 b p ↔ p ≤ (P.outcome .idle).mass b

/-- The adversary is adaptive: it can wait to see who is elected, and then one corruption obtains with certainty any
side of the coin that an honest leader might toss. -/
def ElectionsFail : Prop :=
  ∀ (n : ℕ) (M : Type) (toss : Law M) (side : M → Bool) (election : Protocol n M) (leader : List M → Fin n),
    ∀ a ∈ toss.support, (leaderTosses toss side election leader).CanForce 1 (side a) 1

/-- Theorem 1.1 for players who keep private coins, drawn independently from the laws `coins i`. Again every
transcript under attack is one that honest players might have produced. -/
def MainTheoremPrivateCoins : Prop :=
  ∀ (n : ℕ) (M R : Type) [Nonempty M] (P : PrivateCoinProtocol n M R) (coins : Fin n → Law R) (ε : ℝ),
    0 < ε → ε < 1 / 2 →
    ∃ (b : Bool) (A : Adversary n M),
      (∀ r ∈ (Law.pi coins).support, ∃ r' ∈ (Law.pi coins).support, P.run A r = P.run .idle r') ∧
      A.CorruptsAtMost (5 * √(n * log (1 / ε))) ∧
      1 - 2 * ε ≤ (Law.pi coins).pr fun r => (P.run A r).2 = b

/-- Honest players run a `Protocol.round` as if they all spoke at once. So Theorem 1.1 covers protocols that run in
rounds, given the convention that the adversary can corrupt players in the middle of a round. -/
def HonestRound : Prop :=
  ∀ (n : ℕ) (M : Type) [Nonempty M] (μ : Fin n → Law M) (next : List M → Protocol n M),
    (Protocol.round μ next).outcome .idle = (Law.pi μ).bind fun a => (next (List.ofFn a)).outcome .idle

/-- An adversary that tosses coins, and so is a random `Adversary`, does no better than the best deterministic one.
So the limits on attacking majority and the veto hold for it too. -/
def CoinsDoNotHelp : Prop :=
  ∀ (n : ℕ) (M : Type) (P : Protocol n M) (𝒜 : Law (Adversary n M)) (k : ℝ) (b : Bool),
    (∀ A ∈ 𝒜.support, P.Allows A ∧ A.CorruptsAtMost k) → P.CanForce k b ((𝒜.bind fun A => P.outcome A).mass b)

/-- An adversary that also chooses who speaks next gains nothing against majority or the veto, which only count
messages that all players draw from the same law. -/
def OrderDoesNotHelp : Prop :=
  ∀ (n : ℕ) (M : Type) (μ : Law M) (f : List M → Bool) (P : Protocol n M), P.InSomeOrder μ f → ∀ k b p,
    P.CanForce k b p ↔ (Protocol.round (n := n) (fun _ => μ) fun messages => .output (f messages)).CanForce k b p

end AdaptiveCoinFlipping
