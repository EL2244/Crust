import Shared.Complexity.Definitions.Bits
import Shared.Probability.Fourier.Definitions

/-!
# Sources, and what a party of unlimited power can guess

A bit `b : F2` also stands for the sign `bitSign b = (-1) ^ b`. A law on `V × F2` is a guessing problem: one sees the first
component and has to guess the second.
-/

noncomputable section
namespace OTThreshold
open Complexity

section
variable {V : Type} (μ : Law (V × F2))

/-- `E[Y | V = v]`, the best estimate of the sign after seeing `v`. -/
def condMean (v : V) : ℝ := (μ.cond (·.1 = v)).ex fun p => bitSign p.2

/-- How sure one is after seeing `v`: the probability of the bit's likelier value. -/
def confidence (v : V) : ℝ := (1 + |condMean μ v|) / 2

/-- The advantage `Adv(Y | V)` (Definition 9.1). The best guess is right with probability `(1 + adv μ) / 2`. -/
def adv : ℝ := μ.ex fun p => |condMean μ p.1|

/-- The mean-square advantage `Adv₂(Y | V)`. The least mean-square error of an estimate is `1 - adv₂ μ`. -/
def adv₂ : ℝ := μ.ex fun p => condMean μ p.1 ^ 2

end

/-- A source hands Alice and Bob a pair of views, and each view determines that party's output (Definition 9.5). The views
may be of any kind and size. Like every `Law`, theirs is finitely supported. -/
structure Source (X Y : Type) where
  {ViewA ViewB : Type}
  views : Law (ViewA × ViewB)
  outA : ViewA → X
  outB : ViewB → Y

/-- The sender's output in a random OT: two bits `m 0` and `m 1`. The sender is Alice. -/
abbrev Sent := F2 → F2

/-- The receiver's output in a random OT: a choice `c`, and a bit that should be `m c`. The receiver is Bob. -/
abbrev Received := F2 × F2

namespace Source

section
variable {X Y : Type} (S : Source X Y)

def outputs : Law (X × Y) := S.views.map fun v => (S.outA v.1, S.outB v.2)

/-- Alice's view, with Bob's output to be guessed. -/
def forAlice : Law (S.ViewA × Y) := S.views.map fun v => (v.1, S.outB v.2)

/-- Bob's view, with Alice's output to be guessed. -/
def forBob : Law (S.ViewB × X) := S.views.map fun v => (v.2, S.outA v.1)

/-- Two independent samples, in the second of which the parties exchange roles. -/
def bothWays : Source (X × Y) (Y × X) where
  views := (S.views.prod S.views).map fun (v, w) => ((v.1, w.2), (v.2, w.1))
  outA := Prod.map S.outA S.outB
  outB := Prod.map S.outB S.outA

end

/-! ## Pairs of bits

The paper's `α`, `a` and `b` are `S.correlation`, `adv₂ S.forAlice` and `adv₂ S.forBob`. -/

section
variable (S : Source F2 F2)

/-- `E[XY]`, for the two signs. -/
def correlation : ℝ := S.views.ex fun v => bitSign (S.outA v.1) * bitSign (S.outB v.2)

/-- The probability that the two bits are equal. -/
def agreement : ℝ := S.views.pr fun v => S.outA v.1 = S.outB v.2

/-- Neither party is ever more than `p` sure of the other's bit. -/
def AtMostSure (p : ℝ) : Prop := ∀ v ∈ S.views.support, confidence S.forAlice v.1 ≤ p ∧ confidence S.forBob v.2 ≤ p

/-- A passive unfair noisy channel, used on a uniform bit (Definition 10.6). It flips the bit with probability `δ`. The views
hold side information, of any form, that lowers each party's error about the other's bit to `γ`. -/
structure IsUnfairChannel (γ δ : ℝ) : Prop where
  flips : S.outputs = do let x ← unif F2; let e ← bernoulliBit δ; return (x, x + e)
  sideInformation : ∀ v ∈ S.views.support, confidence S.forAlice v.1 = 1 - γ ∧ confidence S.forBob v.2 = 1 - γ

end

/-! ## Random OT -/

section
variable (S : Source Sent Received)

/-- The probability that the receiver's bit is not `m c`. -/
def error : ℝ := S.outputs.pr fun (m, c, bit) => bit ≠ m c

/-- The sender's view, with the choice `c` to be guessed. -/
def forSender : Law (S.ViewA × F2) := S.views.map fun v => (v.1, (S.outB v.2).1)

/-- The receiver's view and the true `m c`, with `m (1 - c)` to be guessed. -/
def forReceiver : Law ((S.ViewB × F2) × F2) := S.views.map fun v =>
  let m := S.outA v.1
  let c := (S.outB v.2).1
  ((v.2, m c), m (1 - c))

/-- A `(p, q, ε)`-weak OT (Definition 9.3). The sender is not told whether an error occurred. -/
structure IsWeakOT (p q ε : ℝ) : Prop where
  sender : adv S.forSender ≤ p
  receiver : adv S.forReceiver ≤ q
  error : S.error ≤ ε

end
end Source

/-- Both parties see a fair coin. Alice copies it with error `s`, and Bob with error `t`. -/
def noisyCopies (s t : ℝ) : Source F2 F2 where
  views := do
    let z ← unif F2
    let e ← bernoulliBit s
    let e' ← bernoulliBit t
    return ((z, z + e), (z, z + e'))
  outA := Prod.snd
  outB := Prod.snd

/-- Rabin's channel. Bob's bit reaches Alice half of the time, and otherwise she outputs a bit of her own. Bob does not see
which happened. -/
def rabinChannel : Source F2 F2 where
  views := do
    let y ← unif F2
    let arrives ← unif Bool
    let own ← unif F2
    return ((arrives, if arrives then y else own), y)
  outA := Prod.snd
  outB := id

end OTThreshold
