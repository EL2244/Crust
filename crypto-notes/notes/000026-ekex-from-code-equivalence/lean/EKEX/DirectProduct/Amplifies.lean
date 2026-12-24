import EKEX.Observers

/-! # Procedures whose rare answers can be amplified

The direct product theorem applies the bound for one run to procedures that almost never answer. Amplitude amplification
turns such a procedure into an observer, and this is all that the theorem needs to know about Eve's size. -/

noncomputable section
namespace EKEX
open Complexity

/-- How many of the strings `l` agree with `x` at the positions `J` and have the bit `v` at the position `o`. -/
def matching {W : ℕ} (J : Finset (Fin W)) (o : Fin W) (x : Fin W → Bool) (l : List (Fin W → Bool)) (v : Bool) : ℕ :=
  l.countP fun y => (∀ i ∈ J, y i = x i) ∧ y o = v

namespace Observers
variable (O : Observers)

/-- The procedure `K` answers with probability sin² ϑ, and its answer is a sign with mean ξ. For odd `m`, observers of
size `m * U + V` can do the same with the angle `m ϑ`. The first outputs the answer, or a uniform sign if there is none, and the
second says whether there is one. Think of `U` as the number of gates of `K`, and of `V` as the cost of its qubits. -/
def Amplifies {α : Type} [Bits α] (K : α → Law (Option Bool)) (U V : ℝ) : Prop :=
  ∀ ϑ ξ : α → ℝ, (∀ x, (K x).pr (· ≠ none) = Real.sin (ϑ x) ^ 2) → (∀ x, (K x).ex weight = ξ x * Real.sin (ϑ x) ^ 2) →
    ∀ m : ℕ, Odd m → m ≤ 2 ^ 20 * U → O.Bias (fun x => ξ x * Real.sin (m * ϑ x) ^ 2) (m * U + V) ∧
      O.Bias (fun x => 2 * Real.sin (m * ϑ x) ^ 2 - 1) (m * U + V)

/-- The test `K` can be amplified together with any classical circuit that draws its input. The circuit also draws a flag,
and the procedure answers if the flag is set and the test accepts. -/
def AmplifiesTest {β : Type} [Bits β] (K : β → Law Bool) (U V : ℝ) (slack : ℕ := 1) : Prop :=
  ∀ (α : Type) [Bits α] (pre : α → Law (β × Bool)), len α ≤ 2 ^ 60 → Samples pre (2 ^ 87 * slack) →
    O.Amplifies (fun x => (pre x).bind fun y => (K y.1).map fun b => if y.2 && b then some false else none) U V

/-- `guesses m` is a list of strings. Counting those that match a given string at `n` positions or fewer, by their bit at one
more position, can be amplified together with a classical circuit before it and one after it. The first passes a sign, or
none, to the second. -/
def AmplifiesCounts {M : Type} [Bits M] {W : ℕ} (guesses : M → Law (List (Fin W → Bool))) (n : ℕ) (U V : ℝ)
    (slack : ℕ := 1) : Prop :=
  ∀ (J : Finset (Fin W)) (o : Fin W), J.card ≤ n →
  ∀ (α : Type) [Bits α] (pre : α → Law ((M × (Fin W → Bool)) × Option Bool))
    (post : (Bool → Fin 256 → Bool) × Option Bool → Law (Option Bool)),
    len α ≤ 2 ^ 60 → Samples pre (2 ^ 87 * slack) → Samples post (2 ^ 70) →
    O.Amplifies (fun x => (pre x).bind fun y => (guesses y.1.1).bind fun l =>
      post (fun v k => (matching J o y.1.2 l v).testBit k, y.2)) U V

end Observers
end EKEX
