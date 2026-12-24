import PlantedClique.Machines.Protocol
import PlantedClique.Tradeoff.Definitions

/-!
# From experiments to Turing machines

The analysis treats a protocol as an *experiment*: one probability law, with real probabilities and all secrets in one
place, that draws Eve's view and the outputs of both parties. The statements ask for two separate Turing machines that
toss fair coins and run in polynomial time. This folder closes the gap. It serves Part III too, once the Gaussians there
have been rounded (`TensorPca/Precision.lean`).

The paper does this under "Time and error" in Sections 12.2 and 14.10. It gives the parties exact rational formulas in
Part II and a fixed number of digits in Part III, whereas our machines approximate real numbers as closely as they need
to. It also counts the messages exactly. We count them only up to a constant factor, which is enough for the theorems.

| File | What happens there |
|-|-|
| `Parties` | What it means for two parties to carry out an experiment. |
| `Feasible` | The same in polynomial time, and rules for showing it step by step. |
| `TakingTurns` | The rule for a loop in which the parties speak in turn. |
| `Scripts`, `Coins` | The parties can toss all their coins in advance. |
| `Protocol` | They then form a protocol in the sense of the statements. |
| `Simulation` | One machine can play both parts. |

The other files deal with the single steps of a party.

| File | What a machine can do |
|-|-|
| `Reals`, `Matrices`, `Powers`, `Roots` | Evaluate a formula in real arithmetic to any precision. |
| `Probabilities`, `Filter` | Toss a coin whose probability is such a formula, and draw from the filter. |

## How to read the claims on running time

They use the shared library's calculus of polynomial time. Everything depends on a parameter `a`, which a machine
receives as the code `e a`, and time is polynomial in the length of that code. The standard code is `enc`, and it writes
natural numbers in unary.

| Claim | Meaning |
|-|-|
| `PTime e f`, `BTime e f` | A machine computes `f a`. With `BTime`, this is a number in binary. |
| `RealTime e x` | It computes the real number `x a` to any precision. This notion is ours, from `Reals`. |
| `PApprox e μ` | It samples `μ a` to within any given distance 2⁻ᵏ. |
| `Listed e X` | It lists the elements of the type `X a`. |
| `Bounded e X` | The elements of `X a` have codes of polynomial length. |
| `PBound e n` | The number `n a` is at most a polynomial. |

A further input `x : X a` is added by passing to the code `ext e X`. The parameter is then a pair `p`, in which `p.1` is
`a` and `p.2` is `x`. So `PTime (ext e X) fun p => f p.1 p.2` says that one machine computes `f a x` from `a` and `x`.

The tactics `ptime` and `polytime` prove such claims by following the shape of a formula. They use the hypotheses, and
the lemmas that are tagged `ptime`.
-/

noncomputable section

namespace PlantedClique

open Complexity Cryptography Machines

/-- Up to the distance `ε`, the protocol `P` does what the experiment `μ` says: its two keys are the two outputs, and
each bit of its messages is a fixed bit of Eve's view, or a constant. -/
def Implements {A B M V : Type} [Bits M] [Bits V] (ε : ℝ) (P : Protocol A B M F2) (μ : Law (V × Bool × Bool)) : Prop :=
  ∃ messages : V → Fin P.messages → M, IsProj messages ∧
    Close ε P.outcome (μ.map fun (view, a, b) => (messages view, F2.ofBool a, F2.ofBool b))

theorem Implements.mono {A B M V : Type} [Bits M] [Bits V] {ε ε' : ℝ} {P : Protocol A B M F2}
    {μ : Law (V × Bool × Bool)} (h : Implements ε P μ) (le : ε ≤ ε') : Implements ε' P μ :=
  let ⟨messages, free, close⟩ := h
  ⟨messages, free, close.mono le⟩

variable {V : ℕ × ℕ → Type} [∀ p, Bits (V p)] {μ : ∀ p, Law (V p × Bool × Bool)}

/-- Turing machines implement an experiment that is feasible in `R` rounds, if they have at least `2 R` messages. -/
theorem FeasibleIn.exists_family {R : ℕ × ℕ → ℕ} (h : FeasibleIn enc R fun p (_ _ : Unit) => μ p) (hR : PTime enc R) :
    ∃ F : Family, ∀ r n, 2 * R (r, n) ≤ r → Implements (1 / 2 ^ n) (F.protocol (r, n)) (μ (r, n)) := by
  obtain ⟨hA, hB, works⟩ := h
  -- Toss the coins in advance, and put the bits of a message in a row.
  obtain ⟨coins, hers, his, hcoins, alice, bob, close⟩ := exists_scripts hA hB hR (k := fun (_, n) => n) (by ptime)
  obtain ⟨length, place, hlength, hplace, hplace'⟩ := exists_place hA.positions
  obtain ⟨sayA, keyA⟩ := alice.message_and_key hR hplace hplace' 1
  obtain ⟨sayB, keyB⟩ := bob.message_and_key hR hplace hplace' 0
  let F : Family := {
    coins, length
    protocol p := toProtocol (place p) (R p) (hers p) (his p) p.1
    fair _ := ⟨rfl, rfl⟩
    messages_eq _ _ := rfl
    polyTime_coins := hcoins.polyTime
    polyTime_length := hlength.polyTime
    sayA, sayB, keyA, keyB }
  refine ⟨F, fun r n enough => ?_⟩
  -- The protocol is the conversation of the scripts, which is close to that of the parties.
  obtain ⟨wires, free, same⟩ := works (r, n)
  refine ⟨_, free.isProj_message (place (r, n)) (R (r, n)) r, ?_⟩
  replace close := close (r, n)
  rw [same] at close
  rw [outcome_toProtocol _ _ _ _ _ enough]
  exact close.map _

/-- **Turing machines implement a feasible key agreement,** up to the distance `2⁻ⁿ`. Given `r` messages, they carry out
the experiment `μ (r / c - 1, n)`, where `c` is a constant. -/
theorem Feasible.exists_family (h : Feasible enc Prod.fst fun p (_ _ : Unit) => μ p) :
    ∃ F : Family, ∃ c > 0, ∀ r ≥ c, ∀ n, Implements (1 / 2 ^ n) (F.protocol (r, n)) (μ (r / c - 1, n)) := by
  obtain ⟨c, hA, hB, works⟩ := h PTime.self.fst
  -- The experiment for `r` takes `c (r + 1)` rounds, so the machines pass to a smaller `r`.
  let fewer : ℕ × ℕ → ℕ × ℕ := fun (r, n) => (r / (2 * c + 1) - 1, n)
  have computed : PTime enc fewer := by unfold fewer; ptime
  obtain ⟨F, implements⟩ := FeasibleIn.exists_family (μ := fun p => μ (fewer p))
    ⟨hA.pull fewer computed, hB.pull fewer computed, fun p => works (fewer p)⟩ (by ptime)
  refine ⟨F, 2 * c + 1, by omega, fun r enough n => implements r n ?_⟩
  calc 2 * (c * (r / (2 * c + 1) - 1 + 1)) = 2 * c * (r / (2 * c + 1)) := by
        rw [Nat.sub_add_cancel (Nat.div_pos enough (by omega)), mul_assoc]
    _ ≤ (2 * c + 1) * (r / (2 * c + 1)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ r := Nat.mul_div_le _ _

end PlantedClique
