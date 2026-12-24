import Vrf.Qrom.Statement.Damp
import Quantum.Phases.Witness
/-! # Witnesses and controls for damping

The first games are pairs of functions with bit values, and the event is the output true. The last has a state that moves. -/
noncomputable section
namespace Vrf.Qrom.Damp.Witness
open Classical Common Quantum Quantum.Puncture
open Textbook (Pair Alg)
open Textbook.Witness (spot)
open Hiding.Wit (vec regs last single)
variable {X : Type} (D : Pair Unit X Bool) (A : Alg Unit X Bool Bool)

/-- The premises of Damping other than XOR, with world false as the game and world true as the second host. -/
def Holds (q d n J : ℕ) : Prop :=
  Fits (game D false Bool) .closed A (fun _ => true) (fun _ => true) (fun _ => true) 0 q d n ∧
  Twin (game D false Bool) (game D true Bool).host (fun _ => true) (fun _ => true) 0 ∧ Real.log d ≤ J
def Xor : Prop := ∀ v : A.S.V, v + v = 0
def apartBy : ℝ := gap (game D false Bool) .closed () A (game D true Bool).host (·.2 = true)
/-- The chance of a find in a layer (some true), at a classical call (some false), or of either kind (none). -/
def found (d J : ℕ) (b : Option Bool) : ℝ :=
  chance (game D false Bool) .closed () (finder (game D false Bool) A (game D true Bool).host (fun _ => true) d J) fun r =>
    match b with | some b => ∃ y, r = some (b, y) | none => r ≠ none

/-- One query on eight points, one of them marked. All premises hold, the bound is below 1, and it fails with the factor 1. -/
def Met : Prop := let A := Puncture.Witness.probe
  Holds spot A 1 1 0 0 ∧ Xor A ∧ apartBy spot A = 7 / 16 ∧ found spot A 1 0 (some true) = 1 / 8 ∧ found spot A 1 0 (some false) = 0 ∧
  found spot A 1 0 none = 1 / 8 ∧ (2 + Real.log (1 : ℕ)) * √(1 / 8) < 1 ∧ √(1 / 8 : ℝ) < 7 / 16
/-- One classical call. The gap is the chance of a classical find, so that term is needed. -/
def Classical : Prop := let A := Phases.Witness.caller
  Holds spot A 0 0 1 0 ∧ Xor A ∧ apartBy spot A = 1 / 8 ∧ found spot A 0 0 (some true) = 0 ∧ found spot A 0 0 (some false) = 1 / 8

/-- Two points. World true marks the point 1. -/
def flip : Pair Unit (Fin 2) Bool := ⟨Unit, .pure (), fun b _ x => b && decide (x = 1), fun _ => {1}, id, fun _ x h => by simpa using h⟩
abbrev wide : Regs := { X := Fin 2, V := ZMod 128, W := Unit, K := 1 }
/-- a |0> + b |1> beside a Fourier state of the answer, so that adding 1 turns the phase by a 128th of a circle. -/
def wave (a b : ℂ) (z : wide.Basis) : ℂ := (if z.1 0 = 0 then a else b) * ZMod.stdAddChar (N := 128) (z.2.1 0) / (√128 : ℝ)
def plus : wide.Basis → ℂ := wave (√2 : ℝ)⁻¹ (√2 : ℝ)⁻¹
/-- n layers that add the marks, and a test whether the state has changed. -/
def adding : ℕ → Tree wide (Fin 2) (fun _ => Bool) Bool
  | 0 => last plus (· = 1)
  | n + 1 => .layer {0} (fun x => .ask x fun r => .ret (if r then 1 else 0)) (adding n)
/-- Without XOR both bounds of Damping fail. Phases add up over 64 layers, while each layer finds little. -/
def NeedsXor : Prop := ∀ J : ℕ, Real.log (64 : ℕ) ≤ J → let A : Alg Unit (Fin 2) Bool Bool := ⟨wide, plus, fun _ => adding 64⟩
  Holds flip A 64 64 0 J ∧ ¬ Xor A ∧ apartBy flip A = 1 ∧ found flip A 64 J none ≤ 8 * (Real.pi / 64) ^ 2 ∧
  (2 + Real.log (64 : ℕ)) * √(found flip A 64 J (some true)) + found flip A 64 J (some false) < 1 ∧
  (2 + Real.log (64 : ℕ)) * √(found flip A 64 J none) < 1

/-- Grover's steps on one qubit from |0>: a reflection at the angle θ/2 before each of n layers, and a test whether the state
has changed. With the sign flip of world true each step turns by θ. With none, two steps cancel. -/
def steps (θ : ℝ) : ℕ → Tree (regs 2) (Fin 2) (fun _ => Bool) Bool
  | 0 => last (vec ![1, 0]) (· = 1)
  | n + 1 => .act 0 (Hiding.Wit.turn (vec ![Real.cos (θ / 2), Real.sin (θ / 2)])) fun _ => .layer {0} single (steps θ n)
def stepper (d : ℕ) : Alg Unit (Fin 2) Bool Bool := ⟨regs 2, vec ![1, 0], fun _ => steps (Real.pi / (2 * d)) d⟩
/-- For this finder the factor must grow, at least like the root of ln d. At depth d = 2^k with k cells all premises hold, the gap is 1, and the chance of a
find is at most 9/(2 (2 + ln d)). At k = 64 it is below 1/10, so the factor 3 fails. -/
def Slow : Prop := (∀ k, 0 < k → let d := 2 ^ k; let A := stepper d
    Holds flip A d d 0 k ∧ Xor A ∧ apartBy flip A = 1 ∧ (2 + Real.log d) * found flip A d k none ≤ 9 / 2) ∧
  let A := stepper (2 ^ 64); found flip A (2 ^ 64) 64 none < 1 / 10 ∧ 3 * √(found flip A (2 ^ 64) 64 none) < apartBy flip A
/-- A private random oracle with one answer flipped at a secret point: always in world true, and in world false once a
message has exposed the point. -/
def masked (b : Bool) : Layer Unit Puncture.Witness.Reply Bool Unit (fun _ : Empty => Unit) Bool :=
  ⟨Fin 8 × Bool, Fin 8, fun _ => Bool, fun _ => unif Bool, fun _ => (fun w => ((), w, false)) <$> sample (unif (Fin 8)), fun
    | none, s => .ret (s.1, s.1, true)
    | some x, s => .ask (.inr x) fun v => .ret (xor v ((b || s.2) && decide (x = s.1)), s), fun a _ => .ret a⟩
/-- The hosts make one call below and follow the state. A call at the secret after its exposure is no find, and a guess before
it is found with chance 1/8. -/
def Moving : Prop := let L := masked false; let h : Host L := (masked true).host
  Twin L h Option.isSome (fun _ => true) 1 ∧ ∀ A ∈ [(Puncture.Witness.late, 0), (Puncture.Witness.early, 1 / 8)],
    Fits L .closed A.1 Option.isSome Option.isSome (fun _ => true) 1 0 0 1 ∧
    chance L .closed () (finder L A.1 h Option.isSome 0 0) (· ≠ none) = A.2
def Claim : Prop := Met ∧ Classical ∧ NeedsXor ∧ Slow ∧ Moving
end Vrf.Qrom.Damp.Witness
