import PathHiding.Definitions.Obfuscators

/-!
# SXiO on a Turing machine

This is the form in which Section 1 quotes the notion. The time of the machine matters up to a small power, so the
description, the coins and the obfuscated program stand on its tapes as plain strings, one bit to a cell.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-- The number `n` on a tape: `n` ones and a zero. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- A string on a tape: its bits, in the order of their positions. -/
def onTape {ι : Type} [Finite ι] [Coded ι] (x : ι → F2) : List Bool := (allOf ι).map fun i => decide (x i = 1)

/-- An obfuscator for all `l` and `s`, with one machine for its first map. -/
structure MachineObfuscator where
  (coins length : ℕ → ℕ → ℕ)
  obf (l s : ℕ) : Description l s → Str (coins l s) → Str (length l s)
  eval (l s : ℕ) : Str (length l s) → Str l → Str s
  machine : TuringMachine

namespace MachineObfuscator
variable (O : MachineObfuscator)

/-- Given `l`, `s`, a description and at most `t` coins, the machine prints the obfuscation within `t` steps. -/
def RunsIn (l s t : ℕ) : Prop :=
  O.coins l s ≤ t ∧ ∀ c ρ, O.machine.Outputs (unary l ++ unary s ++ onTape c ++ onTape ρ) (onTape (O.obf l s c ρ)) t

/-- Everything else may take time polynomial in `2 ^ l`: finding the number of coins, and running a program. -/
structure RestIsEfficient : Prop where
  coins : PolyTimeIn (fun a : ℕ × ℕ => 2 ^ a.1) fun a => O.coins a.1 a.2
  eval : PolyTimeIn (fun p : Σ a : ℕ × ℕ, Str (O.length a.1 a.2) × Str a.1 => 2 ^ p.1.1) fun p =>
    O.eval p.1.1 p.1.2 p.2.1 p.2.2

def Correct : Prop := ∀ l s c ρ, O.eval l s (O.obf l s c ρ) = Description.run c

def Hides (l s S : ℕ) (ε : ℝ) : Prop :=
  ∀ c c' : Description l s, c.run = c'.run → law (O.obf l s c) ≈[S, ε] law (O.obf l s c')

end MachineObfuscator

/-- Error-free SXiO. For some `γ < 1`, a Turing machine obfuscates in time `2 ^ (γ l) poly(l, s)`. The bound and
correctness are asked for all circuits, and security only for `l = O(log s)`. -/
def MachineSXiOExists (L : Level) : Prop :=
  ∃ γ < (1 : ℝ), ∃ (c : ℕ) (O : MachineObfuscator),
    (∀ l s : ℕ, ∃ t : ℕ, t ≤ (2 : ℝ) ^ (γ * l) * (l + s + 2) ^ c ∧ O.RunsIn l s t) ∧ O.RestIsEfficient ∧ O.Correct ∧
      ∀ k, L fun s S ε => ∀ l ≤ k * Nat.log 2 s, O.Hides l s S ε

end PathHiding
