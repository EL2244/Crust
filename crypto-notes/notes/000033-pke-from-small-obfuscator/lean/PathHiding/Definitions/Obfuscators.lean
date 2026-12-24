import Shared.Cryptography.Definitions.Obfuscation

/-!
# Obfuscators that do less work than printing the truth table

The work of an obfuscator is measured in gates, so here the obfuscator is itself a circuit. The program that it
obfuscates is given to it as a string of bits.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-! ## Descriptions of circuits (Definition 7.3) -/

/-- The positions in a description. For each pair of wires there are the four values of a function of two bits. -/
abbrev Position (l s : ℕ) : Type := Fin (l + s + s) × Fin (l + s + s) × F2 × F2

/-- A description of a circuit with `l` input wires, `s` inner wires and `s` output wires. Every circuit with `s` gates
has one (`DescriptionsAreCircuits`). -/
abbrev Description (l s : ℕ) : Type := Position l s → F2

/-- The value of wire `i` on the input `x`. A wire that is not an input starts at 0 and is combined with each earlier wire
`j` in turn, by the function that the description holds for `i` and `j`. -/
def Description.wire {l s : ℕ} (c : Description l s) (x : Str l) (i : Fin (l + s + s)) : F2 :=
  if h : i < l then x ⟨i, h⟩
  else Fin.foldl i (fun v j => c (i, j.castLE i.2.le, v, Description.wire c x (j.castLE i.2.le))) 0
termination_by i.val
decreasing_by exact j.2

/-- The function that a description stands for. Its outputs are the last `s` wires. -/
def Description.run {l s : ℕ} (c : Description l s) (x : Str l) : Str s := fun o => c.wire x (Fin.natAdd (l + s) o)

/-! ## One obfuscator (Definition 7.12) -/

/-- An obfuscator for descriptions, given as two circuits. The first reads a description and coins, and writes an
obfuscated program. The second reads such a program and an input. -/
structure CircuitObfuscator (l s : ℕ) where
  (coins length : ℕ)
  obfCircuit : Netlist (Position l s ⊕ Fin coins) (Fin length)
  evalCircuit : Netlist (Fin length ⊕ Fin l) (Fin s)

namespace CircuitObfuscator
variable {l s : ℕ} (O : CircuitObfuscator l s)

def obf (c : Description l s) (ρ : Str O.coins) : Str O.length := O.obfCircuit.run (Sum.elim c ρ)

def eval (Θ : Str O.length) (x : Str l) : Str s := O.evalCircuit.run (Sum.elim Θ x)

/-- The paper's `M`: the inputs, gates and outputs of the first circuit, counted together. -/
def work : ℕ := 4 * (l + s + s) ^ 2 + O.coins + O.obfCircuit.1 + O.length

/-- The obfuscated program always computes the function that was described. -/
def Correct : Prop := ∀ c ρ, O.eval (O.obf c ρ) = c.run

/-- Two descriptions of one function have indistinguishable obfuscations. -/
def Hides (S : ℕ) (ε : ℝ) : Prop := ∀ c c' : Description l s, c.run = c'.run → law (O.obf c) ≈[S, ε] law (O.obf c')

/-- An obfuscator is written down as its two lengths, in unary, and its two lists of gates. -/
instance : Coded (CircuitObfuscator l s) :=
  .comap (β := Σ r b : ℕ, Netlist (Position l s ⊕ Fin r) (Fin b) × Netlist (Fin b ⊕ Fin l) (Fin s))
    (fun O => ⟨O.coins, O.length, O.obfCircuit, O.evalCircuit⟩) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

end CircuitObfuscator

/-! ## The assumption (Definition 12.1) -/

/-- Circuits of size `s` with `l = O(log s)` inputs can be obfuscated with work `W s T`, where `T = 2 ^ l` is the number of
entries of the truth table. The number `l` is computed in polynomial time, and `setup` writes down the obfuscator in
probabilistic polynomial time. Except with a small probability over `setup`, the obfuscator keeps within the bound, never
errs, and is secure at the level `L`. -/
def ObfuscatorWithWork (W : ℝ → ℝ → ℝ) (L : Level) : Prop :=
  ∃ (k : ℕ) (l : ℕ → ℕ) (setup : ∀ s, Law (CircuitObfuscator (l s) s)),
    PolyTime l ∧ (∀ s, l s ≤ k * Nat.log 2 s + k) ∧ Samplable setup ∧
      L fun s S ε => ((setup s).pr fun O => ¬(O.work ≤ W s (2 ^ l s) ∧ O.Correct ∧ O.Hides S ε)) ≤ ε

/-- A **compressing obfuscator** has fewer gates than the truth table has entries, by a factor of `s`. -/
def CompressingObfuscatorExists (L : Level) : Prop := ObfuscatorWithWork (fun s T => T / s) L

/-! ## Two known notions that are special cases -/

/-- Strong exponentially efficient obfuscation (SXiO). For some `γ < 1` the work is `2 ^ (γ l) poly(l, s)`. Writing down
the obfuscator may take time polynomial in `2 ^ l`. The bound and correctness are asked for all circuits, and security only
for `l = O(log s)`. -/
def SXiOExists (L : Level) : Prop :=
  ∃ γ < (1 : ℝ), ∃ (c : ℕ) (O : ∀ l s, CircuitObfuscator l s),
    PolyTimeIn (fun p : ℕ × ℕ => 2 ^ p.1) (fun p => O p.1 p.2) ∧
      (∀ l s, (O l s).work ≤ (2 : ℝ) ^ (γ * l) * (l + s + 2) ^ c ∧ (O l s).Correct) ∧
      ∀ k, L fun s S ε => ∀ l ≤ k * Nat.log 2 s, (O l s).Hides S ε

/-- Obfuscation for equivalences that can be checked by comparing truth tables. This is an ordinary error-free obfuscator
that runs in polynomial time, except that it has to be secure only for circuits with `O(log s)` inputs. -/
def LogInputObfuscationExists (L : Level) : Prop :=
  ∃ (p : ℕ → ℕ → ℕ) (O : ∀ l s, Obfuscator l s s (Str (p l s))),
    PPT (fun a : ℕ × ℕ => (O a.1 a.2).obf) ∧ Efficient (fun a : ℕ × ℕ => Function.uncurry (O a.1 a.2).eval) ∧
      (∀ l s, (O l s).Correct 0) ∧ ∀ k, L fun s S ε => ∀ l ≤ k * Nat.log 2 s, (O l s).Hides S ε

end PathHiding
