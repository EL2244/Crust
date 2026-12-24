/-!
# Boolean circuits

One notion of circuit serves for every choice of gates. The size is the number of gates; the inputs and the constants 0
and 1 are free. A gate may read a wire many times, so powerful gates (oracles, symmetric functions) need a bound on their
fan-in or on the wires: otherwise one gate computes everything. This file uses only core Lean.
-/

namespace Complexity

/-- A gate is a Boolean function of some number of arguments. -/
structure Gate where
  arity : Nat
  fn : (Fin arity → Bool) → Bool

/-- Where a wire comes from, in a circuit with inputs `ι` and `s` gates. -/
inductive Source (ι : Type) (s : Nat)
  | input (i : ι)
  | const (b : Bool)
  | gate (j : Fin s)

/-- A circuit with inputs indexed by `ι` and outputs indexed by `κ`. A gate may read only earlier gates. -/
structure Circuit (ι κ : Type) where
  size : Nat
  gate : Fin size → Gate
  arg : (j : Fin size) → Fin (gate j).arity → Source ι size
  out : κ → Source ι size
  acyclic : ∀ j a i, arg j a = .gate i → i < j

/-- A kind of gates. -/
abbrev GateSet := Gate → Prop

namespace Circuit

variable {ι κ : Type}

/-- The value of the gate `j` on the input `x`. -/
def value (C : Circuit ι κ) (x : ι → Bool) (j : Fin C.size) : Bool :=
  (C.gate j).fn fun a =>
    match _h : C.arg j a with
    | .input i => x i
    | .const b => b
    | .gate i => C.value x i
termination_by j.val
decreasing_by exact C.acyclic j a i _h

/-- The outputs on the input `x`. -/
def eval (C : Circuit ι κ) (x : ι → Bool) (k : κ) : Bool :=
  match C.out k with
  | .input i => x i
  | .const b => b
  | .gate j => C.value x j

/-- All gates are of the kind `B`. -/
def Over (C : Circuit ι κ) (B : GateSet) : Prop := ∀ j, B (C.gate j)

/-- The depth is at most `d`: the gates can be put on `d` levels so that each reads only gates of lower levels. -/
def DepthAtMost (C : Circuit ι κ) (d : Nat) : Prop :=
  ∃ level : Fin C.size → Fin d, ∀ j a i, C.arg j a = .gate i → level i < level j

/-- The number of wires that enter gates. -/
def wires (C : Circuit ι κ) : Nat := (List.ofFn fun j => (C.gate j).arity).sum

end Circuit

section
variable {ι κ : Type}

/-- A circuit of at most `s` gates of the kind `B` computes the map `F`. -/
def MapInSize (B : GateSet) (F : (ι → Bool) → κ → Bool) (s : Nat) : Prop :=
  ∃ C : Circuit ι κ, C.Over B ∧ C.size ≤ s ∧ C.eval = F

/-- A circuit of at most `s` gates of the kind `B`, of depth at most `d`, computes the map `F`. -/
def MapInSizeDepth (B : GateSet) (F : (ι → Bool) → κ → Bool) (s d : Nat) : Prop :=
  ∃ C : Circuit ι κ, C.Over B ∧ C.size ≤ s ∧ C.DepthAtMost d ∧ C.eval = F

/-- `MapInSize` for a single output. -/
def InSize (B : GateSet) (f : (ι → Bool) → Bool) (s : Nat) : Prop := MapInSize B (fun x (_ : Unit) => f x) s

/-- `MapInSizeDepth` for a single output. -/
def InSizeDepth (B : GateSet) (f : (ι → Bool) → Bool) (s d : Nat) : Prop :=
  MapInSizeDepth B (fun x (_ : Unit) => f x) s d

/-- A circuit with at most `s` wires, and gates of the kind `B`, computes `f`. -/
def InWires (B : GateSet) (f : (ι → Bool) → Bool) (s : Nat) : Prop :=
  ∃ C : Circuit ι Unit, C.Over B ∧ C.wires ≤ s ∧ C.eval = fun x _ => f x

end

/-! ## The usual gates -/

/-- The number of ones among `k` bits. -/
def countOnes {k : Nat} (x : Fin k → Bool) : Nat := (List.ofFn x).count true

def Gate.and (k : Nat) : Gate := ⟨k, fun x => decide (∀ i, x i = true)⟩
def Gate.or (k : Nat) : Gate := ⟨k, fun x => decide (∃ i, x i = true)⟩
/-- Gives 1 unless the number of ones is a multiple of `m`. For `m = 2` this is XOR. -/
def Gate.mod (m k : Nat) : Gate := ⟨k, fun x => decide (countOnes x % m ≠ 0)⟩
/-- Gives 1 if more than half of the arguments are 1. -/
def Gate.majority (k : Nat) : Gate := ⟨k, fun x => decide (k < 2 * countOnes x)⟩
/-- Gives 1 if the sum of the weights of the ones is at least `θ`. -/
def Gate.threshold {k : Nat} (w : Fin k → Int) (θ : Int) : Gate :=
  ⟨k, fun x => decide (θ ≤ (List.ofFn fun i => if x i then w i else 0).sum)⟩

/-- The gate `g` with the arguments marked by `s` negated, and with its result negated if `t` is true. -/
def Gate.negate (g : Gate) (s : Fin g.arity → Bool) (t : Bool) : Gate :=
  ⟨g.arity, fun x => t ^^ g.fn fun i => s i ^^ x i⟩

namespace GateSet

/-- The gates of `B` with free negations at their arguments and at their result. -/
def withNegations (B : GateSet) : GateSet := fun g => ∃ g', B g' ∧ ∃ s t, g = g'.negate s t

/-- The full binary basis `B₂`: all functions of at most two arguments. -/
def binary : GateSet := fun g => g.arity ≤ 2
/-- The De Morgan basis `U₂`: AND and OR of two arguments, with free negations. -/
def deMorgan : GateSet := withNegations fun g => g = .and 2
/-- AND and OR of two arguments, without negations. -/
def monotone : GateSet := fun g => g = .and 2 ∨ g = .or 2
/-- The gates of AC⁰: AND and OR of any number of arguments, with free negations. -/
def andOr : GateSet := withNegations fun g => ∃ k, g = .and k
/-- The gates of AC⁰[m]. -/
def andOrMod (m : Nat) : GateSet := withNegations fun g => ∃ k, g = .and k ∨ g = .mod m k
/-- Threshold gates with arbitrary weights. -/
def threshold : GateSet := fun g => ∃ (k : Nat) (w : Fin k → Int) (θ : Int), g = .threshold w θ
/-- Majority gates of at most `fanIn` arguments, with free negations. The bound matters, since repeating an argument
gives it a weight. -/
def majority (fanIn : Nat) : GateSet := withNegations fun g => ∃ k, k ≤ fanIn ∧ g = .majority k
/-- The gates of `B` with at most `k` arguments. -/
def fanIn (B : GateSet) (k : Nat) : GateSet := fun g => B g ∧ g.arity ≤ k
/-- The binary gates, and gates that ask the oracle `O` about a string of at most `k` bits. Such a gate counts once
toward size and depth; where its fan-in should count, bound the wires. -/
def oracle (O : List Bool → Bool) (k : Nat) : GateSet :=
  fun g => binary g ∨ g.arity ≤ k ∧ ∀ x, g.fn x = O (List.ofFn x)

end GateSet

end Complexity
