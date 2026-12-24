import PathHiding.Definitions.Obfuscators

/-! # Tree programs and path hiding (Sections 2 and 8) -/

noncomputable section
namespace PathHiding
open Complexity Cryptography

variable {State Out α : Type} {d : ℕ}

/-! ## Programs that read one bit at a time (Definition 8.1) -/

/-- A public rule for the next state, and a public rule for the output. Any secrets are in the state at the root. -/
structure TreeProgram (State Out : Type) where
  next : State → F2 → State
  out : State → Out

/-- The node that branches off the path to `z` after `i` steps. -/
def sibling (z : Str d) (i : Fin d) : List F2 := (List.ofFn z).take i ++ [z i + 1]

namespace TreeProgram
variable (P : TreeProgram State Out)

/-- The state that is reached from `a` by reading `p`. The paper writes `a[p]`. -/
def walk (a : State) (p : List F2) : State := p.foldl P.next a

/-- The output at the leaf `z`. -/
def value (a : State) (z : Str d) : Out := P.out (P.walk a (List.ofFn z))

/-- The sibling states of the path to `z`. -/
def coPath (a : State) (z : Str d) : Fin d → State := fun i => P.walk a (sibling z i)

/-- Two roots agree off the path to `z`. -/
def AgreeOff (z : Str d) (a a' : State) : Prop := P.value a z = P.value a' z ∧ P.coPath a z = P.coPath a' z

end TreeProgram

/-! ## Encodings (Definition 8.2) -/

/-- A way to publish the root of a tree of depth `d`, so that anyone can read the output at any leaf. -/
structure Encoding (State Out : Type) (d : ℕ) where
  (coins length : ℕ)
  enc : State → Str coins → Str length
  read : Str length → Str d → Out

namespace Encoding
variable (E : Encoding State Out d) (P : TreeProgram State Out)

def Correct : Prop := ∀ a ρ z, E.read (E.enc a ρ) z = P.value a z

/-- **Path hiding.** Two roots that agree off some path have indistinguishable encodings. -/
def HidesPath (S : ℕ) (ε : ℝ) : Prop := ∀ (z : Str d) a a', P.AgreeOff z a a' → law (E.enc a) ≈[S, ε] law (E.enc a')

structure HasSize [Bits State] [Bits Out] (B : ℕ) : Prop where
  coins : E.coins ≤ B
  length : E.length ≤ B
  enc : HasCirc (Function.uncurry E.enc) B
  read : HasCirc (Function.uncurry E.read) B

end Encoding

/-! ## Making room for dummy roots (Definition 8.3) -/

/-- The enlarged states. The first bit says which of the next two kinds a state is. -/
abbrev Punctured (State Out : Type) (d : ℕ) : Type := F2 × State × Str d × (Fin d → State) × Out

/-- An ordinary state. -/
def whole [Zero State] [Zero Out] (a : State) : Punctured State Out d := (0, a, 0, 0, 0)

/-- A state that only stores a path `z`, its sibling states `L` and the output `o` at its end. -/
def dummy [Zero State] (z : Str d) (L : Fin d → State) (o : Out) : Punctured State Out d := (1, 0, z, L, o)

/-- The first entry of `v`. -/
def front [Zero α] (v : Fin d → α) : α := if h : 0 < d then v ⟨0, h⟩ else 0

/-- Drops the first entry of `v` and appends `b`. -/
def shiftIn (v : Fin d → α) (b : α) : Fin d → α := fun i => if h : i + 1 < d then v ⟨i + 1, h⟩ else b

/-- The punctured form of `P` treats ordinary states as `P` does. A dummy releases a sibling state when the input leaves
its path. -/
def TreeProgram.punctured [Zero State] [Zero Out] (P : TreeProgram State Out) (d : ℕ) :
    TreeProgram (Punctured State Out d) Out where
  next := fun (kind, a, z, L, o) b =>
    if kind = 0 then whole (P.next a b)
    else if b = front z then dummy (shiftIn z 0) (shiftIn L 0) o else whole (front L)
  out := fun (kind, a, _, _, o) => if kind = 0 then P.out a else o

/-! ## Programs and encodings as the input and output of an algorithm

A `Netlist` is a circuit written as a list of gates. Its first component is their number. -/

/-- A tree program of depth `d` with `m` bits of output, given as two circuits. -/
structure ProgramCircuits (d m : ℕ) where
  stateLength : ℕ
  next : Netlist (Fin stateLength ⊕ Unit) (Fin stateLength)
  out : Netlist (Fin stateLength) (Fin m)

namespace ProgramCircuits
variable {m : ℕ} (P : ProgramCircuits d m)

def program : TreeProgram (Str P.stateLength) (Str m) := ⟨fun a b => P.next.run (Sum.elim a fun _ => b), P.out.run⟩

def size : ℕ := d + m + P.stateLength + P.next.1 + P.out.1

instance : Coded (ProgramCircuits d m) :=
  .comap (β := Σ σ : ℕ, Netlist (Fin σ ⊕ Unit) (Fin σ) × Netlist (Fin σ) (Fin m))
    (fun P => ⟨P.stateLength, P.next, P.out⟩) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

end ProgramCircuits

/-- An encoding for states of `σ` bits, given as two circuits. -/
structure EncodingCircuits (σ d m : ℕ) where
  (coins length : ℕ)
  enc : Netlist (Fin σ ⊕ Fin coins) (Fin length)
  read : Netlist (Fin length ⊕ Fin d) (Fin m)

namespace EncodingCircuits
variable {σ m : ℕ} (E : EncodingCircuits σ d m)

def encoding : Encoding (Str σ) (Str m) d :=
  ⟨E.coins, E.length, fun a ρ => E.enc.run (Sum.elim a ρ), fun e z => E.read.run (Sum.elim e z)⟩

def size : ℕ := E.coins + E.length + E.enc.1 + E.read.1

instance : Coded (EncodingCircuits σ d m) :=
  .comap (β := Σ r b : ℕ, Netlist (Fin σ ⊕ Fin r) (Fin b) × Netlist (Fin b ⊕ Fin d) (Fin m))
    (fun E => ⟨E.coins, E.length, E.enc, E.read⟩) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

end EncodingCircuits

/-- The two primitives, as circuits: a generator `G` that stretches by one bit, and an obfuscator `O`. -/
structure Primitives where
  (N l s : ℕ)
  G : Netlist (Fin N) (Fin (N + 1))
  O : CircuitObfuscator l s

/-- An algorithm is given them together with `2 ^ l` in unary, so that it has the time to read a truth table. -/
instance : Coded Primitives :=
  .comap (β := (Σ N l s : ℕ, Netlist (Fin N) (Fin (N + 1)) × CircuitObfuscator l s) × ℕ)
    (fun I => (⟨I.N, I.l, I.s, I.G, I.O⟩, 2 ^ I.l)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by
      cases congrArg Prod.fst h; rfl

/-- What a path-hiding encoding is made from: the two primitives and a tree program. -/
structure Ingredients extends Primitives where
  (d m : ℕ)
  P : ProgramCircuits d m

instance : Coded Ingredients :=
  .comap (β := Primitives × Σ d m : ℕ, ProgramCircuits d m) (fun I => (I.toPrimitives, ⟨I.d, I.m, I.P⟩))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

end PathHiding
