import Shared.Probability.Definitions
import Shared.Complexity.Definitions.Bits
import Shared.Cryptography.Definitions.Levels

/-!
# Attackers

An attacker is a Boolean circuit, and its size is its number of gates of fan-in two. Coins would not help it, since the
best coins can be wired in as constants. Attackers without advice are in the file `Algorithms`.
-/

noncomputable section
namespace Cryptography
open Complexity

/-! ## How data is presented to a circuit -/

/-- Strings of `n` bits. Addition is XOR. -/
abbrev Str (n : ℕ) : Type := Fin n → F2

/-- A number below `n` is written in binary. -/
instance {n : ℕ} : Bits (Fin n) := ⟨Fin (Nat.clog 2 n), fun i x => (x.val / 2 ^ i.val : ℕ)⟩

/-- A residue is written as its least nonnegative representative, in binary. -/
instance (priority := low) {q : ℕ} [NeZero q] : Bits (ZMod q) :=
  ⟨Fin (Nat.clog 2 q), fun i x => (x.val / 2 ^ i.val : ℕ)⟩

/-- `some x` is written as 1 followed by `x`, and `none` as zeros. -/
instance {X : Type} [Bits X] : Bits (Option X) :=
  ⟨Unit ⊕ Idx X, fun i o => o.elim 0 fun x => i.elim (fun _ => 1) (bit · x)⟩

variable {X Y Q R : Type} [Bits X] [Bits Y] [Bits Q] [Bits R]

/-! ## Distinguishing and predicting -/

/-- No circuit of size `S` tells `μ` from `ν` with advantage above `ε`. -/
def Indist (S : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ D : X → F2, HasCirc D S → |(μ.pr fun x => D x = 1) - ν.pr fun x => D x = 1| ≤ ε

@[inherit_doc] scoped notation:50 μ:51 " ≈[" S ", " ε "] " ν:51 => Indist S ε μ ν

/-- Computational indistinguishability of two ensembles, by default against circuits of polynomial size. -/
def Indistinguishable {X : ℕ → Type} [∀ n, Bits (X n)] (μ ν : ∀ n, Law (X n)) (L : Level := Polynomially) : Prop :=
  L fun n S ε => μ n ≈[S, ε] ν n

/-- For `(x, y)` drawn from `μ`, no circuit of size `S` finds `y` from `x` with probability above `ε`. The circuit
outputs an element of `Y` on every input. -/
def Unpredictable (μ : Law (X × Y)) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : X → Y, HasCirc A S → (μ.pr fun p => A p.1 = p.2) ≤ ε

/-- For `(x, y)` drawn from `μ`, the value `y` looks uniform to a circuit that is also given `x`. -/
def PseudorandomGiven [Finite Y] [Nonempty Y] (μ : Law (X × Y)) (S : ℕ) (ε : ℝ) : Prop :=
  μ ≈[S, ε] (μ.map Prod.fst).prod (unif Y)

/-! ## Circuits with an oracle -/

/-- `W` is the set of wires of a circuit with `s` gates and an oracle from `Q` to `R`. A wire is given by its value, as a
function of the oracle and the input. An oracle gate reads a query from earlier wires and outputs one bit of the answer. It
counts as one gate, whatever the length of the query. -/
inductive OracleWires : ℕ → Set ((Q → R) → X → F2) → Prop
  | start : OracleWires 0 ((fun w _ => w) '' inputs X)
  | gate {s W a b} (op : F2 → F2 → F2) : OracleWires s W → a ∈ W → b ∈ W →
      OracleWires (s + 1) (insert (fun O x => op (a O x) (b O x)) W)
  | query {s W} (q : (Q → R) → X → Q) (j : Idx R) : OracleWires s W → (∀ i, (fun O x => bit i (q O x)) ∈ W) →
      OracleWires (s + 1) (insert (fun O x => bit j (O (q O x))) W)

/-- One circuit with at most `S` gates computes `A O` for every oracle `O`. -/
def HasOracleCirc (A : (Q → R) → X → Y) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ W, OracleWires s W ∧ ∀ j, (fun O x => bit j (A O x)) ∈ W

/-- No circuit of size `S` tells an oracle drawn from `μ` from one drawn from `ν` with advantage above `ε`. -/
def OracleIndist (S : ℕ) (ε : ℝ) (μ ν : Law (Q → R)) : Prop :=
  ∀ D : (Q → R) → F2, HasOracleCirc (fun O (_ : Unit) => D O) S →
    |(μ.pr fun O => D O = 1) - ν.pr fun O => D O = 1| ≤ ε

end Cryptography
