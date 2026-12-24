import Shared.Quantum.Definitions.Circuits

/-! # Oracle circuits

These are the usual quantum circuits, with three additions that the results of the paper are about: query depth, quantum
random-access memory, and a price for each query. The qubits are named by a type `Q`. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum
variable {a b : ℕ} {Q Q' : Type}

abbrev Bits (n : ℕ) : Type := Fin n → Bool

/-- An oracle is a function on bit strings. Several functions are one oracle on the disjoint union of their domains. -/
abbrev Oracle (a b : ℕ) : Type := Bits a → Bits b

/-- An access to quantum random-access memory. The array is any fixed list of 2^bits qubits, possibly with repetitions.
Arrays are wired ahead of time, so a table costs memory but no gates to load. This is the strong kind of memory of Section 5. -/
structure Access (Q : Type) where
  bits : ℕ
  array : Bits bits → Q
  address : Fin bits → Q
  data : Q

/-- An access swaps its data qubit with the entry that the address names, unless that would change the address. -/
def Access.apply [DecidableEq Q] (m : Access Q) (z : Q → Bool) : Q → Bool :=
  let swapped := z ∘ Equiv.swap m.data (m.array (z ∘ m.address))
  if swapped ∘ m.address = z ∘ m.address then swapped else z

inductive Operation (a b : ℕ) (Q : Type)
  /-- Any unitary on at most three qubits. -/
  | gate (g : PlacedGate (gatesOn 3) Q)
  | access (m : Access Q)
  /-- A query |x, y⟩ ↦ |x, y ⊕ O x⟩, with the qubits of its input register and its output register. -/
  | query (w : Fin a ⊕ Fin b ↪ Q)
  /-- A query to a second oracle, which is the same in all the worlds that we compare. It has a price, but does not count
  in the number of queries or the query depth. In the application it is the decapsulation oracle. -/
  | sideQuery (w : Fin a ⊕ Fin b ↪ Q)

/-- The first operation of a circuit acts first. -/
abbrev Circuit (a b : ℕ) (Q : Type) : Type := List (Operation a b Q)

def Access.map (e : Q ↪ Q') (m : Access Q) : Access Q' := ⟨m.bits, e ∘ m.array, e ∘ m.address, e m.data⟩

/-- The same operation, with its qubits renamed. -/
def Operation.map (e : Q ↪ Q') : Operation a b Q → Operation a b Q'
  | .gate g => .gate ⟨g.gate, g.mem, g.wires.trans e⟩
  | .access m => .access (m.map e)
  | .query w => .query (w.trans e)
  | .sideQuery w => .sideQuery (w.trans e)

/-! ## What a circuit does -/

def Operation.op [Fintype Q] [DecidableEq Q] (O side : Oracle a b) : Operation a b Q → Op (Q → Bool)
  | .gate g => g.op
  | .access m => basisMap m.apply
  | .query w => onWires w (xorOracle O)
  | .sideQuery w => onWires w (xorOracle side)

def Circuit.op [Fintype Q] [DecidableEq Q] (O side : Oracle a b) : Circuit a b Q → Op (Q → Bool)
  | [] => 1
  | o :: C => Circuit.op O side C * o.op O side

/-! ## What a circuit costs -/

/-- The number q of queries. -/
def Circuit.queries (C : Circuit a b Q) : ℕ := C.countP fun | .query _ => true | _ => false

/-- The queries come in d layers. A layer is a list of queries on disjoint registers. It may be empty, so this says that the
query depth is at most d. -/
inductive Circuit.HasQueryDepth : Circuit a b Q → ℕ → Prop
  | gates {C : Circuit a b Q} : C.queries = 0 → HasQueryDepth C 0
  | layer {L : List (Fin a ⊕ Fin b ↪ Q)} : (L.Pairwise fun v w => ∀ i j, v i ≠ w j) → HasQueryDepth (L.map .query) 1
  | append {C C' : Circuit a b Q} {d d' : ℕ} : HasQueryDepth C d → HasQueryDepth C' d' → HasQueryDepth (C ++ C') (d + d')

/-- The costs, in gates, of a query, a side query and a test for membership. -/
structure Prices where
  (query side test : ℕ)

def Operation.cost (p : Prices) : Operation a b Q → ℕ
  | .gate _ | .access _ => 1
  | .query _ => p.query
  | .sideQuery _ => p.side

def Circuit.cost (p : Prices) (C : Circuit a b Q) : ℕ := (C.map (Operation.cost p)).sum

open Classical in
/-- The total length of the arrays, counting one array for each distinct access. An ordinary circuit has memory 0. -/
def Circuit.memory (C : Circuit a b Q) : ℕ :=
  ∑ m ∈ (C.filterMap fun | .access m => some m | _ => none).toFinset, 2 ^ m.bits

/-! ## A finite set of gates -/

/-- The reflection of one qubit that fixes |0⟩ + u |1⟩. For u = √2 - 1 it is the Hadamard gate. -/
def reflection (u : ℝ) : Op Bool :=
  let axis : Ket Bool := fun x => if x then u else 1
  (2 / (1 + u ^ 2) : ℂ) • ketbra axis axis - 1

/-- NOT, CNOT, Toffoli, and one reflection with or without a control. -/
def reflectionGates (u : ℝ) : Set QGate :=
  {.not, .cnot, .toffoli, ⟨1, of fun y x => reflection u (y 0) (x 0)⟩,
    ⟨2, of fun y x => controlled (fun c : Bool => if c then reflection u else 1) (y 0, y 1) (x 0, x 1)⟩}

end OneWayToHiding
