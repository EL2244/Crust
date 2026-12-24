import SpnFromLpn.Feistel.Network

/-!
# The round function `Sub(P; Q)` (compare Constructions 8.11 and 8.13)

Each tree in a list shuffles each deck of `Q`, with a fresh hash of `P` as its address. Then all of this is done again
backward, so that the round function has the same law as its inverse. The paper gives each tree a part of `P` and hashes the
other parts into it. Here all the trees use the same wires, and the hash acts on the whole of `P`.
-/

namespace SpnFromLpn

/-- All the wires of a register. -/
def wires (k : ℕ) : List (Register k) := List.finRange (3 * k) ×ˢ List.finRange 4

/-- Each wire in turn is the target of every possible gate. -/
def hash (k : ℕ) : KeyedCircuit (Register k) :=
  (wires k).flatMap fun t => (wires k).flatMap fun u => (wires k).map fun v => ⟨u, v, t⟩

variable {k : ℕ}

/-- Hash `P`, and let a tree on `P` shuffle the `i`th deck of `Q`. -/
def hashAndShuffle (tree : KeyedCircuit (Register k ⊕ Fin 4)) (i : Fin (3 * k)) : KeyedCircuit (Register k ⊕ Register k) :=
  relabel Sum.inl (hash k) ++ relabel (Sum.map id (Prod.mk i)) tree

/-- Every tree shuffles every deck. -/
def shuffleAll (trees : List (KeyedCircuit (Register k ⊕ Fin 4))) : KeyedCircuit (Register k ⊕ Register k) :=
  trees.flatMap fun tree => (List.finRange (3 * k)).flatMap (hashAndShuffle tree)

/-- The circuit `Sub(P; Q)`. -/
def roundFunction (trees : List (KeyedCircuit (Register k ⊕ Fin 4))) : KeyedCircuit (Register k ⊕ Register k) :=
  (shuffleAll trees ++ (shuffleAll trees).reverse).filter (·.Valid)

end SpnFromLpn
