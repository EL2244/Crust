import MerklePuzzles.Definitions.Construction.Function
import MerklePuzzles.Definitions.Construction.Implements
import MerklePuzzles.Definitions.Construction.Merkle
import MerklePuzzles.Definitions.Construction.Parameters

/-!
# The protocols of the title

Most theorems only say that some protocol exists. To say that it is Merkle's, we put the function of Definition 10.1
into Construction 9.2 and fix all the parameters, except for the exponent `σ` of the size of the tables.

The parameters are simpler than those of Sections 11.3 and 12.3: a smaller field, shorter lists, and one number of about
`log² N` for the masks, the runs and the batches. This changes the costs by factors `N ^ o(1)`.
-/

noncomputable section
namespace MerklePuzzles

/-- Merkle's protocol on the tables of `H`, over the field with `q` elements, at the length `N`. If there are `X`
hyperedges, then each party draws about `√X` of them, and the function has a little more than `m² X` possible values.
There are `m` masks, and `m` batches of `m` runs. -/
def Hypergraph.protocol {J C P : Type} [AddCommGroup J] [Finite J] [Numbered J] [Fintype C] [AddCommGroup P] [Finite P]
    (H : Hypergraph J C P) (q N : ℕ) [Fact q.Prime] :=
  let X := count J
  let m := digitCount 2 N * digitCount 2 N
  merkle (H.Φ (ZMod q) m (digitCount q (m ^ 2 * X))) (approxSqrt X) m

/-- **The protocol for 3XOR** (Sections 2 and 3). A table consists of three arrays of about `N ^ σ` strings of bits. -/
def xorProtocol (σ : ℚ) (N : ℕ) := (triples (Fin (digitCount 2 (approxPow N σ)) → ZMod 2)).protocol 2 N

/-- For problems on integers, the field has about `3 log N` elements. -/
abbrev fieldFor (N : ℕ) : ℕ := leastPrime (3 * (digitCount 2 N + 1))

/-- **The protocol for 3SUM** is the same over this field. -/
def sumProtocol (σ : ℚ) (N : ℕ) :=
  (triples (Fin (digitCount (fieldFor N) (approxPow N σ)) → ZMod (fieldFor N))).protocol (fieldFor N) N

/-- **The protocol for shortest paths.** A table is a weighted graph with three parts of about `N ^ σ` vertices. -/
def triangleProtocol (σ : ℚ) (N : ℕ) := (Hypergraph.clique 3 (approxPow N σ)).protocol (fieldFor N) N

/-! ## How the messages are written

Numbers and residues are written in binary, and a table as the array of its entries. -/

instance {m : ℕ} : Written (Fin m) := ⟨m.size, fun v => .ofFn fun i => v.val.testBit i⟩

instance {q : ℕ} [NeZero q] : Written (ZMod q) := ⟨_, fun z => write (number z)⟩

instance (priority := low) {J X : Type} [Numbered J] [Written X] : Written (J → X) :=
  ⟨_, fun table => write fun i => table (number.symm i)⟩

end MerklePuzzles
