import Shared.Complexity.Bits.Strings
import VariableDensity.Definitions

/-!
# Programs whose paths carry keys (Sections 2.4 to 2.6)

A row of LPN will have an entry for every node of a program and every guess. Each entry is hidden by a mask, which is a value
of `F` under a key of the reduction. To cancel a mask, the path that leads to its node splits: one path carries each string
of the key and contributes its term, and one more path contributes the pad of the node.

This file says what the tables need from a program. The program with two stacks is built in the folder `Stacks`.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography

variable {Time State Block Guess Locks : Type} {w l : ℕ}

/-! ## Carrying a key one string at a time -/

/-- The paths that carry a key are named by the `w l` strings of the key. The name `none` is for the path that contributes
the pad. -/
abbrev Name (w l : ℕ) : Type := Option (Fin w × Fin l)

theorem card_name : Fintype.card (Name w l) = w * l + 1 := by simp

/-- String number `p` of a key or an input, extended with zeros to `l` bits. -/
def stringAt (k : Strings w l) (p : Fin w × Fin l) : Str l := resize _ l (k p.1 p.2)

/-- A path that holds the string `α` splits to carry the key `k`. The path for the pad keeps `α`, and each of the others
overwrites it with a string of the key. This is the paper's map `Φ`. -/
def carry (k : Strings w l) (α : Str l) : Name w l → Str l
  | none => α
  | some p => stringAt k p

/-! ## Nodes and their keys -/

/-- A node of the program: a time, and what a path holds at that time. -/
structure Node (Time State : Type) (l : ℕ) where
  time : Time
  /-- Everything that a path remembers, apart from the key index. This is the paper's `c`. -/
  state : State
  /-- The key index `α`, which selects the key of the node's mask. -/
  index : Str l
  deriving Fintype

theorem Node.card [Fintype Time] [Fintype State] :
    Fintype.card (Node Time State l) = Fintype.card Time * Fintype.card State * 2 ^ l := by
  simp [← Fintype.card_congr (proxy_equiv% (Node Time State l)), mul_assoc]

/-- The reduction draws a key `κ (t, y, α)` for each time, guess and key index. -/
abbrev Keys (Time Guess : Type) (w l : ℕ) : Type := Time × Guess × Str l → Strings w l

/-- Which key masks the entry of a node in the table of the guess `y`. -/
def Node.key (v : Node Time State l) (y : Guess) : Time × Guess × Str l := (v.time, y, v.index)

/-! ## Programs -/

/-- A program visits one block at each time, and has an edge out of each node for each guess for that block. -/
structure Program (Time State Block Guess Locks : Type) [Bits Locks] (w l : ℕ) where
  /-- The block that a time visits. -/
  block : Time → Block
  /-- The one bit of the locks that an edge reads. -/
  read : Node Time State l → Guess → Locks → F2
  read_isProj : ∀ v y, IsProj (read v y)
  /-- Given the keys and that bit, an edge sends out a path for each name. A path arrives at the next time with a state, a
  string, and its name for the key of that time. -/
  step : Keys Time Guess w l → F2 → Node Time State l → Guess → Name w l → Node Time State l × Name w l
  /-- The keys form chains. An edge hands over only keys for the same guess and the same block, which are later in a fixed
  order. -/
  chains : ∃ order : Time → ℕ, ∀ κ κ' b v y,
    (∀ t α, block t = block v.time → order v.time < order t → κ (t, y, α) = κ' (t, y, α)) → step κ b v y = step κ' b v y
  /-- The nodes at which the loop is cut. -/
  cut : Node Time State l → Prop
  /-- The paths that contribute pads cannot go round in a circle without passing the cut. -/
  acyclic : ∃ rank : Node Time State l → ℕ, ∀ κ b v y q v', step κ b v y q = (v', none) → ¬cut v' → rank v < rank v'
  /-- The node `o`, at which the true paths cross the cut. -/
  start : Node Time State l

/-- Under the guesses `r`, the paths that leave the nodes of `secret` are exactly those that cancel the pads and masks of
these nodes. This is the paper's equation `μ_t u_t = Φ_{t+1} u_{t+1}`, tested against every linear form `g`. -/
structure Program.ClosesUp [Bits Locks] (P : Program Time State Block Guess Locks w l) (κ : Keys Time Guess w l)
    (locks : Locks) (r : Block → Guess) (secret : Finset (Node Time State l)) : Prop where
  cancel : ∀ g : Node Time State l × Name w l → F2,
    ∑ v ∈ secret, ∑ q, g (P.step κ (P.read v (r (P.block v.time)) locks) v (r (P.block v.time)) q) =
      ∑ v ∈ secret, ∑ q, g ({ v with index := carry (κ (v.key (r (P.block v.time)))) v.index q }, q)
  crosses_once : ∀ v, v ∈ secret ∧ P.cut v ↔ v = P.start

end VariableDensity
