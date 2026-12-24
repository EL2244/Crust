import EKEM.Definitions.Security

/-! # Worlds, marks and interrupted runs

Once all the random choices of a game are fixed, what is left is a *world*: a deterministic way of answering queries,
which may depend on the record of the challenges so far. A run with *marks* measures before each query whether its
question is marked, and is interrupted if it is. This is the semi-classical oracle of Ambainis, Hamburg and Unruh. -/

noncomputable section
namespace EKEM
open Matrix Shared.Quantum

/-- The record lists the keys under which challenges have been requested, in order. -/
abbrev Record : Type := List ℕ

/-- The index of the key that a question to the game is about. -/
def keyIndex (question : List Bool) : ℕ := number (question.take 32)

/-- The record after a query. The kind `none` is a hash query. -/
def Record.next (s : Record) (kind : Option Query) (question : List Bool) : Record :=
  match kind with
  | some .challenge => s ++ [keyIndex question]
  | _ => s

structure World where
  hash : Record → Hash
  /-- The answer `none` ends the game without a result. -/
  answer : Record → Query → List Bool → Option (List Bool)

/-- The answer to a classical query. The kind `none` is a hash query. -/
def World.response (W : World) (s : Record) : Option Query → List Bool → Option (ℕ → Bool)
  | none, x => some (W.hash s x)
  | some kind, x => (W.answer s kind x).map padded

/-- A set of marked questions, for each record and each kind of query. The kind `none` is a hash query. -/
abbrev Marks : Type := Record → Option Query → List Bool → Prop

open Classical in
/-- The probability that, within `t` instructions, the run with the marks `Z` is interrupted at a question that is in
`target`. The target is meant to be a part of `Z`. -/
def Program.caughtFrom (A : Program Query) (W : World) (Z target : Marks) (input : ℕ → Bool) :
    (t : ℕ) → Option A.Line → Memory A.Array → Record → Ket (A.Qubit → Bool) → ℝ
  | _, none, _, _, _ => 0
  | 0, some _, _, _, _ => 0
  | t + 1, some l, M, s, ψ =>
    let go (outcome : ℕ → Bool) := A.caughtFrom W Z target input t (A.after l M) ((A.instr l).effect input outcome M)
    let query (kind : Option Query) (x : List Bool) (answer : Option (ℕ → Bool)) : ℝ :=
      (if target s kind x then normSq ψ else 0) +
        if Z s kind x then 0 else answer.elim 0 fun y => go y (s.next kind x) ψ
    match A.instr l with
    | .coin _ => (∑ b, go (padded [b]) s ψ) / 2
    | .gate g => go (padded []) s (g.op *ᵥ ψ)
    | .measure q _ => ∑ b, go (padded [b]) s (proj (· q = b) *ᵥ ψ)
    | .hash question _ => query none (question.read M) (some (W.hash s (question.read M)))
    | .superposedHash _ _ wires =>
      let question (z : A.Qubit → Bool) := List.ofFn fun i => z (wires (.inl i))
      normSq (proj (fun z => target s none (question z)) *ᵥ ψ) +
        go (padded []) s (onWires wires (xorOracle fun x j => W.hash s (.ofFn x) j) *ᵥ
          proj (fun z => ¬ Z s none (question z)) *ᵥ ψ)
    | .ask kind question _ => query (some kind) (question.read M) ((W.answer s kind (question.read M)).map padded)
    | _ => go (padded []) s ψ

/-- The same, from the start of the program. -/
def Program.caught (A : Program Query) (t : ℕ) (W : World) (Z target : Marks) (input : List Bool) : ℝ :=
  A.caughtFrom W Z target (padded input) t A.start (fun _ => false) [] zeros

end EKEM
