import SixRounds.Definitions

/-!
# The paper's measure of time

Section 9.1 of the paper charges unit cost for the operations on words and keys, for comparisons and cipher queries, for drawing
a random word, and for insertions, deletions and searches in ordered dictionaries. A `Machine` has a fixed number of registers and
dictionaries, and each of its steps applies a fixed combination of these operations, with no loop. So a step takes constant time
in the paper's sense. One machine serves all groups, which it knows only by their operations. It draws words only uniformly,
though the paper would also let it draw them outside a stored set.

Two conveniences hide no work. A counter can grow only by a constant in a step, so its length stays logarithmic in the numbers
of queries. And dictionaries are values that may be copied, as persistent balanced trees are, whose operations cost no more than
those of ordinary ones.
-/

noncomputable section
namespace SixRounds
open Cryptography

/-- The keys and words with which a machine computes. The orders are arbitrary, and are there for the dictionaries. -/
structure Alphabet : Type 1 where
  Key : Type
  Word : Type
  [finiteKey : Finite Key] [finiteWord : Finite Word]
  [keyOrder : LinearOrder Key] [wordOrder : LinearOrder Word]
  [group : AddGroup Word]
  /-- The key schedule of the Even–Mansour cipher. -/
  roundKey : ℕ → Key → Word
  /-- The key that has a given round key. A statement says for which rounds this is correct. -/
  keyOf : ℕ → Word → Key

attribute [instance] Alphabet.finiteKey Alphabet.finiteWord Alphabet.keyOrder Alphabet.wordOrder Alphabet.group

/-! ## Data -/

/-- The kinds of data. A dictionary is a set of records, and the tape holds the random words that have not been drawn yet. -/
inductive Shape
  | bit | number | key | word | pair (a b : Shape) | option (a : Shape) | dictionary (a : Shape) | tape

@[inherit_doc Shape] scoped infixr:35 " ⊗ " => Shape.pair

namespace Shape

/-- The values of a shape. -/
@[reducible] def Data (A : Alphabet) : Shape → Type
  | bit => Bool | number => ℕ | key => A.Key | word => A.Word
  | a ⊗ b => a.Data A × b.Data A
  | option a => Option (a.Data A)
  | dictionary a => Finset (a.Data A)
  | tape => List A.Word

/-- A record is a tuple of bits, numbers, keys and words. -/
def IsRecord : Shape → Prop
  | bit | number | key | word => True
  | a ⊗ b => a.IsRecord ∧ b.IsRecord
  | option _ | dictionary _ | tape => False

/-- Records are ordered lexicographically. Other data cannot be compared. -/
@[instance_reducible] def order (A : Alphabet) : ∀ a : Shape, a.IsRecord → LinearOrder (a.Data A)
  | bit, _ | number, _ | key, _ | word, _ => inferInstance
  | a ⊗ b, h => letI := a.order A h.1; letI := b.order A h.2; .lift' toLex toLex.injective

/-- The least record in a dictionary, or `none` if it is empty. Mathlib writes this `none` as `⊤`. -/
def IsRecord.least {a : Shape} (h : a.IsRecord) {A : Alphabet} (D : Finset (a.Data A)) : Option (a.Data A) :=
  letI := a.order A h; D.min

end Shape

/-! ## Operations -/

open Shape Classical in
/-- The functions that are put together from a fixed number of basic operations. -/
inductive IsOperation : ∀ a b : Shape, (∀ A, a.Data A → b.Data A) → Prop
  -- Moving data around, and branching.
  | id {a} : IsOperation a a fun _ x => x
  | comp {a b c f g} : IsOperation a b f → IsOperation b c g → IsOperation a c fun A x => g A (f A x)
  | both {a b c f g} : IsOperation a b f → IsOperation a c g → IsOperation a (b ⊗ c) fun A x => (f A x, g A x)
  | fst {a b} : IsOperation (a ⊗ b) a fun _ (x, _) => x
  | snd {a b} : IsOperation (a ⊗ b) b fun _ (_, y) => y
  | nothing {a b} : IsOperation a (option b) fun _ _ => none
  | just {a} : IsOperation a (option a) fun _ x => some x
  | elim {a b c f g} : IsOperation a c f → IsOperation (a ⊗ b) c g →
    IsOperation (a ⊗ option b) c fun A (x, o) => o.elim (f A x) fun y => g A (x, y)
  | select {a} : IsOperation (bit ⊗ a ⊗ a) a fun _ (v, x, y) => bif v then x else y
  -- Counters.
  | constant {a} (n : ℕ) : IsOperation a number fun _ _ => n
  | increment (c : ℕ) : IsOperation number number fun _ n => n + c
  | minus : IsOperation (number ⊗ number) number fun _ (m, n) => m - n
  | less : IsOperation (number ⊗ number) bit fun _ (m, n) => decide (m < n)
  -- Words and keys. They are compared by the dictionaries.
  | zero {a} : IsOperation a word fun _ _ => 0
  | add : IsOperation (word ⊗ word) word fun _ (x, y) => x + y
  | neg : IsOperation word word fun _ x => -x
  | roundKey : IsOperation (number ⊗ key) word fun A (i, k) => A.roundKey i k
  | keyOf : IsOperation (number ⊗ word) key fun A (i, x) => A.keyOf i x
  | draw : IsOperation tape (option word ⊗ tape) fun _ ρ => (ρ.head?, ρ.tail)
  -- Dictionaries. A search finds the least record, or the least that begins with given fields.
  | empty {a b} : b.IsRecord → IsOperation a (dictionary b) fun _ _ => ∅
  | store {a} : a.IsRecord → IsOperation (dictionary a ⊗ a) (dictionary a) fun _ (D, x) => insert x D
  | delete {a} : a.IsRecord → IsOperation (dictionary a ⊗ a) (dictionary a) fun _ (D, x) => D.erase x
  | minimum {a} (h : a.IsRecord) : IsOperation (dictionary a) (option a) fun _ D => h.least D
  | search {a b} (h : (a ⊗ b).IsRecord) :
    IsOperation (dictionary (a ⊗ b) ⊗ a) (option b) fun _ (D, x) => h.2.least ({z ∈ D | z.1 = x}.image Prod.snd)

/-- Such a function. -/
structure Operation (a b : Shape) : Type 1 where
  run : ∀ A, a.Data A → b.Data A
  isOperation : IsOperation a b run

/-! ## Machines -/

open Shape in
/-- A machine for a simulator. A query to it consists of a round (counted from 0), a tag and a word, where the tag is the key
for Feistel and the direction for Even–Mansour. -/
structure Machine (tag block : Shape) : Type 1 where
  memory : Shape
  /-- For `q` queries, its tape has `coins.1 * q + coins.2` random words. -/
  coins : ℕ × ℕ
  /-- Its first memory, given that length, the number of queries that it may make itself, and the tape. -/
  start : Operation (number ⊗ number ⊗ tape) memory
  /-- How it takes in a query. -/
  receive : Operation (memory ⊗ number ⊗ tag ⊗ word) memory
  /-- Its answer, if it is ready. -/
  answer : Operation memory (option word)
  /-- Otherwise, the cipher query that it makes in this step, if any. -/
  ask : Operation memory (option (key ⊗ bit ⊗ block))
  /-- Its memory after the step, given the cipher's answer. -/
  step : Operation (memory ⊗ option block) memory

namespace Machine
variable {tag block : Shape} (M : Machine tag block) (A : Alphabet)

/-- Run the machine until it answers. The result is the answer, the time that is left, and the memory. A machine that has used up
its time answers 0. -/
def work : ℕ → M.memory.Data A → QueryAlg (A.Key × Bool × block.Data A) (block.Data A) (A.Word × ℕ × M.memory.Data A)
  | 0, s => .ret (0, 0, s)
  | time + 1, s =>
    match M.answer.run A s, M.ask.run A s with
    | some w, _ => .ret (w, time, s)
    | none, none => work time (M.step.run A (s, none))
    | none, some x => .ask x fun y => work time (M.step.run A (s, some y))

/-- The simulator that runs the machine for at most `time` steps in the whole interaction. Not counted are the
`O(q + 1)` operations that fill the tape, start the machine and take in the queries. -/
def simulator (r q qS time : ℕ) :
    Simulator (Fin r × tag.Data A × A.Word) A.Word (A.Key × Bool × block.Data A) (block.Data A) where
  State := ℕ × M.memory.Data A
  init :=
    letI length := M.coins.1 * q + M.coins.2
    law fun ρ : Fin length → A.Word => (time, M.start.run A (length, qS, List.ofFn ρ))
  step := fun (left, s) (i, z) => M.work A left (M.receive.run A (s, i, z))

end Machine
end SixRounds
