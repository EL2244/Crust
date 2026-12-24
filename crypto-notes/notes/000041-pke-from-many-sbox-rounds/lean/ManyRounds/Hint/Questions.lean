import ManyRounds.Hint.Plaintexts

/-! # The questions

An S-box that is fed by a column c and a special column ν is a square table: c selects a line and ν a position in it. A
question asks whether some input of c selects one of the lines that a list of reference inputs selects. The answers for
λ independent lists are a fingerprint of the line. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R : ℕ} {C : Design D u}

/-- The lists of the reduction. They are drawn at random and then fixed. -/
structure Lists (C : Design D u) (R : ℕ) where
  /-- The S-box inputs on which a plaintext must stay in round j. -/
  kept : ℕ → Finset (Word C.K)
  /-- The probes of round j, which reveal entries of round j + 1. -/
  probes : ℕ → Finset (Word C.K × Word C.K)
  /-- The lists of reference inputs. -/
  references : Fin (seedLength R D u) → Finset (Word C.K)
  card_kept : ∀ j, #(kept j) ≤ listLength R D u j
  card_probes : ∀ j, #(probes j) ≤ listLength R D u j
  card_references : ∀ i, #(references i) ≤ 2 ^ u
  zero_mem_references : ∀ i, 0 ∈ references i

/-- A way to ask about the inputs of a column. -/
structure Test (D n : ℕ) where
  /-- The column c that is asked about. -/
  column : Fin D
  /-- The half that it sends to the target. -/
  half : Fin 2
  /-- Which of the two partners of c is the special column ν. -/
  whichPartner : Fin 2
  /-- Which of two spare cells of c is left free, so that a position may shift the line. -/
  whichShift : Fin 2
  /-- The list of references. -/
  list : Fin n

instance {n : ℕ} : Fintype (Test D n) :=
  Fintype.ofEquiv (Fin D × Fin 2 × Fin 2 × Fin 2 × Fin n)
    ⟨fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => (a, b, c, d, e), fun _ => rfl, fun _ => rfl⟩

namespace Test
variable {n : ℕ} (τ : Test D n)

def partner : Fin D := ManyRounds.partner τ.column τ.whichPartner

/-- The cell of the next round that c and ν feed. -/
def target : Cell D := Cell.fedBy τ.half τ.column τ.partner

def shiftCell (C : Design D u) (j : ℕ) : Cell D := C.spare j τ.column (if τ.whichShift = 0 then 2 else 3)

/-- The line of the target that the state b selects. -/
def line (key : C.Key R) (j : ℕ) (b : State D C.K) : C.K := C.round j (key.layer j) b τ.target τ.half

end Test

namespace Lists
variable (L : Lists C R)

/-- The inputs at which the receiver is to learn the S-boxes of round j. -/
def asked (j : ℕ) : Finset (Word C.K) :=
  L.kept j ∪ (L.probes j).image Prod.fst ∪ (L.probes j).image Prod.snd ∪ univ.biUnion L.references

/-- The test τ is applied to b. Such a state has a word σ in one cell of the column, possibly the word (1, 1) in one spare
cell, and zeros elsewhere. -/
def Asks (j : ℕ) (τ : Test D (seedLength R D u)) (b : State D C.K) : Prop :=
  Allowed b ∧ b (τ.shiftCell C j) = 0 ∧ ∃ β, C.column j β = τ.column ∧ ∃ σ ∈ L.asked j, ∃ one : Bool,
    b = update (Pi.single (C.spare j τ.column 1) (if one then 1 else 0)) β σ

structure Question (j : ℕ) where
  test : Test D (seedLength R D u)
  input : State D C.K
  asks : L.Asks j test input

theorem Question.injective {L : Lists C R} {j : ℕ} : Injective fun e : L.Question j => (e.test, e.input) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  cases h
  rfl

instance (j : ℕ) : Fintype (L.Question j) := @Fintype.ofFinite _ (Finite.of_injective _ Question.injective)

/-- The answer is yes: the input selects the same line as some reference. -/
def Question.Positive {L : Lists C R} {j : ℕ} (e : L.Question j) (key : C.Key R) : Prop :=
  ∃ a ∈ L.references e.test.list,
    e.test.line key j (Pi.single (C.spare j e.test.column 0) a) = e.test.line key j e.input

end Lists

/-- What the receiver needs of the lists of references, in order to read the S-boxes off the answers. -/
structure Fingerprints {n : ℕ} (references : Fin n → Finset (Word C.K)) (key : C.Key R) : Prop where
  /-- Each half of each S-box takes every value at some reference. -/
  onto : ∀ j < R, ∀ β s v, ∃ i, ∃ a ∈ references i, (key.layer j β).1 a s = v
  /-- Different lines have different fingerprints. -/
  injective : ∀ j < R, ∀ c s,
    Injective fun v i => ∃ a ∈ references i, (key.layer j (C.spare j c 0)).1 a s = v
  /-- The word (1, 1) does shift the line. -/
  shifts : ∀ j < R, ∀ c s, (key.layer j (C.spare j c 1)).1 1 s ≠ 0

end ManyRounds
