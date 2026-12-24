import SatTimeSpace.LocalReduction.Constraints
/-!
# Records

A unit holds twenty words: the record that it writes, and copies of three records that it reads. This
file passes between the words and the records, so that the others need not mention the copies.
-/
namespace SatTimeSpace.Records

/-- An address and four more words. -/
structure Record where
  addr : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

/-- The five words from number `s` on. -/
def recordAt (v : ℕ → ℕ) (s : ℕ) : Record :=
  ⟨v s, v (s + 1), v (s + 2), v (s + 3), v (s + 4)⟩

def Record.get (r : Record) (j : ℕ) : ℕ :=
  if j = 0 then r.addr else if j = 1 then r.a else if j = 2 then r.b else if j = 3 then r.c else r.d

def Record.Below (r : Record) (B : ℕ) : Prop :=
  r.addr < B ∧ r.a < B ∧ r.b < B ∧ r.c < B ∧ r.d < B

theorem Record.get_lt {r : Record} {B : ℕ} (h : r.Below B) (j : ℕ) : r.get j < B := by
  obtain ⟨_, _, _, _, _⟩ := h
  unfold Record.get
  split_ifs <;> assumption

theorem recordAt_eq {v v' : ℕ → ℕ} {z : ℕ} (same : ∀ j < 5, v (z + j) = v' j) :
    recordAt v z = recordAt v' 0 := by
  simpa [recordAt, same] using same 0

/-- The words of the units, if unit `u` writes `F u` and reads from the three units `P u`. -/
def wordsOf (F : ℕ → Record) (P : ℕ → ℕ × ℕ × ℕ) (u j : ℕ) : ℕ :=
  (F (if j < 5 then u else if j < 10 then (P u).1 else if j < 15 then (P u).2.1
    else (P u).2.2)).get (j % 5)

/-- Each of `U` units writes a record of words below `B`, and meets a condition on that record, on
three records of its choice, and on the record of the next unit. -/
def Solution (U B : ℕ) (condition : ℕ → Record → Record → Record → Record → Record → Prop)
    (F : ℕ → Record) : Prop :=
  (∀ u, (F u).Below B) ∧ ∀ u < U, ∃ k p c, k < U ∧ p < U ∧ c < U ∧
    condition u (F u) (F k) (F p) (F c) (F (u + 1))

/-- If the rules express a condition on records, a solution in words is one in records. -/
theorem hasSolution_iff {m w : ℕ} {R : ℕ → List (List Equation)}
    {condition : ℕ → Record → Record → Record → Record → Record → Prop}
    (express : ∀ (val : ℕ → ℕ → ℕ) u, (∃ r ∈ R u, ∀ q ∈ r, Equation.Holds val u q) ↔
      condition u (recordAt (val u) 0) (recordAt (val u) 5) (recordAt (val u) 10)
        (recordAt (val u) 15) (recordAt (val (u + 1)) 0)) :
    HasSolution m w R ↔ ∃ F, Solution (2 ^ m) (2 ^ w) condition F := by
  constructor
  · intro ⟨val, short, solves⟩
    refine ⟨fun u => recordAt (val u) 0, fun u => by and_intros <;> exact short _ _, fun u hu => ?_⟩
    obtain ⟨obeys, written⟩ := solves u hu
    obtain ⟨x, hx, first⟩ := written 0 (by omega)
    obtain ⟨y, hy, second⟩ := written 1 (by omega)
    obtain ⟨z, hz, third⟩ := written 2 (by omega)
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    dsimp only
    rw [← recordAt_eq first, ← recordAt_eq second, ← recordAt_eq third]
    exact (express val u).1 obeys
  · intro ⟨F, short, solves⟩
    choose! x y z solves using solves
    let reads (u : ℕ) := (x u, y u, z u)
    refine ⟨wordsOf F reads, fun u j => Record.get_lt (short _) _, fun u hu => ?_⟩
    obtain ⟨hx, hy, hz, holds⟩ := solves u hu
    refine ⟨(express (wordsOf F reads) u).2 holds, ?_⟩
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_implies, implies_true, true_and]
    refine ⟨⟨⟨_, hx, ?_⟩, _, hy, ?_⟩, _, hz, ?_⟩ <;> and_intros <;> rfl

end SatTimeSpace.Records
