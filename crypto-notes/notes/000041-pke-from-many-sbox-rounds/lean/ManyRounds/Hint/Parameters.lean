import ManyRounds.Cipher.Field

/-! # Parameters

The cipher has R + 1 rounds, and the reduction has a stage for each round j < R. A stage repeats everything often enough
to make up for the sparse knowledge that the later stages provide. It must then ask far fewer questions than they do, so
that most S-box entries stay unused. All the numbers of repetitions are small powers of N = 4^u. -/

namespace ManyRounds

variable (R D u : ℕ)

/-- The number of repetitions in one stage is this power of the number in the next. -/
def gap : ℕ := 100 * ((R + 1) * D ^ 2 + 1)

/-- The length λ of a seed. -/
def seedLength : ℕ := 2 ^ (u / (100 * gap R D ^ (R + 1)))

/-- The number t of repetitions in stage j. -/
def repeats (j : ℕ) : ℕ := seedLength R D u ^ gap R D ^ (R - j)

/-- The number of entries of an S-box that stage j may list. -/
def listLength (j : ℕ) : ℕ := 4 ^ u / repeats R D u j ^ 30

/-- The number of positions among which a mask of stage j chooses. -/
def numPositions (j : ℕ) : ℕ := 2 ^ u / repeats R D u j ^ 20 + 1

/-- The number of known plaintexts from which one is selected. -/
def poolSize : ℕ := (4 ^ u) ^ (4 * D * (R + 1))

theorem seedLength_pos : 0 < seedLength R D u := Nat.two_pow_pos _

theorem repeats_pos (j : ℕ) : 0 < repeats R D u j := Nat.pow_pos (seedLength_pos R D u)

instance : NeZero (seedLength R D u) := ⟨Nat.ne_of_gt (seedLength_pos R D u)⟩
instance (j : ℕ) : NeZero (repeats R D u j) := ⟨Nat.ne_of_gt (repeats_pos R D u j)⟩
instance (j : ℕ) : NeZero (numPositions R D u j) := ⟨Nat.succ_ne_zero _⟩

/-- The regime of the proof: a modest width and long words. It holds for all large u. -/
structure Large : Prop where
  wide : 300 * (R + 1) ≤ D
  /-- λ exceeds every constant that we meet. -/
  constants : 2 ^ gap R D ^ 2 ≤ seedLength R D u
  /-- 2^λ exceeds every polynomial in N that we meet. -/
  logarithms : (gap R D * u) ^ 2 ≤ seedLength R D u

end ManyRounds
