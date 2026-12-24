import VariableDensity.Reduction.Program
import VariableDensity.Reduction.Reader
import VariableDensity.Reduction.Stacks.Schedule

/-!
# States, and one step (Sections 2.8 and 4.3)

At any moment one key is in transit for each block. A path remembers its name for each of these keys, but it holds only
two strings, the latest of each stack. The paper lists the names stack by stack; here they are listed by block.

In each phase a path also takes one string out of a lock. It evaluates a copy in every sweep to the left. When that sweep
ends, the right stack is empty, and so its key index is free to hold the string that is being assembled.
-/

noncomputable section
namespace VariableDensity.Stacks
open Complexity Cryptography Function

/-- The program's own memory. -/
structure Control (Guess Counter : Type) (w l : ℕ) where
  /-- Which string of the locked key this path assembles. -/
  name : Name w l
  /-- The guess whose lock it opens. -/
  guess : Guess
  /-- The terms of the present copy, added up so far. -/
  sum : F2
  counter : Counter
  deriving Fintype

/-- What a path remembers, apart from the key index of the stack from which the present time was taken. -/
structure State (Guess Counter : Type) (n w l : ℕ) where
  control : Control Guess Counter w l
  /-- The path's name for the key in transit of each block. -/
  names : Fin (n + 1) → Name w l
  /-- The key index of the other stack. -/
  other : Str l
  deriving Fintype

/-- There is a lock for each block, each guess for it, and each name. A lock is a list of copies. In the paper the path
for the pad opens no lock. Here it opens one that holds the string 0, so that all paths run the same program. -/
abbrev Locks (Guess Copy : Type) (n w l : ℕ) : Type := Fin (n + 1) × Guess × Name w l → Copy → Ballot (Fin (n + 1)) Guess

variable {Guess Copy Counter : Type} {n m w l : ℕ}

theorem State.card [Fintype Guess] [Fintype Counter] : Fintype.card (State Guess Counter n w l) =
    2 * Fintype.card Guess * Fintype.card Counter * (w * l + 1) ^ (n + 2) * 2 ^ l := by
  simp [← Fintype.card_congr (proxy_equiv% (State Guess Counter n w l)),
    ← Fintype.card_congr (proxy_equiv% (Control Guess Counter w l))]
  ring

/-- The guess whose lock is being opened, when the guess for the present block is `y`. A round begins at the block of the
lock, and there the path picks the guess up. -/
def Control.opens (σ : Control Guess Counter w l) (t : Time n m) (y : Guess) : Guess := if t.place = 0 then y else σ.guess

/-- A path arrives at the time `t`, with the string `α` on the stack of `t` and `β` on the other. Its name for the key of
`t` is taken off, so that it meets the paths with the other names. -/
def arrive (t : Time n m) (σ : Control Guess Counter w l) (names : Fin (n + 1) → Name w l) (α β : Str l) :
    Node (Time n m) (State Guess Counter n w l) l × Name w l :=
  (⟨t, ⟨σ, update names t.block none, β⟩, α⟩, names t.block)

variable (M : Reader Copy Counter (Str l) (m + 1))

/-- The bit that an edge reads: the terms of the present block in the present copy, under the guess `y`. -/
def read (v : Node (Time n m) (State Guess Counter n w l) l) (y : Guess) (locks : Locks Guess Copy n w l) : F2 :=
  locks (v.time.phase, v.state.control.opens v.time y, v.state.control.name) (M.copy v.time.round) v.time.block y

variable [Zero Guess]

/-- The paper's map `M_t(y)`, on the control state and the key index `α`. A sweep to the left adds up the bits `b` that it
reads, and its last step passes the sum to the reader as one vote. -/
def execute (t : Time n m) (y : Guess) (b : F2) (σ : Control Guess Counter w l) (α : Str l) :
    Control Guess Counter w l × Str l :=
  if t.sweep = .right then (σ, α)
  else if t.place ≠ .last n then ({ σ with guess := σ.opens t y, sum := b + σ.sum }, α)
  else
    let (counter, α) := M.step t.round (b + σ.sum) (σ.counter, α)
    ({ σ with guess := 0, sum := 0, counter }, α)

/-- The paper's map `μ_t(y)`: the path with the name `q` that leaves the node `v` in the table of the guess `y`. -/
def step (κ : Keys (Time n m) Guess w l) (b : F2) (v : Node (Time n m) (State Guess Counter n w l) l) (y : Guess)
    (q : Name w l) : Node (Time n m) (State Guess Counter n w l) l × Name w l :=
  let t := v.time
  let (σ, α) := execute M t y b v.state.control v.index
  let β := v.state.other
  if t.EndsPhase then
    -- The next key of this block has come out of its lock. The path splits to take the next block's key out of its lock.
    arrive t.next { σ with name := q } (update v.state.names t.block σ.name) β α
  else
    -- The path splits to carry the key of the next visit to this block, on the other stack.
    let β := carry (κ (t.revisit, y, β)) β q
    let names := update v.state.names t.block q
    -- At the end of a sweep, the stacks change roles.
    if t.next.sweep = t.sweep then arrive t.next σ names α β else arrive t.next σ names β α

/-- **The keys form chains.** A step uses only a key for the same guess and the next visit to the same block. The last
step of a phase uses none, so no chain is a circle. -/
theorem step_congr (κ κ' : Keys (Time n m) Guess w l) (b : F2) (v : Node (Time n m) (State Guess Counter n w l) l)
    (y : Guess) (same : ∀ t α, t.block = v.time.block → v.time.visits < t.visits → κ (t, y, α) = κ' (t, y, α)) :
    step M κ b v y = step M κ' b v y := by
  funext q
  by_cases ends : v.time.EndsPhase
  · simp only [step, ite_eq_left ends]
  · simp only [step, same v.time.revisit _ v.time.block_revisit (by rw [Time.visits_revisit ends]; omega)]

end VariableDensity.Stacks
