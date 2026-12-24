import Bisection.Certificate.Tables

/-! # The program for the rounds (Section 7.4)

It follows the distribution of a message through the rounds, as the color `c` sees it.

Only `nextTails`, `State.load`, `exceeds` and `advance` matter for the proof. The interpreter runs `runRounds`, with
`round`, `differences` and `State.save`, to propose the states, and nothing is proved about these four. -/

namespace Bisection.Certificate

/-- The paper's `p (x, z; m)`: a table for each message, from 5 down to -5. -/
abbrev State : Type := List Table

def messageList : List Int := [5, 4, 3, 2, 1, 0, -1, -2, -3, -4, -5]

/-- The table of the message `m`. -/
def State.mass (P : State) (m : Int) : Table := nth P (5 - m).toNat .zero

/-- The table of the messages from `m` up. -/
def State.tail (P : State) (m : Int) : Table := force (6 - m).toNat fun n => .sum (P.take n)

/-! ## One round -/

/-- A pinned vertex does not listen, so its term is the same in every round. -/
def pinnedTerm (l : Label) : Term := ⟨l, densityTable, densityTable⟩

def computePinned : Stored :=
  (tablesOf 352 176 [[pinnedTerm .pinnedBlue], [pinnedTerm .pinnedRed]]).map (·.toList 128)

store pinnedRows := computePinned

@[csimp] theorem pinnedRows_eq : pinnedRows = computePinned := by decide +kernel

/-- The table of the branches whose top is pinned to the color `c`. -/
def pinnedTable (c : Bool) : Table := .ofList 128 (nth pinnedRows c.toNat [])

/-- An unpinned vertex that hears `a` sends at least `m` if the other message is at least `needed l m a`. The value 6
means that no message is enough. -/
def needed : Label → Int → Int → Int
  | .red, m, a => if m ≤ -4 then -5 else if m - min a 4 ≤ 5 then m - min a 4 - 1 else 6
  | .blue, m, a => if 5 ≤ m then 6 else if -4 ≤ m - max a (-4) then m - max a (-4) + 1 else -5
  | _, _, _ => 6

/-- The terms in which an unpinned vertex sends at least `m`. -/
def termsFrom (c : Bool) (P Q : State) (m : Int) : List Term :=
  [Label.blue, .red].flatMap fun l => (messageList.filter (needed (l.seenBy c) m · ≤ 5)).map fun a =>
    ⟨l, P.mass a, Q.tail (needed (l.seenBy c) m a)⟩

/-- Lower bounds for the right-hand side of (7.7), for `m` from 5 down to -5, with `P` for one branch and `Q` for the
other. At an unpinned vertex only the points with `|s| ≤ 80` and `|x|, |y| ≤ 128` are kept. -/
def nextTails (c : Bool) (P Q : State) : List Table :=
  let unpinned := tablesOf 80 128 (messageList.dropLast.map (termsFrom c P Q))
  unpinned.map (fun T => .sum [T, pinnedTable c]) ++ [densityTable]

/-- Tables whose partial sums are the given tails less `taken`, as far as these increase. -/
def differences (taken : Table) : List Table → State
  | [] => []
  | T :: tails => let mass := T.monus taken; mass :: differences (.sum [taken, mass]) tails

/-- One round. It gives up a little, so that later inequalities do not fail by an error of rounding. -/
def round (c : Bool) (P : State) : State := differences (.const fun _ => 8) (nextTails c P P)

/-! ## Storing and comparing states -/

/-- Two tables share a list, in the lower and upper halves of its digits. -/
def State.save : State → Stored
  | A :: B :: rest => List.zipWith (fun a b => a + b <<< 42) (A.toList 80) (B.toList 80) :: save rest
  | rest => rest.map (·.toList 80)

/-- The saved states are numbered from 1. The state 0 has no mass at all. -/
def State.load (saved : Stored) : Nat → State
  | 0 => []
  | n + 1 => (List.range 11).map fun k => .ofList 80 ((nth saved (6 * n + k / 2) []).map (· >>> (42 * (k % 2))))

/-- Runs the rounds, and saves the states after the listed numbers of rounds. -/
def runRounds (c : Bool) (keep : List Nat) : Stored := Id.run do
  let mut saved := []
  let mut current := []
  for k in [1 : keep.getLastD 0 + 1] do
    current := (round c (.load current 1)).save
    if k ∈ keep then saved := saved ++ current
  return saved

/-- In the rows that are saved, the tails `T` are at least those of `P + t (Q - P)`, where `t` is in millionths. -/
def exceeds (T : List Table) (P Q : State) (t : Nat) : Bool :=
  (List.range 11).all fun n => (List.range 160).all fun k => force (368 + k) fun i =>
    let tail (P : State) := sumOver (P.take (n + 1)) (·.rows.row i)
    let blend (a b : Nat) := (a.mul 1000000).add (b.mul t)
    (monus Table.guards (blend (tail P) (tail Q)) (blend ((nth T n .zero).rows.row i) (tail P))).beq 0

/-- Where a round takes the point `t` of a segment, if it takes the two ends to `a₀` and `a₂`, and a mixed round leads
to `a₁`. All points are in millionths. The result is rounded down, and is at most the end of the segment. -/
def advance (a₀ a₁ a₂ t : Nat) : Nat :=
  min 1000000 (((1000000 - t) ^ 2 * a₀ + 2 * t * (1000000 - t) * a₁ + t ^ 2 * a₂) / 1000000 ^ 2)

end Bisection.Certificate
