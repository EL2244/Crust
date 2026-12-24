import SixRounds.Birthday.Tables

/-!
# The simulator

The simulator completes a chain when its length reaches six, counting both halves if it passes through a cipher query. At that
point `2 w` entries are missing. The simulator first draws entries until the chain touches one end of the network, leaving at
least `w` open at the other end. It then asks the cipher where the chain has to arrive, draws all but `w` of the entries that
are still missing, and adapts the rest.

To find the chains that pass through the distinguisher's cipher queries, it queries the cipher at its *checks*. These are the
chains at an end of the network in which some pair of entries leads to a further entry, and there are few of them.

This is a simpler variant of the paper's Procedure 19.3.
* There are no aborts. The cascade has a limited number of steps, and `Simulators.Cache` adds the cache and the limit on queries.
* Every step searches the whole table. `Fast.Simulator` makes the same moves in time `O(q²)`.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Cryptography

variable {r : ℕ} {K Tag W X : Type}

/-- The simulator's memory: its table, and the random words that it has not used yet. -/
abbrev Memory (r : ℕ) (Tag W : Type) : Type := List (Entry r Tag W) × List W

/-- Answer at `z` with the next random word. -/
def draw (M : Memory r Tag W) (z : Point r Tag W) : Memory r Tag W := (M.1 ++ [(z, M.2.headD z.2.2)], M.2.tail)

/-- The cipher query that starts at `σ` in the direction `d`. -/
def queryAt (d : Bool) (σ : Vertex r K X) : K × Bool × X := (σ.2.1, d, σ.2.2)

/-- Query the cipher at each of these vertices, and return each with the vertex at the other end. -/
def askAll : List (Bool × Vertex r K X) → QueryAlg (K × Bool × X) X (List (Bool × Vertex r K X × Vertex r K X))
  | [] => .ret []
  | (d, σ) :: rest => .ask (queryAt d σ) fun y => (askAll rest).bind fun answers => .ret ((d, σ, start r σ.2.1 (!d) y) :: answers)

namespace Network
variable (net : Network r K Tag W X) (T : List (Entry r Tag W))

/-- The vertex from which two adjacent entries are traversed in the direction `d`. -/
def origin (d : Bool) (left right : Entry r Tag W) : Vertex r K X :=
  net.next (!d) (net.between left.1 right.1) (if d then left.2 else right.2)

/-- A list that includes every chain of length two or more, in both directions, given by its first vertex. -/
def chains : List (Bool × Vertex r K X) :=
  (net.both T).flatMap fun e => (net.both T).flatMap fun e' => [false, true].map fun d => (d, net.origin d e e')

/-- The chain that starts at `σ` has length six or more, and is to be extended in the direction `d` to the end of the network. -/
def Approaching (d : Bool) (σ : Vertex r K X) : Prop :=
  ¬net.Open T (!d) σ ∧ 6 ≤ net.reach T d σ ∧ 0 < ahead d (net.tip T d σ) ∧ net.w ≤ ahead (!d) σ

/-- The chain starts at an end of the network and is not complete. It has four entries, or its first two lead to a third. -/
def IsCheck (d : Bool) (σ : Vertex r K X) : Prop :=
  ahead d σ = r ∧ 0 < ahead d (net.tip T d σ) ∧
    (4 ≤ net.reach T d σ ∨ 3 ≤ net.reach T d σ ∧ net.Rising T d (net.move T d σ))

/-- Fill the gap from `a` to `b`, drawing all but the last `w` entries. -/
def finish (M : Memory r Tag W) (d : Bool) (a b : Vertex r K X) : Memory r Tag W :=
  let n := ahead d a - ahead d b - net.w
  (M.1 ++ net.fill d a (M.2.take n) b.2.2, M.2.drop n)

/-- One step towards completing a chain of length six, if there is one. -/
def advance (M : Memory r Tag W) : QueryAlg (K × Bool × X) X (Memory r Tag W) :=
  match (net.chains M.1).find? fun p => net.Approaching M.1 p.1 p.2 with
  | some (d, σ) => .ret (draw M (net.point d (net.tip M.1 d σ)))
  | none => (askAll ((net.chains M.1).filter fun p => net.IsCheck M.1 p.1 p.2)).bind fun answers => .ret <|
    match answers.find? fun a => 6 ≤ net.reach M.1 a.1 a.2.1 + net.reach M.1 (!a.1) a.2.2 with
    | some (d, σ, τ) => net.finish M d (net.tip M.1 d σ) (net.tip M.1 (!d) τ)
    | none => M

/-- Take `n` such steps. -/
def cascade : ℕ → Memory r Tag W → QueryAlg (K × Bool × X) X (Memory r Tag W)
  | 0, M => .ret M
  | n + 1, M => (net.advance M).bind (cascade n)

/-- The simulator, for a table of at most `m` entries in each round. Every step of the cascade that does anything adds an
entry, so it takes as many steps as there is room in the table. -/
def simulator [Finite W] [Nonempty W] (m : ℕ) : Simulator (Point r Tag W) W (K × Bool × X) X where
  State := Memory r Tag W
  init := law fun ρ : Fin (r * m + r) → W => ([], List.ofFn ρ)
  step M z :=
    letI M := if z ∈ net.points M.1 then M else draw M z
    (net.cascade (r * m - M.1.length) M).bind fun M => .ret (net.answer M.1 z, M)

end Network
end SixRounds.Birthday
