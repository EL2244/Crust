import SixRounds.Birthday.Tips

/-!
# The intermediate game

Both worlds are compared with a game that sees the distinguisher's cipher queries and uses only independent uniform words
(Procedure 19.5). This file describes its states and its three moves: answering a cipher query (`State.link`), drawing one entry,
and filling the gap of a chain that passes through a cipher query (both are `State.add`).

The paper's bad events appear as follows. A move that adds entries should be `Lucky`, the answer to a cipher query should not be
`Occupied`, and every state should be `Good`.

A vertex with a direction, `(d, σ)`, is thought of as the front of a chain that is moving in the direction `d`. What lies
behind it is measured by `reach (!d) σ`.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X}

/-- A cipher query with its answer. The vertex `c d` is the one from which its chain sets out in the direction `d`. -/
abbrev Link (r : ℕ) (K X : Type) : Type := Bool → Vertex r K X

/-- The link for the query `(k, d, x)` with the answer `y`. -/
def Link.of (r : ℕ) (k : K) (d : Bool) (x y : X) : Link r K X := fun e => start r k e (if e = d then x else y)

/-- The table has a complete chain from each vertex of the link to the other. -/
def Network.Joins (net : Network r K Tag W X) (T : List (Entry r Tag W)) (c : Link r K X) : Prop :=
  ∀ d, net.tip T d (c d) = c !d

/-- A state of the game. Only the table is known to the simulator. -/
structure State (net : Network r K Tag W X) where
  table : List (Entry r Tag W) := []
  /-- The distinguisher's cipher queries, except those that were already answered by a complete chain. -/
  links : Finset (Link r K X) := ∅
  /-- The vertices between two entries that were added in the same move. -/
  adapted : Set (Vertex r K X) := ∅
  /-- How often a chain of length two or more has been hit by a random point of a new entry. -/
  crossings : ℕ := 0

namespace State
variable (s : State net)

/-- Going back from `σ`, one arrives at a cipher query. -/
def Anchored (d : Bool) (σ : Vertex r K X) : Prop := ∃ c ∈ s.links, net.tip s.table (!d) σ = c d

/-- The vertex lies on the complete chain of a cipher query. -/
def Closed (σ : Vertex r K X) : Prop := ∃ c ∈ s.links, ∀ d, net.tip s.table (!d) σ = c d

/-- What holds of every state that the game reaches by lucky moves. -/
structure Sound : Prop where
  valid : net.Valid s.table
  link_start : ∀ c ∈ s.links, ∀ d, ahead d (c d) = r
  link_key : ∀ c ∈ s.links, ∀ d, (c !d).2.1 = (c d).2.1
  link_unique : ∀ c ∈ s.links, ∀ c' ∈ s.links, ∀ d, c d = c' d → c = c'
  /-- The chain of a cipher query is complete, or has length at most six. -/
  link_short : ∀ c ∈ s.links, net.Joins s.table c ∨ net.reach s.table true (c true) + net.reach s.table false (c false) ≤ 6
  adapted_closed : ∀ σ ∈ s.adapted, s.Closed σ

/-! ## Long chains, and the pairs that lead to a point -/

/-- Behind `σ` there are four entries or a cipher query. -/
def LongEnd (d : Bool) (σ : Vertex r K X) : Prop := s.Anchored d σ ∨ 4 ≤ net.reach s.table (!d) σ

/-- The point is defined, or is an endpoint of a long chain. -/
def Occupied (z : Point r Tag W) : Prop :=
  z ∈ net.points s.table ∨ ∃ d σ, 0 < ahead d σ ∧ s.LongEnd d σ ∧ net.point d σ = z

/-- The entries around `μ` form an ascent or a descent whose later entry was drawn after the earlier one was fixed. -/
def Lead (d : Bool) (μ : Vertex r K X) : Prop := net.Rising s.table d μ ∧ μ ∉ s.adapted

/-- That pair of entries leads to the point `z`. -/
def LeadsTo (d : Bool) (μ : Vertex r K X) (z : Point r Tag W) : Prop :=
  s.Lead d μ ∧ 2 ≤ ahead d μ ∧ net.point d (net.move s.table d μ) = z

/-- Going back `l` entries from `μ`, one arrives at a vertex whose next point is `z`. -/
def ComesFrom (d : Bool) (l : ℕ) (μ : Vertex r K X) (z : Point r Tag W) : Prop :=
  l ≤ net.reach s.table (!d) μ ∧ l < ahead (!d) μ ∧ net.point (!d) ((net.move s.table !d)^[l] μ) = z

/-- Two parallel paths, of length two or three, lead to `z` (Definition 21.1). -/
def Doubled (z : Point r Tag W) : Prop :=
  ∃ d μ ν, μ ≠ ν ∧ s.LeadsTo d μ z ∧ s.LeadsTo d ν z ∧ ∃ l z', (l = 1 ∨ l = 2) ∧ s.ComesFrom d l μ z' ∧ s.ComesFrom d l ν z'

/-- The pair around `μ` leads in the direction `d`, to a point that is neither occupied nor doubled (or out of the
network). -/
def LeadsClear (d : Bool) (μ : Vertex r K X) : Prop := s.Lead d μ ∧ ∀ z, s.LeadsTo d μ z → ¬s.Occupied z ∧ ¬s.Doubled z

/-- The cipher queries that the simulator may have made: the chain that starts at `σ` contains a pair that leads to a further
entry. -/
def Checked (d : Bool) (σ : Vertex r K X) : Prop :=
  ahead d σ = r ∧ (4 ≤ net.reach s.table d σ ∧ net.move s.table d (net.move s.table d σ) ∉ s.adapted ∨
    3 ≤ net.reach s.table d σ ∧ s.Lead d (net.move s.table d σ))

/-! ## The moves -/

/-- Record a cipher query. -/
def link (c : Link r K X) : State net := { s with links := insert c s.links }

variable (C : Finset (Point r Tag W)) (B : List (Entry r Tag W))

/-- `z` is the far endpoint of a nontrivial chain that ends at a point of `C`. -/
def Beside (z : Point r Tag W) : Prop :=
  ∃ d σ, 0 < ahead d σ ∧ net.point d σ ∈ C ∧ net.Open s.table (!d) σ ∧
    0 < ahead (!d) (net.tip s.table (!d) σ) ∧ net.point (!d) (net.tip s.table (!d) σ) = z

/-- The chain behind `σ` is big: it is long once the points of `C` are defined and it has taken
one more step. -/
def Big (d : Bool) (σ : Vertex r K X) : Prop :=
  s.Anchored d σ ∨ 3 ≤ net.reach s.table (!d) σ ∨
    net.reach s.table (!d) σ = 2 ∧ 0 < ahead (!d) (net.tip s.table (!d) σ) ∧ net.point (!d) (net.tip s.table (!d) σ) ∈ C

/-- No bad event occurs when the entries `B` are added. Of their points, those in `C` were *chosen* beforehand, and the others
are random. The five conditions correspond to those of the same names in Definition 21.2. -/
structure Lucky : Prop where
  /-- A random point is not occupied, and is not at the far end of a chain that ends at a chosen point. -/
  miss : ∀ z ∈ net.points B, z ∉ C → ¬s.Occupied z ∧ ¬s.Beside C z
  /-- A big chain is sent to a point that is not occupied. -/
  extend : ∀ d σ, 2 ≤ ahead d σ → net.point d σ ∈ C → s.Big C d σ → ¬s.Occupied (net.point d (net.move B d σ))
  /-- If a chain of length two at a chosen point is joined to another chain, then its far end is clear. -/
  join : ∀ d σ, 0 < ahead d σ → net.point d σ ∈ C → 2 ≤ net.reach s.table (!d) σ →
    net.Open s.table d (net.move B d σ) → s.LeadsClear (!d) (net.move s.table (!d) σ)
  /-- If a random point hits a chain of length three, then its far end is clear. -/
  triple : ∀ d σ, net.Open B d σ → net.point d σ ∉ C → 3 ≤ net.reach s.table (!d) σ →
    s.LeadsClear (!d) (net.move s.table (!d) (net.move s.table (!d) σ)) ∧
      ∀ z, s.LeadsTo (!d) (net.move s.table (!d) (net.move s.table (!d) σ)) z → ¬s.Beside C z
  /-- An entry whose input and output are both random does not join a chain of length two to another chain. -/
  inner : net.w = 2 → ∀ d σ, net.Open B d σ → net.point d σ ∉ C → 2 ≤ net.reach s.table (!d) σ →
    ¬net.Open s.table d (net.move B d σ)

variable [Fintype K] [Fintype X]

/-- The chains of length two or more that are hit by a random point of `B`. -/
def crossed : Finset (Bool × Vertex r K X) :=
  Finset.univ.filter fun p => net.Open B p.1 p.2 ∧ net.point p.1 p.2 ∉ C ∧ 2 ≤ net.reach s.table (!p.1) p.2

/-- Add the entries `B` in one move. -/
def add : State net where
  table := s.table ++ B
  links := s.links
  adapted := {σ | σ ∈ s.adapted ∨ ∀ d, net.Open B d σ}
  crossings := s.crossings + (s.crossed C B).card

@[simp] theorem add_table : (s.add C B).table = s.table ++ B := rfl
@[simp] theorem add_links : (s.add C B).links = s.links := rfl

/-- The shape of the entries that one move adds: a single entry at a chosen point, or `2 w` consecutive entries between two
chosen points, which complete the chain of a cipher query. -/
structure Batch : Prop where
  chosen : ∀ z ∈ C, z ∈ net.points B ∧ z ∉ net.points s.table
  rounds : (B.map (·.1.1)).Nodup
  closes : net.Valid (s.table ++ B) → ∀ σ, (∀ d, net.Open B d σ) → (s.add C B).Closed σ
  /-- Of four Feistel entries, the outer two are at chosen points. -/
  functions : net.w = 2 → ∃ j : ℕ, ∀ z ∈ net.points B,
    (z ∈ C → z.1.1 = j ∨ z.1.1 = j + 3) ∧ (z ∉ C → z.1.1 = j + 1 ∨ z.1.1 = j + 2)
  /-- An entry of a permutation has one chosen point and one random point. -/
  one_chosen : net.w = 1 → ∀ e ∈ net.both B, e.1 ∈ C ↔ (net.flip e).1 ∉ C
  /-- Of two such entries, the outer points are the chosen ones. -/
  outermost : net.w = 1 → ∀ z ∈ C, ∀ z' ∈ net.points B,
    before (net.sign z.2.1) z'.1 = before (net.sign z.2.1) z.1 ∨ before (net.sign z.2.1) z'.1 = before (net.sign z.2.1) z.1 + 1

/-- The two endpoints of the chain of a cipher query. -/
def gapEnds (c : Link r K X) : Finset (Point r Tag W) := Finset.univ.image fun d => net.point d (net.tip s.table d (c d))

/-- The entries that fill the gap of that chain: they follow the answers `ys` from one end and are adapted to the other. -/
def gapFill (c : Link r K X) (d : Bool) (ys : List W) : List (Entry r Tag W) :=
  net.fill d (net.tip s.table d (c d)) ys (net.tip s.table (!d) (c !d)).2.2

/-- At most `t` pairs lead to any word of any round from either side (Definition 21.2), and there have been few
coincidences. -/
structure Good (q t : ℕ) : Prop where
  leads : ∀ d i x, {μ | ∃ g, s.LeadsTo d μ (i, g, x)}.ncard ≤ t
  accidents : {z | s.Doubled z}.ncard + s.crossings ≤ q

end State

/-- The number of entries of each round is at most `2 q` for Feistel and `3 q` for Even–Mansour. -/
def Network.size (net : Network r K Tag W X) (q : ℕ) : ℕ := (4 - net.w) * q

end SixRounds.Birthday
