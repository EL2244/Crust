import ConcreteGap.Definitions

/-!
# How the parties find common symbols

The rows of the public string stand in a grid. A row is given by its *column* and its *tile*, and there are as many tiles
as positions. Within a tile, each party deals its rows into *classes* through a tree of switches with secret settings. A
class of depth `e` receives one row from each run of `2 ^ e` columns, and the rows that it receives from one run, one for each
tile, form a *bucket*. In a bucket Bob uses every position once, in a secret order. Alice gives each tile a secret label,
and has one position for each label.

A stage has a class and a label, and visits every bucket of its class. Alice names her position for the label, and Bob
the tile in which he used it. Alice tells the label of that tile. If it is the right one, they compare the switches on
their routes, from the bucket down to the row, until they find a difference. If they find none, they hold the same symbol.

No secret is disclosed twice. Where an answer would follow from earlier ones, the party sends spare coins instead, and
the visit fails. This conversation does not involve the public string or the seeds.

This is the protocol of the paper's Section 8 with units of one row. A tile here is the paper's index `x`, taken across all
groups, and a switch is spent as soon as a visit reaches it.
-/

namespace ConcreteGap
open Complexity

/-- A position in a codeword, or a tile. -/
abbrev Point (a : ℕ) : Type := Fin a → F2

/-- The affine hull of a point `w` and an affine space over `F₂`. Both spaces are lists, perhaps with repetitions. -/
def joinHull {V : Type} [Add V] (H : List V) (w : V) : List V :=
  match H with
  | [] => [w]
  | h :: _ => H ++ H.map (· + h + w)

/-- A switch is named by the decisions that lead to it, the last one first, by its run of columns and by its tile. After
the decisions `y`, a run has `2 ^ (y.length + 1)` columns. -/
abbrev Switch (a : ℕ) : Type := (List F2 × ℕ) × Point a

/-- What the parties choose before they talk. Buckets are named by their class and their number, and visits by their stage
and the number of their bucket. -/
structure Secrets (a : ℕ) where
  /-- Alice's position for a visit. -/
  position : ℕ → ℕ → Point a
  /-- For a bucket, the bits of the label that Alice gives to a tile. -/
  label : List F2 → ℕ → Point a → ℕ → F2
  /-- For a bucket, the tile in which Bob uses each position. -/
  order : List F2 → ℕ → Point a ≃ Point a
  /-- The settings of the switches. -/
  setting : Party → Switch a → F2
  /-- For a visit, spare coins to send instead of a tile, a label or a setting. -/
  spareTile : ℕ → ℕ → Point a
  spareLabel : ℕ → ℕ → ℕ → F2
  spareTurn : Party → ℕ → ℕ → ℕ → F2

/-- The run of columns that lies `n` switches below the bucket `β` of the class `y`, on the route of `X` in the tile `x`. For
`n = y.length` it is the column of the row that `X` delivers there. -/
def Secrets.route {a : ℕ} (s : Secrets a) (X : Party) (x : Point a) (y : List F2) (β : ℕ) : (n : ℕ) → ℕ
  | 0 => β
  | n + 1 => 2 * s.route X x y β n + (s.setting X ((y.drop (n + 1), s.route X x y β n), x) + y.getD n 0).val

/-- The bits said in one visit, in the order in which they are sent. -/
abbrev Talk : Type := ℕ → F2

/-- What is said in each stage about each bucket. -/
abbrev Conversation : Type := ℕ → ℕ → Talk

/-- The grid and the stages. Positions and tiles have `a` bits, and there are `K` stages. -/
structure Layout where
  (a columns K : ℕ)
  /-- The class of a stage, as the list of the decisions that lead to it, the last one first. -/
  word : ℕ → List F2
  /-- The label of a stage. -/
  label : ℕ → List F2

namespace Layout
variable (L : Layout)

/-- The number of switches between a row and a bucket of stage `j`. -/
def depth (j : ℕ) : ℕ := (L.word j).length

/-- The number of buckets that stage `j` visits. -/
def buckets (j : ℕ) : ℕ := L.columns / 2 ^ L.depth j

/-- The classes are leaves of one tree of switches, and the labels within a class exclude one another. -/
structure Valid : Prop where
  depth_pos : ∀ j < L.K, 0 < L.depth j
  dvd_columns : ∀ j < L.K, 2 ^ L.depth j ∣ L.columns
  label_short : ∀ j < L.K, (L.label j).length ≤ 2
  leaves : ∀ j < L.K, ∀ k < L.K, L.word j <:+ L.word k → L.word j = L.word k
  labels_differ : ∀ j < L.K, ∀ k < j, L.word k = L.word j →
    ∃ l < (L.label j).length, l < (L.label k).length ∧ (L.label j).getD l 0 ≠ (L.label k).getD l 0

/-! ## One visit -/

/-- The number of bits said in a visit of stage `j`. -/
def talkLength (j : ℕ) : ℕ := 2 * L.a + (L.label j).length + 2 * L.depth j

/-- The position that Alice names. -/
def position (v : Talk) : Point L.a := fun i => v i

/-- The tile that Bob names. -/
def tile (v : Talk) : Point L.a := fun i => v (L.a + i)

/-- The bits of the label that Alice reports. -/
def reported (v : Talk) (l : ℕ) : F2 := v (2 * L.a + l)

/-- The half to which the party `X` says that its route turns, at the `n`-th switch below the bucket. -/
def turn (j : ℕ) (v : Talk) (X : Party) (n : ℕ) : F2 := v (2 * L.a + (L.label j).length + 2 * n + X.toNat)

/-- The run of columns that is reached from the bucket `β` after `n` turns. -/
def descend (j β : ℕ) (v : Talk) : ℕ → ℕ
  | 0 => β
  | n + 1 => 2 * descend j β v n + (L.turn j v alice n).val

/-- The switch that is reached after `n` turns. -/
def switchAt (j β : ℕ) (v : Talk) (n : ℕ) : Switch L.a := (((L.word j).drop (n + 1), L.descend j β v n), L.tile v)

/-- The column that is reached at the end. With the tile, it gives the *addressed row*. -/
def column (j β : ℕ) (v : Talk) : ℕ := L.descend j β v (L.depth j)

/-- The bits `b` begin with the label of stage `j`. -/
def HasLabel (j : ℕ) (b : ℕ → F2) : Prop := ∀ l < (L.label j).length, b l = (L.label j).getD l 0

/-- The visit gets as far as its `n`-th switch: the label is right, and the earlier turns agree. -/
def Reaches (j : ℕ) (v : Talk) (n : ℕ) : Prop :=
  L.HasLabel j (L.reported v) ∧ ∀ i < n, L.turn j v alice i = L.turn j v bob i

/-! ## What earlier stages have used up -/

variable (c : Conversation)

/-- Neither the position nor the tile of the pair `w` occurs in the list `H`. -/
def IsNew {a : ℕ} (H : List (Point a × Point a)) (w : Point a × Point a) : Prop := ∀ h ∈ H, h.1 ≠ w.1 ∧ h.2 ≠ w.2

instance {a : ℕ} (H : List (Point a × Point a)) (w) : Decidable (IsNew H w) := by unfold IsNew; infer_instance

/-- The pairs of a position and a tile that are known to belong to Bob's order in a bucket, before stage `j`. The order is
an affine map, so these form an affine space. -/
def known (y : List F2) (β : ℕ) : (j : ℕ) → List (Point L.a × Point L.a)
  | 0 => []
  | j + 1 =>
    if L.word j = y ∧ IsNew (known y β j) (L.position (c j β), L.tile (c j β))
    then joinHull (known y β j) (L.position (c j β), L.tile (c j β)) else known y β j

/-- The visit `v` names a new position and a new tile. -/
def Regular (j β : ℕ) (v : Talk) : Prop := IsNew (L.known c (L.word j) β j) (L.position v, L.tile v)

/-- A stage before `j` has reached the switch `s`. -/
def Spent (j : ℕ) (s : Switch L.a) : Prop :=
  ∃ k < j, ∃ β < L.buckets k, ∃ n < L.depth k, L.Reaches k (c k β) n ∧ L.switchAt k β (c k β) n = s

/-- The visit `v` reaches its `n`-th switch, and no switch so far is spent. Only then do the parties tell the truth. -/
def Discloses (j β : ℕ) (v : Talk) (n : ℕ) : Prop := L.Reaches j v n ∧ ∀ i ≤ n, ¬L.Spent c j (L.switchAt j β v i)

/-- The visit `v` finds a common symbol. -/
def Successful (j β : ℕ) (v : Talk) : Prop :=
  L.Regular c j β v ∧ L.Reaches j v (L.depth j) ∧ ∀ i < L.depth j, ¬L.Spent c j (L.switchAt j β v i)

/-! ## The rules -/

open Classical in
/-- In the visit `v` to the bucket `β` in stage `j`, parties with the secrets `s` say what they should. -/
structure Follows (s : Secrets L.a) (j β : ℕ) (v : Talk) : Prop where
  /-- Alice names her position for this stage. -/
  position : L.position v = s.position j β
  /-- Bob names the tile in which he used it. If the position or his spare tile is known, he names the spare tile instead,
  so that his answer is uniform. -/
  tile : L.tile v = if IsNew (L.known c (L.word j) β j) (L.position v, s.spareTile j β)
    then s.order (L.word j) β (L.position v) else s.spareTile j β
  /-- Alice tells the label of the tile, if the visit is regular. -/
  label : ∀ l < (L.label j).length,
    L.reported v l = if L.Regular c j β v then s.label (L.word j) β (L.tile v) l else s.spareLabel j β l
  /-- Each party tells the turns of its route, until they differ or meet a spent switch. -/
  turn : ∀ X, ∀ n < L.depth j, L.turn j v X n =
    if L.Discloses c j β v n then s.setting X (L.switchAt j β v n) + (L.word j).getD n 0 else s.spareTurn X j β n

/-- `c` is the conversation of parties with the secrets `s`. -/
def IsConversationOf (s : Secrets L.a) : Prop := ∀ j < L.K, ∀ β < L.buckets j, L.Follows c s j β (c j β)

open Classical in
/-- The position at which `X` reads the row that it delivers to the tile `x` of a bucket. It is fixed before the pass. -/
noncomputable def readsAt (s : Secrets L.a) (X : Party) (y : List F2) (β : ℕ) (x : Point L.a) : Point L.a :=
  if X = alice then ∑ j ∈ Finset.range L.K, if L.word j = y ∧ L.HasLabel j (s.label y β x) then s.position j β else 0
  else (s.order y β).symm x

end Layout
end ConcreteGap
