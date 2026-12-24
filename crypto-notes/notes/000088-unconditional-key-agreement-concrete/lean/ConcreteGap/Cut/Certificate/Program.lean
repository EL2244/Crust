import ConcreteGap.Cut.Certificate.Grid

/-!
# The computation

The sign of an edge depends on the messages of the last two rounds, so we follow the joint law of the messages that a vertex
sends in two consecutive rounds. A table has a row for each positive fine value of the vertex and a column for each coarse
value of its parent. Its entries are blocks, with one slot for each pair of messages.

A round makes one row of the next table at a time. Two filters give what the vertex hears from one neighbor (`heard`), a squaring
gives the sum over two (`heardTwice`), and a route applies the rule (`sent`). Every step rounds down or leaves something out, and a
step whose guard fails returns zero. So badly chosen sizes can only make the result weaker.
-/

namespace ConcreteGap.Certificate

/-- One round of a rule, and the way in which its messages are stored. -/
structure Stage where
  /-- The offsets of the positive types, after a leading zero. The last entry holds for all higher types. -/
  offsets : List Nat
  /-- The message for each sum from 0 on. The last entry holds for all larger sums. -/
  messages : List Nat
  /-- A block has room for older messages, and sums of them, up to this size. -/
  half : Nat
  /-- We store only the pairs of messages that differ by at most this much. -/
  band : Nat
  /-- Of the sums of the pairs that this round receives, we use only those that differ by at most this much. -/
  sumBand : Nat
  /-- How far the offsets of this round may differ from those of the round before. -/
  drift : Nat
  /-- The distance, in slots, between the two blocks of a woven pair (see `State.comb`). -/
  gap : Nat

namespace Stage
variable (s prev : Stage)

/-- Before the first round, all messages are zero. -/
def silent : Stage := ⟨[], [], 0, 0, 0, 0, 1⟩

/-- The largest message. -/
def top : Nat := s.messages.getLastD 0

/-- The largest offset. -/
def topOffset : Nat := s.offsets.getLastD 0

/-- The offset of a type. Opposite types have opposite offsets. -/
def offset (τ : Int) : Int :=
  Int.subNatNat (nth s.topOffset s.offsets (τ + 1).toNat) (nth s.topOffset s.offsets (-τ).toNat)

/-- The message for a sum, as an odd function. -/
def send (x : Int) : Int := Int.subNatNat (nth s.top s.messages x.toNat) (nth s.top s.messages (-x).toNat)

/-! A pair of messages is coded as one integer. The code is linear, so the children's codes can simply be added. -/

def stride : Nat := 2 * s.half + 1
def code (newer older : Int) : Int := s.stride * (newer - older) + older
def difference (n : Int) : Int := (n + s.half) / s.stride
def older (n : Int) : Int := n - s.stride * s.difference n
def newer (n : Int) : Int := s.difference n + s.older n

/-- A block has the slots of the codes from `-radius` to `radius`. -/
def radius : Nat := s.stride * s.band + s.half

/-! This round and the one before it act on the codes together, like a single round. -/

def pairOffset (τ : Int) : Int := prev.code (s.offset τ) (prev.offset τ)
def pairSend (n : Int) : Int := s.code (s.send (prev.newer n)) (prev.send (prev.older n))
def pairTop : Int := s.code s.top prev.top

/-- The slot to which `pairSend` takes the slot `i` of a block of radius `C`. It is a sum of one term for each of the two
messages, which the kernel works out only once. -/
def sendSlot (C i : Nat) : Int :=
  let x := Nat.add i (2 * prev.half * C + prev.half)
  withNumeral (Nat.mod x prev.stride) fun older => withNumeral (Nat.add (Nat.div x prev.stride) older) fun newer =>
    Int.add (s.stride * s.send (newer - C - prev.half)) ((1 - s.stride) * prev.send (older - prev.half) + s.radius)

/-- The radius of a block of sums of two codes. -/
def sumRadius : Nat := min (prev.stride * s.sumBand + prev.half) (2 * prev.radius)

/-- The radius of a block of offsets. -/
def offsetRadius : Nat := prev.stride * s.drift + prev.topOffset

/-- The largest size of an offset plus three older messages. -/
def maxTotal : Nat := 3 * s.half + s.topOffset

end Stage

/-- What is known after a round. -/
structure State where
  stage : Stage
  /-- The code that a pinned vertex sends. -/
  pinnedCode : Int
  /-- The weights of the pinned neighbors. -/
  pinned : Table
  /-- The law of the codes that the other vertices send. -/
  table : Table
  /-- The mask of the slots that a single message can reach. These are less than half, since a block has room for sums. So
  the blocks for the coarse values `k` and `-k` are *woven* into one, and go through the filters together. -/
  comb : Nat
  /-- A route that negates the codes. -/
  mirror : Table
  /-- How many coarse points a neighbor is followed on each side of its mean. Losses in early rounds multiply, so these
  need more. -/
  reach : Nat

/-- The mean coarse value of a neighbor, roughly, for a vertex at the fine point `j`. -/
def middle (j : Nat) : Nat := (2 * j + 2) / 3

/-- The lowest coarse value of a neighbor that we follow. -/
def State.lowest (S : State) (j : Nat) : Int := middle j - S.reach

/-- The number of coarse values that we follow. -/
def State.span (S : State) : Nat := 2 * S.reach + 1

namespace Weights
variable (G : Weights) (S : State)

/-- What the vertices at the fine points `j` and `-1 - j` hear from an unpinned neighbor with a positive value, woven together
and not yet rounded. The entry `c` is for the coarse value `c - margin`. -/
def filtered (j : Nat) : List Nat :=
  let slots := 2 * S.stage.radius + 1 + S.stage.gap
  let taps := nth [] G.storedToFine j
  let near (row : List Nat) := drop (G.unpair slots (length taps / 2 + 1) (drop row (G.firstColumn j / 2))) (G.firstColumn j % 2)
  let fine := G.roundAll G.tapScale slots (map (fun row => dot taps (near row)) S.table)
  tabulate (G.margin + G.columns + 1) fun c => dot (nth [] G.storedToCoarse c) (drop fine (G.firstRow c))

/-- What a vertex at the fine point `row - rows` hears from any neighbor with a positive value, if its part of `woven` begins
at the slot `start`. -/
def heardFromAbove (woven : List Nat) (row start count : Nat) : List Nat :=
  match S.pinnedCode + S.stage.radius with
  | .negSucc _ => []
  | .ofNat place => G.roundAll G.tapScale (2 * S.stage.radius + 1) <| tabulate count fun c =>
    Nat.add (Nat.land (Nat.shiftRight (nth 0 woven c) (G.width * start)) S.comb)
      (Nat.shiftLeft (nth 0 (nth [] S.pinned row) c) (G.width * place))

/-- What a vertex at the fine point `j` hears from a neighbor. The block `t` is for the coarse value `lowest + t`. A neighbor
with a negative value is the mirror image of one with a positive value, heard at `-1 - j`. -/
def heard (j : Nat) : List Nat :=
  let slots := 2 * S.stage.radius + 1
  let woven := G.filtered S j
  let count := G.margin + S.reach + 1
  let above := G.heardFromAbove S woven (G.rows + j) 0 (count + middle j)
  let below := G.followAll S.mirror slots (G.heardFromAbove S woven (G.rows - 1 - j) S.stage.gap (count - middle j))
  bif Nat.ble G.rows j then [] else G.roundAll 0 slots <| tabulate S.span fun t =>
    Nat.add (nth 0 (0 :: above) (Nat.sub (Nat.add (G.margin + middle j + 1) t) S.reach))
      (nth 0 (0 :: below) (Nat.sub (count - middle j) t))

/-- The sums of the codes of two neighbors, in blocks of radius `K`. The block `column` is for a third neighbor with the coarse
value `column - columns`. All of them come from one squaring. Consecutive blocks of the square overlap, but only in parts that
are not used. -/
def heardTwice (K i : Nat) : List Nat :=
  let C := S.stage.radius
  let period := G.width * (2 * C + K + 1)
  let all := join period S.span (nth 0 (G.heard S i))
  let sums := split period ((bif G.isModest all then Nat.pow all 2 else 0) >>> (G.width * (2 * C - K)))
  G.roundAll G.scale (2 * K + 1) <| tabulate (2 * G.columns + 1) fun column =>
    bif Nat.ble (G.columns + middle i - S.reach) column then
      nth 0 (0 :: sums) (Nat.sub (2 * i + 2 + G.columns + 2 * S.reach - 2 * middle i) column)
    else 0

/-- **One round,** at the fine point `i`: add the children's codes, add the offset of the type, and apply the rule. -/
def sent (s : Stage) (route : Table) (i : Nat) : List Nat :=
  let K := s.sumRadius S.stage
  let A := s.offsetRadius S.stage
  let offsets := G.types i fun τ => s.pairOffset S.stage τ + A
  G.followAll route (2 * s.radius + 1) <|
    G.roundAll G.tapScale (2 * (K + A) + 1) (map (Nat.mul · offsets) (G.heardTwice S K i))

/-- The row `i` of the next table. Each of its numbers holds four blocks. -/
def nextRow (s : Stage) (route : Table) (comb i : Nat) : List Nat :=
  let blocks := map (Nat.land · comb) (G.sent S s route i)
  G.pairUp ((G.margin + G.columns) / 2 + 1) <| tabulate (G.margin + G.columns + 1) fun c =>
    Nat.add (nth 0 blocks (Nat.add (G.columns - G.margin) c))
      (Nat.shiftLeft (nth 0 blocks (Nat.sub (G.columns + G.margin) c)) (G.width * s.gap))

/-- The two routes of a round do what they should, and the blocks of a woven pair do not meet. -/
def routesWork (s prev : Stage) (route mirror : Table) (comb : Nat) : Bool :=
  G.implements route (2 * s.radius + 1) (s.sendSlot prev (s.sumRadius prev + s.offsetRadius prev)) &&
    G.implements mirror (2 * s.radius + 1) (Int.subNatNat (2 * s.radius)) &&
    G.isMask (2 ^ G.width - 1) comb && Nat.beq (comb &&& comb <<< (G.width * s.gap)) 0

/-! ## The last step

In the last round a vertex votes the plain sum. Let `T` be the offset of the center plus the three older messages that it
receives. An edge is positive if `T` plus the difference of the pair on that edge is positive. So for each `T`, one squaring
gives the weight with which two edges agree. -/

/-- For each difference, half the law of a neighbor's coarse value and older message, in one number. -/
def byDifference (i : Nat) : List Nat :=
  let s := S.stage
  let pieces := map (split (G.width * s.stride)) (G.roundAll 1 (2 * s.radius + 1) (G.heard S i))
  tabulate (2 * s.band + 1) fun d => join (G.width * (2 * s.maxTotal + 1)) S.span fun t => nth 0 (nth [] pieces t) d

/-- `x² + y²`, given `x`, the mean of `x` and `y`, and the square of the mean. -/
def sumOfSquares (mean square x : Nat) : Nat :=
  let distance := bif Nat.ble mean x then x - mean else mean - x
  2 * (square + bif Nat.beq distance mean then square else Nat.pow distance 2)

/-- **The weight with which two edges agree,** at an unpinned vertex at the fine point `i`. -/
def agreement (i : Nat) : Nat :=
  let s := S.stage
  let period := 2 * s.maxTotal + 1
  let slots := period * (2 * S.span + 1)
  let atLeast := tailSums (G.byDifference S i)
  let all := nth 0 atLeast 0
  let square := Nat.pow all 2
  let agreeing := G.round 0 slots <| horner G.width <| G.roundAll G.scale slots <| tabulate period fun t =>
    sumOfSquares all square (nth 0 atLeast (t + s.band + 1 - s.maxTotal) + nth 0 atLeast (t + s.band - s.maxTotal))
  let third := G.round G.tapScale slots (all * G.types i fun τ => s.offset τ + s.topOffset)
  let place := period * (2 * i + 1 - 3 * S.lowest i) + 2 * s.maxTotal
  bif 0 ≤ place && Nat.ble (4 * s.band + 2 + period) (2 ^ G.room) && Nat.beq (G.round 0 slots (2 * all)) (2 * all) &&
    G.isModest (2 * all) && G.isModest third
  then (agreeing * third) >>> (G.width * place.toNat) % 2 ^ G.width else 0

end Weights
end ConcreteGap.Certificate
