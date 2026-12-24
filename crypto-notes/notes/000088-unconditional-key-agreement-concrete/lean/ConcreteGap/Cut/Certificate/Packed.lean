import ConcreteGap.Cut.Certificate.Loops

/-!
# Many numbers in one

The kernel is slow at steps and fast at long numbers. So a vector of probabilities is kept in one number, a *block*, with one
*slot* for each entry. As long as no slot overflows, adding two blocks adds the vectors, and multiplying them convolves the
vectors. Masks and shifts round all the entries at once, or move them to other slots.
-/

namespace ConcreteGap.Certificate

/-- The sizes of the fixed-point numbers. -/
structure Format where
  /-- An entry of a block is in units of `2 ^ -scale`. -/
  scale : Nat
  /-- The coefficients by which blocks are multiplied are in units of `2 ^ -tapScale`. -/
  tapScale : Nat
  /-- After rounding, an entry has this many bits. -/
  bits : Nat
  /-- The entries of a multiplier add up to at most `2 ^ room`. -/
  room : Nat

namespace Format
variable (F : Format)

/-- The number of bits in a slot, enough for the sum of two products. -/
def width : Nat := F.bits + F.room + 1

/-- The block with a one in each of `n` slots. -/
def ones (n : Nat) : Nat := (1 <<< (F.width * n) - 1) / (1 <<< F.width - 1)

/-- Divides all entries of some blocks by `2 ^ shift`, rounding down, and keeps the first `n` slots. -/
def roundAll (shift n : Nat) (blocks : List Nat) : List Nat :=
  let mask := (2 ^ F.bits - 1) * F.ones n
  map (fun x => Nat.land (bif Nat.beq shift 0 then x else Nat.shiftRight x shift) mask) blocks

/-- The same for one block. -/
def round (shift n x : Nat) : Nat := nth 0 (F.roundAll shift n [x]) 0

/-- The coefficients, if they are small enough that no slot can overflow. -/
def safe (taps : List Nat) : List Nat := bif Nat.ble (total taps) (2 ^ F.room) then taps else []

/-- The entries of `x`, which are rounded, add up to at most `2 ^ room`. The sum is found by casting out nines. -/
def isModest (x : Nat) : Bool :=
  Nat.beq (x >>> (F.width * min (2 ^ F.room) 10000000)) 0 && Nat.ble (x % (2 ^ F.width - 1)) (2 ^ F.room)

/-! ## Two blocks in one

Rounded entries fill less than half of a slot. So while nothing is multiplied, a second block can ride in the upper half. -/

/-- Where the upper half of a slot begins. One bit is left free for a carry. -/
def lane : Nat := F.bits + 1

/-- Puts the first `2 * count` blocks together in pairs. -/
def pairUp (count : Nat) (blocks : List Nat) : List Nat := tabulate count fun p =>
  Nat.add (nth 0 blocks (Nat.mul 2 p)) (Nat.shiftLeft (nth 0 blocks (Nat.add (Nat.mul 2 p) 1)) F.lane)

/-- Takes the first `count` pairs apart, into rounded blocks of `n` slots. -/
def unpair (n count : Nat) : List Nat → List Nat :=
  let mask := (2 ^ F.bits - 1) * F.ones n
  Nat.rec (fun _ => []) (fun _ rest pairs => List.casesOn pairs [] fun x xs =>
    Nat.land x mask :: Nat.land (Nat.shiftRight x F.lane) mask :: rest xs) count

/-! ## Moving the entries

A *move* is a list `[up, down, u, d]`. The slots under the mask `up` go up by `u` places, those under `down` go down by `d`,
and the rest are dropped. Entries that meet are added. A *route* is a list of moves. It is found outside the kernel, and
checked by numbering the slots at its end and carrying the numbers back to its start. -/

/-- Applies one move. -/
def move (m : List Nat) (x : Nat) : Nat :=
  let up := Nat.land x (nth 0 m 0)
  let down := Nat.land x (nth 0 m 1)
  Nat.add (bif Nat.beq (nth 0 m 2) 0 then up else Nat.shiftLeft up (F.width * nth 0 m 2))
    (bif Nat.beq (nth 0 m 3) 0 then down else Nat.shiftRight down (F.width * nth 0 m 3))

/-- Applies the moves of a route in order. -/
def moves (route : Table) : Nat → Nat := List.rec id (fun m _ later x => later (F.move m x)) route

/-- Sends the entries of some blocks along a route, two blocks at a time, and keeps the first `n` slots. -/
def followAll (route : Table) (n : Nat) (blocks : List Nat) : List Nat :=
  let count := (length blocks + 1) / 2
  F.unpair n count (map (fun x => bif Nat.beq x 0 then 0 else F.moves route x) (F.pairUp count blocks))

/-- Gives each slot the label of the slot at which its entry will end. -/
def carryBack (labels : Nat) (route : Table) : Nat :=
  List.rec labels (fun m _ y =>
    (y >>> (F.width * nth 0 m 2) &&& nth 0 m 0) ||| (y <<< (F.width * nth 0 m 3) &&& nth 0 m 1)) route

/-- Each slot of the mask is either `pattern` or zero. -/
def isMask (pattern mask : Nat) : Bool := Nat.beq mask (pattern * (mask &&& F.ones (2 ^ 16)))

/-- The bits of a slot that the entries of a pair of blocks occupy. -/
def bothLanes : Nat := (2 ^ F.bits - 1) + (2 ^ F.bits - 1) <<< F.lane

/-- The route takes the entry in the slot `i` to the slot `goal i`, or else out of the first `n` slots. -/
def implements (route : Table) (n : Nat) (goal : Nat → Int) : Bool :=
  route.all (fun m => F.isMask F.bothLanes (nth 0 m 0) && F.isMask F.bothLanes (nth 0 m 1) &&
      Nat.beq (nth 0 m 0 &&& nth 0 m 1) 0) &&
    Nat.blt n (min (2 ^ F.bits) (2 ^ 16)) &&
    allFields F.width (fun i label => Int.casesOn (goal i) (fun slot => Nat.beq (Nat.succ slot) label) fun _ => false) 16 0
      (F.carryBack (join F.width n Nat.succ) route)

end Format
end ConcreteGap.Certificate
