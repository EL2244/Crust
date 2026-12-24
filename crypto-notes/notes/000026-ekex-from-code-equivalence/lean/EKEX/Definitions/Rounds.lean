import EKEX.Definitions.Commitments

/-! # One round

In each round Alice sends a commitment and Bob answers it. The rate of the code rises because Bob adds coordinates and
Alice deletes others. Rounds are numbered here in the order of play, from 0 to `last`; the paper counts down, so its
`t` is `last - r`. -/

noncomputable section
namespace EKEX
open Complexity Matrix

/-- The sizes of the codes in a run (the paper's parameter sequence). -/
structure Schedule where
  /-- The number of permanently marked coordinates. -/
  marked : ℕ
  /-- The number of the last round. -/
  last : ℕ
  /-- The number of unmarked coordinates in each round. -/
  n : ℕ → ℕ
  /-- The dimension of the code minus that of its dual. While this is negative the code is self-orthogonal, and
  afterwards its dual is. -/
  excess : ℕ → ℤ

/-- What Alice does to the value of a run. In round `r` she either adds `value r` to Bob's last answer and relays it, or
commits afresh to `value r`. To relay in round 0 means to send a blank commitment. -/
structure AliceScript (p K : ℕ) where
  relays : ℕ → Bool
  value : ℕ → Fin K → ZMod p

/-- What Bob does to the value of a run. In round `r` he turns `v` into `turn r *ᵥ v + shift r`. -/
structure BobScript (p K : ℕ) where
  turn : ℕ → Matrix (Fin K) (Fin K) (ZMod p)
  shift : ℕ → Fin K → ZMod p

namespace Schedule
variable (S : Schedule) (r : ℕ)

/-- The coordinates of round `r`: marked and unmarked. -/
abbrev Coord : Type := Fin S.marked ⊕ Fin (S.n r)

def length : ℕ := S.marked + S.n r

/-- The dimension of the hull, which is the code or its dual, whichever is self-orthogonal. -/
def hullDim : ℕ := (S.length r - (S.excess r).natAbs) / 2

/-! Bob adds `added` coordinates and sets aside the first `setAside` unmarked ones. These are the temporarily marked
coordinates. The first `joined` of them will join the unmarked ones, the next `punctured` will be deleted singly, and the
rest in pairs. The paper calls these five numbers e, d, u, c and g. -/

def added : ℕ := (-S.excess r).toNat - (-S.excess (r + 1)).toNat
def setAside : ℕ := S.n r - S.n (r + 1)
def joined : ℕ := S.n (r + 1) - S.n r
def punctured : ℕ := (S.excess (r + 1)).toNat - (S.excess r).toNat
def pairs : ℕ := (S.added r + S.setAside r - S.joined r - S.punctured r) / 2

/-- The coordinates that Alice will delete. Bob merges each pair of entries `x, y` into the one entry `x + ι y`, which
is how he applies the isotropic reductions on her behalf: the codewords that survive are those of the form `(c, ι c)` on the pair.
Since `1 + ι² = 0`, the pair adds nothing to their dot products, and deleting it leaves the code self-orthogonal. -/
abbrev Deleted : Type := Fin (S.punctured r + S.pairs r)

variable (p : ℕ) [Modulus p]

/-- Bob's message. Each temporarily marked entry of the new opening is the dot product of the old opening with a vector,
and he sends these vectors. -/
structure Reply : Type where
  joined : Fin (S.joined r) → S.Coord r → ZMod p
  deleted : S.Deleted r → S.Coord r → ZMod p
  commitment : Commitment p (S.Deleted r ⊕ S.Coord (r + 1))

instance : Bits (S.Reply r p) := writtenAs fun m => (m.joined, m.deleted, m.commitment)

variable {p}

/-- The vector whose dot product with an opening is its `k`-th unmarked entry. -/
def unit (k : ℕ) : S.Coord r → ZMod p := Sum.elim 0 fun j => if j.val = k then 1 else 0

/-- The same for the `k`-th temporarily marked entry, after lengthening by the frame `b`. -/
def temporary (b : Fin (S.added r) → S.Coord r → ZMod p) (k : ℕ) : S.Coord r → ZMod p :=
  if h : k < S.added r then -b ⟨k, h⟩ else S.unit r (k - S.added r)

/-- The same for an entry that Alice will delete. -/
def deletedEntry (b : Fin (S.added r) → S.Coord r → ZMod p) (k : S.Deleted r) : S.Coord r → ZMod p :=
  if k < S.punctured r then S.temporary r b (S.joined r + k) else
    let i := S.joined r + S.punctured r + 2 * (k - S.punctured r)
    S.temporary r b i + (ι : ZMod p) • S.temporary r b (i + 1)

/-- The same for an entry that will be unmarked in the next round. -/
def keptEntry (b : Fin (S.added r) → S.Coord r → ZMod p) (j : Fin (S.n (r + 1))) : S.Coord r → ZMod p :=
  if j < S.joined r then S.temporary r b j else S.unit r (j - S.joined r + S.setAside r)

/-- Bob's answer to the commitment `B`. He lengthens it by a uniform frame, changes its value, and masks all coordinates
that are not marked, permanently or temporarily. -/
def reply (bob : BobScript p S.marked) (B : Commitment p (S.Coord r)) : Law (S.Reply r p) :=
  (randomFrame B.code (S.added r)).bind fun b =>
  (uniformOn fun g : Mask (S.n (r + 1)) => ∀ j : Fin _, j < S.joined r → g.1 j = j ∧ g.2 j = false).map fun g =>
    { joined := fun j => S.temporary r b j
      deleted := S.deletedEntry r b
      commitment := B.map fun z =>
        Sum.elim (fun k => S.deletedEntry r b k ⬝ᵥ z) <| g.apply <|
          Sum.elim (bob.turn r *ᵥ (z ∘ Sum.inl) + bob.shift r) fun j => S.keptEntry r b j ⬝ᵥ z }

/-- Alice relays Bob's answer `m` to a commitment that she made with the opening `z`. From `z` she computes the
temporarily marked entries. She deletes some, makes the others 1, adds `v` to the value, and masks. -/
def relay (v : Fin S.marked → ZMod p) (z : S.Coord r → ZMod p) (m : S.Reply r p) :
    Law (Commitment p (S.Coord (r + 1))) :=
  law fun g : Mask (S.n (r + 1)) =>
    (m.commitment.delete fun k => m.deleted k ⬝ᵥ z).map fun y =>
      g.apply (y + Sum.elim v fun j : Fin _ => if h : j < S.joined r then 1 - m.joined ⟨j, h⟩ ⬝ᵥ z else 0)

end Schedule
end EKEX
