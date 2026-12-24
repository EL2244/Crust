import ConstantNoise.Definitions.Code
import ConstantNoise.Definitions.TreeFile

/-!
# The compression

The sender chooses the noise E so that Z + E lies in a public random coset of a linear code, and sends only the
coordinates in that coset.
-/

noncomputable section
namespace ConstantNoise
variable {α : Type} {a b l : ℕ}

/-! ## Streams of pieces -/

/-- A read of `l` bits consumes whole pieces of 512 bits. -/
def wholePieces (l : ℕ) : ℕ := 512 * ((l + 511) / 512)

/-- Eight hash blocks of `r` eight-byte words give the next `r` pieces. Piece `i` consists of word `i` of each of these
blocks in turn. -/
def pieceStream (r : ℕ) {count : ℕ} (blocks : Fin count → Str l) : Tape := fun p =>
  let block := 8 * (p / 512 / r) + p / 64 % 8
  if h : block < count then tape (blocks ⟨block, h⟩) (64 * (p / 512 % r) + p % 64) else 0

/-- The hash blocks for the sequence β, and those for the offsets. -/
abbrev PublicString : Type := (Fin 1040 → Str 1344) × (Fin 25816 → Str 1344)

/-- The hash blocks for the coins. -/
abbrev Coins : Type := Fin 12463056 → Str 1088

/-! ## The format -/

/-- A node at depth 14 - `d`: a plain leaf, a coded leaf of slope `μ`, or an inner node. -/
inductive Tree : (d : ℕ) → Type
  | plain {d} : Tree d
  | coded {d} (μ : ℕ) : Tree d
  | inner {d} (left right : Tree d) : Tree (d + 1)

/-- Read nodes in preorder: 0 for an inner node, 1 for a plain leaf, 2 + μ for a coded leaf. -/
def Tree.parse : (d : ℕ) → List ℕ → Tree d × List ℕ
  | d + 1, 0 :: file =>
    let (left, file) := parse d file
    let (right, file) := parse d file
    (inner left right, file)
  | _, (μ + 2) :: file => (coded μ, file)
  | _, file => (plain, file.tail)

@[irreducible] def tree : Tree 14 := (Tree.parse 14 treeFile).1

/-- The number of positions of a node. The root has 5440 · 2^14 = 64 (n + L). -/
def positions : (d : ℕ) → ℕ
  | 0 => 5440
  | d + 1 => positions d + positions d

/-- The first column of the window of row `i`. -/
def windowStart (μ i : ℕ) : ℕ := 8 * (μ * (i / 16) / 2 ^ 19)

/-- The number g of columns of the band matrix of a leaf with `l` positions. -/
def bandColumns (μ l : ℕ) : ℕ := windowStart μ (l - 1) + 192

def bandMatrix (β : Tape) (μ l : ℕ) : Fin l → Str (bandColumns μ l) := fun i c =>
  if windowStart μ i ≤ c ∧ c < windowStart μ i + 192 then β (i + c) else 0

/-- The total length of the parts of the leaves. -/
def Tree.partsLength : {d : ℕ} → Tree d → ℕ
  | d, plain => positions d
  | d, coded μ => bandColumns μ (positions d)
  | _, inner left right => left.partsLength + right.partsLength

/-- How much of their stream the offsets of the coded leaves consume. -/
def Tree.offsetsLength : {d : ℕ} → Tree d → ℕ
  | _, plain => 0
  | d, coded _ => wholePieces (positions d)
  | _, inner left right => left.offsetsLength + right.offsetsLength

abbrev Compressed : Type := Str tree.partsLength

def front (x : Fin (a + b) → α) : Fin a → α := fun i => x (i.castAdd b)

def back (x : Fin (a + b) → α) : Fin b → α := fun i => x (i.natAdd a)

/-- The word of an inner node whose children have the words `u` and `u'`. -/
def merge (u u' : Str l) : Str (l + l) := Fin.append (u + u') u'

/-- The word at a node, given the stream `o` of the offsets and the parts `y`. The part of a coded leaf is a vector z,
last bit first, and stands for the offset plus G z. -/
def Tree.expand (β : Tape) : {d : ℕ} → (node : Tree d) → (o : Tape) → (y : Str node.partsLength) → Str (positions d)
  | _, plain, _, y => y
  | d, coded μ, o, y => fun i => o i + bandMatrix β μ (positions d) i ⬝ᵥ fun c => y c.rev
  | _, inner left right, o, y => merge (left.expand β o (front y)) (right.expand β (o.drop left.offsetsLength) (back y))

/-- **Expand** -/
def expand (ω : PublicString) (y : Compressed) : Body := reread (tree.expand (pieceStream 21 ω.1) (pieceStream 21 ω.2) y)

/-- **Sim** draws a public string and a compressed string uniformly among those that expand to `Y`. -/
def sim (Y : Body) : Law (PublicString × Compressed) := (unif _).cond fun p => expand p.1 p.2 = Y

/-! ## Coins and digits -/

/-- The unread coins, the 32 registers, and the number of draws since they were filled. -/
structure CoinState where
  unread : Tape
  registers : Fin 32 → ℕ
  draws : ℕ

namespace CoinState

def skip (s : CoinState) (l : ℕ) : CoinState := { s with unread := s.unread.drop (wholePieces l) }

/-- Byte `i` of the unread coins, modulo `2 ^ bits`. -/
def byte (s : CoinState) (bits i : ℕ) : ℕ := num ((s.unread.drop (8 * i)).take bits)

/-- After 16 draws the registers are filled from 26 pieces. -/
def refill (s : CoinState) : CoinState :=
  if s.draws = 16 then
    ⟨s.unread.drop (26 * 512), fun r => num fun j : Fin 416 => s.unread (512 * (j / 16) + 16 * r + j % 16), 0⟩
  else s

/-- `count` draws of 32 digits each, below the bounds `b 0`, `b 1`, … -/
def digits : (count : ℕ) → (b : ℕ → ℕ) → CoinState → (ℕ → ℕ) × CoinState
  | 0, _, s => (0, s)
  | count + 1, b, s =>
    let s := s.refill
    let product (r : Fin 32) := b r * (s.registers r / 2 ^ (16 * s.draws) * 2 ^ (16 * s.draws))
    let later := digits count (fun i => b (32 + i)) ⟨s.unread, fun r => product r % 2 ^ 416, s.draws + 1⟩
    (fun i => if h : i < 32 then product ⟨i, h⟩ / 2 ^ 416 else later.1 (i - 32), later.2)

end CoinState

/-! ## The algorithm -/

/-- The random rounding R(x, b, digit) of x / b. -/
def roundWith (x : ℤ) (b digit : ℕ) : ℤ := x.sign * ((x.natAbs + digit) / b : ℕ)

section ForcedRows
variable {g : ℕ} (G : Fin l → Str g) (forced : Finset (Fin l))

/-- The rows of `G` at the forced positions are linearly dependent. -/
def Dependent : Prop := ¬ LinearIndepOn F2 G forced

/-- The column `p` contains the first 1 of some sum of these rows. -/
def IsPivot (p : Fin g) : Prop := ∃ rows ⊆ forced, syndrome rows G p = 1 ∧ ∀ c < p, syndrome rows G c = 0

/-- The vector z with (G z)ᵢ = `side i` at the forced positions that equals `free` outside the pivots. It exists and is
unique unless the rows are dependent. -/
def solveForced (side : Str l) (free : Str g) : Str g :=
  Classical.epsilon fun z => (∀ i ∈ forced, G i ⬝ᵥ z = side i) ∧ ∀ c, ¬ IsPivot G forced c → z c = free c

end ForcedRows

open Classical in
/-- A visit of a node, with the word `Z` of the input at this node and the scaled biases `t`, where t stands for the
bias t / 64. It gives the parts that are written, the returned word and the remaining coins, or `none` if it aborts. -/
def Tree.visit (β : Tape) : {d : ℕ} → (node : Tree d) → (o : Tape) → (Z : Str (positions d)) →
    (t : Fin (positions d) → ℤ) → CoinState → Option (Str node.partsLength × Str (positions d) × CoinState)
  | d, plain, _, Z, t, s =>
    let e : Str (positions d) := fun i => if s.byte 7 i < 64 - t i then 1 else 0
    some ((Z + e : Str (positions d)), e, s.skip (8 * positions d))
  | d, coded μ, o, Z, t, s =>
    let G := bandMatrix β μ (positions d)
    let forced := Finset.univ.filter fun i : Fin (positions d) => s.byte 6 i < (t i).natAbs
    let s := s.skip (8 * positions d)
    let z := solveForced G forced (fun i => Z i + o i + if t i < 0 then 1 else 0) fun c => s.unread c.rev
    if Dependent G forced then none
    else some (fun c => z (Fin.rev c), fun i => Z i + o i + G i ⬝ᵥ z, s.skip (bandColumns μ (positions d)))
  | d + 1, inner left right, o, Z, t, s =>
    let biases i := roundWith (front t i * back t i) 64 (s.byte 6 i)
    (left.visit β o (front Z + back Z) biases (s.skip (8 * positions d))).bind fun (y, u, s) =>
      let v i := if u i = 0 then front t i else -front t i
      let b i := (4096 + v i * back t i).toNat
      let (digit, s) := s.digits (positions d / 32) fun i => if h : i < positions d then b ⟨i, h⟩ else 1
      let biases i := roundWith (4096 * (v i + back t i)) (b i) (digit i)
      (right.visit β (o.drop left.offsetsLength) (back Z) biases s).map fun (y', u', s) => (Fin.append y y', merge u u', s)

/-- **Compress** visits the root with all scaled biases 56, since a noise bit has the bias 56 / 64. -/
def compress (ω : PublicString) (coins : Coins) (Z : Body) : Option Compressed :=
  (tree.visit (pieceStream 21 ω.1) (pieceStream 21 ω.2) (reread Z) (fun _ => 56) ⟨pieceStream 17 coins, 0, 16⟩).map (·.1)

end ConstantNoise
