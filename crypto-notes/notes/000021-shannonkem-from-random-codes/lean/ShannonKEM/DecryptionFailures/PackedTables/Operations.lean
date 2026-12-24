import ShannonKEM.Background.ComputableBinomials
/-! Tables that are packed into single natural numbers, with one digit for each entry. The kernel
has fast arithmetic on large numbers, so one operation treats a whole table. Each table carries a
bound on its entries, which shows that no digit overflows. In the bounds on the noise weight, a
table has one block of digits for each weight. -/
namespace ShannonKEM.NoiseLaw
/-- This is `f n`, but makes the kernel evaluate `n` first, and so only once. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := n.casesOn (f 0) fun m => f m.succ
/-- A table whose entries are the digits of `x` in base `2^b`, each at most `c`. The number `b` of
bits in a digit comes from the layout `Packed`. -/
structure V where (x c : ℕ)
/-- The sum of two tables. -/
def V.add (u v : V) : V := ⟨u.x + v.x, u.c + v.c⟩
/-- A multiple of a table. -/
def V.mul (k : ℕ) (u : V) : V := ⟨k * u.x, k * u.c⟩
/-- Shift right by `n` bits. -/
def V.shr (u : V) (n : ℕ) : V := ⟨u.x >>> n, u.c⟩
/-- Shift left by `n` bits. -/
def V.shl (u : V) (n : ℕ) : V := ⟨u.x <<< n, u.c⟩
/-- The layout of a packed table: it has `l + 1` blocks of `m` digits, and each digit has `b` bits.
The scale is `2^s` and the range is `2^c`. -/
structure Packed where (b m l s c : ℕ)
namespace Packed
variable (k : Packed)
/-- The number of bits in a block. -/
def bm : ℕ := k.b * k.m
/-- The number with a 1 in every digit. -/
def U : ℕ := (1 <<< (k.b * (k.m * (k.l + 1))) - 1) / (2 ^ k.b - 1)
/-- The mask of the `c` lowest bits of every digit. -/
def low (c : ℕ) : ℕ := (2 ^ c - 1) * k.U
/-- Keep the `c` lowest bits of every digit. This turns any guess `x` into a table with a known
bound. -/
def cut (c x : ℕ) : V := ⟨x &&& k.low c, 2 ^ c - 1⟩
/-- Compare all entries at once, by checking that the subtraction borrows in no digit. -/
def le (u v : V) : Bool := u.x.ble v.x && ((v.x - u.x) &&& k.low (k.b - 1)).beq (v.x - u.x) && (2 * u.c).blt (2 ^ k.b) && v.c.blt (2 ^ k.b)
/-- The mask of the first block. -/
def blk : ℕ := 1 <<< k.bm - 1
/-- The number with a 1 in the first digit of every block. -/
def col : ℕ := (1 <<< (k.bm * (k.l + 1)) - 1) / k.blk
/-- Large entries in the last block, and zeros elsewhere. Added to the larger side of a comparison,
it excuses the last weight, which has no successor. -/
def pad : V := (k.cut k.c k.blk).shl (k.b * (k.m * k.l))
/-- The mask of the blocks whose number has bit `r` set. -/
def bit (r : ℕ) : ℕ := (2 ^ k.b - 1) * (((1 <<< (k.bm * 256) - 1) / (1 <<< (k.bm * 2 ^ r) + 1)) <<< (k.bm * 2 ^ r) &&& k.U)
/-- Multiply each entry by the number of its block, which has at most eight bits. -/
noncomputable def idx (u : V) : V := (8 : ℕ).rec ⟨0, 0⟩ fun r z => (V.mul 2 z).add ⟨u.x &&& k.bit (7 - r), u.c⟩
/-- The entries of the next block, with a little slack. The last block gets large entries. -/
def next (u : V) : V := (u.shr k.bm).add (k.cut k.c ((k.pad.x >>> 1 &&& k.low k.c) + 64 * k.U))
/-- The table `next` moved down by one more block, with the last block padded. -/
def room (u : V) : V := ((k.next u).shr k.bm).add k.pad
/- The following operations compute guesses, which may be chosen freely. Nothing is proved about
these guesses. -/
/-- The highest bit of every digit. -/
def gd : ℕ := 2 ^ (k.b - 1) * k.U
/-- The difference in every digit, or 0 where it would be negative. -/
def ts (x y : ℕ) : ℕ := (fun d => (fun g => d &&& (g - g >>> (k.b - 1))) (d &&& k.gd)) ((x ||| k.gd) - y)
/-- Divide every digit by `d`, with an error upwards. -/
def dv (S d : ℕ) : ℕ := ((S >>> (d.log2 + 1) &&& k.low k.c) * (1 <<< (d.log2 + 25) / d + 1)) >>> 24 + 4 * k.U
/-- Add `f r z` to `z`, for `r` from 7 down to 0. -/
noncomputable def sweep (f : ℕ → ℕ → ℕ) (z : ℕ) : ℕ := (8 : ℕ).rec (fun z => z) (fun r go z => go (z + f r z)) z
/-- A guess for the coefficient of the pairs whose noise bits differ: second differences of `W` near
the weight `v`, copied to all blocks. -/
def credit (W v : ℕ) : V := k.cut k.c ((k.ts (W >>> (3 * k.bm) + W) (W >>> (2 * k.bm) + W >>> k.bm) <<< k.bm >>> (k.bm * v) &&& k.blk) * k.col)
/-- Lower every digit slightly. -/
def under (x : ℕ) : ℕ := k.ts x ((x >>> 20 &&& k.low k.c) + 8 * k.U)
/-- Digit `i` of `x` in base `2 ^ b`. -/
def dig (b x i : ℕ) : ℕ := x >>> (b * i) % 2 ^ b
end Packed
end ShannonKEM.NoiseLaw
