import ShannonKEM.DecryptionFailures.OneBlock.Moments.Tables
import ShannonKEM.DecryptionFailures.PackedTables.Checks
import ShannonKEM.DecryptionFailures.NotNearest.Coefficient
/-! This file defines how sums over the lines (`Line`) of one inner block are computed, on tables
packed as the digits of large natural numbers. It also defines the Boolean checks `stroll` and
`cert4`, which start from a table for one inner block, walk over the blocks and compare the result
with a bound `δ`. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics ReedSolomon
variable (k : Packed)
/-- The value `len k r 0 z` is the number of digits of `z` in base `2 ^ k.b`, provided that there
are fewer than `2 ^ r` of them. -/
def len (r : ℕ) : ℕ → ℕ → ℕ := r.rec (fun g z => cond (z.beq 0) g (g + 1)) fun r go g z => force (z >>> (k.b * 2 ^ r)) fun y => cond (y.beq 0) (go g z) (force (g + 2 ^ r) fun g => go g y)
/-- The result consists of the first digits of `u`, at most `n` of them, followed by the remaining
digits of `v`. The cut between the two is a guess, and may be chosen freely. -/
def pick (n : ℕ) (u v : V) : V := ⟨force u.x fun x => force v.x fun y =>
  force (k.b * Checks.mn n (force ((((y ||| k.gd) &&& (1 <<< (k.b * n) - 1)) - (x &&& (1 <<< (k.b * n) - 1))) &&& k.gd) (len k 11 0))) fun g => (x &&& (1 <<< g - 1)) + (y >>> g) <<< g, u.c + v.c⟩
/-- Add the tables `φ d x` over the lines `x`, one for each noise weight from `d` on, and apply the
check `fin` to the sum. -/
def acc (φ : ℕ → Line → V) (fin : V → Bool) (X : List Line) : ℕ → V → Bool := X.rec (fun _ z => fin z) fun x _ go d z =>
  force (z.add (φ d x)).x fun a => force (z.add (φ d x)).c fun c => force (d + 1) fun d => go d ⟨a, c⟩
/-- Digit `i` holds either the mass or, only if `i < n`, the first moment at `i + d + 1 - m`. -/
def side (m n α β d : ℕ) (x : Line) : V := pick k (n - d) ((((x.a.take (k.b * (n - m + 1))).shl (k.b * m)).shr (k.b * (d + 1))).mul α) (k.one.mul (β * x.f))
/-- Digit `j` accounts for the event that the rank in the sorted order of symbols is at least
`r + 1` and, if `j ≤ s`, the reliability of the block exceeds `s - j`. It is scaled by
`2 * (r + 1) * ρ`. -/
def place (v : Win) (s r ρ d : ℕ) (x : Line) : V := (fun (two : Bool) (f a : V) => pick k (s + 1) (((cond two (pick k (s + 1) a x.p) a).mul (r + 1)).shl (k.b * (s - d)))
    (V.conv k.b 1 ((fun t => cond two (pick k 1 (k.one.mul x.q) t) t) (pick k (v.d1 - d - (v.d1 - d - 1)) (((x.a.shr (k.b * d)).add (x.a.shr (k.b * (d + 1)))).mul ρ) f)) k.one))
  (x.two && r.beq ρ && v.d0.blt d && d.blt v.d1) (k.one.mul (2 * (r + 1) * ρ * x.f)) (x.a.mul (2 * ρ))
/-- The scales and the ranges of the tables in the walk over the blocks. Any choice gives a valid
bound. -/
structure Hint where (c up nd L0 n2 : ℕ)
/-- This check walks over the inner blocks. The table `z` bounds the distribution function for one
inner block, scaled by `2 ^ σ`. -/
def stroll (P : Level) (n e σ : ℕ) (v : Hint) (δ : ℚ) (z : V) : Bool := force (pick k k.l z (k.one.mul (2 ^ σ))).x fun x => (fun (C : V) => (fun d =>
    decide (P.lo ≤ P.clip ∧ v.c + 1 < k.b ∧ v.L0 < v.n2 ∧ v.c ≤ σ + v.up) && k.le C (((V.conv k.b v.nd d k.one).take (k.b * k.l)).mul (2 ^ (σ + v.up - v.c))) &&
    k.walk P.clip v.nd v.n2 v.L0 (fun w => chF n w * Up.cf P.h e w) d (fun z => decide ((z : ℚ) ≤ δ * 2 ^ v.c)) (n + 1) 0 0 (((k.one.mul (2 ^ v.c)).shl (k.b * v.L0)).take (k.b * v.n2)))
  (k.cut (v.c + 1) ((C.x - ((C.shl k.b).take (k.b * k.l)).x) >>> (σ + v.up - v.c) + k.U))) ((V.take ⟨x, z.c + 2 ^ σ * 1⟩ (k.b * k.l)).mul (2 ^ v.up))
/-- The layout of these tables, with digits of `B` bits. -/
def Hint.box (v : Hint) (B clip : ℕ) : Packed := ⟨B, 1, v.n2 + clip, 0, v.c⟩
/-- The check for the second polynomial. The table `x` of expected numbers of near inner messages,
times the paper's q, bounds the distribution function for one block. -/
def cert4 (P : Level) (n e B S : ℕ) (v : Hint) (δ : ℚ) (x : V) : Bool := P.lo.beq 0 && stroll (v.box B P.clip) P n e (32 + S) v δ ((x.shr (B * 1)).mul (2 ^ 32 / (2 ^ P.h - 1) + 1))
end ShannonKEM.Slots.InnerBlock
