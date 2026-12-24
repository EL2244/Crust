import ShannonKEM.DecryptionFailures.OneBlock.Moments.Tables
/-! This file defines a computation of the first and second moments for one inner block, on tables
whose entries are packed as the digits of a natural number. Its main definition is `lines`, which
builds a list of `Line` records from the masses of the noise weight in one component. The file
contains only definitions. -/
noncomputable section
namespace ShannonKEM.Slots
open NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics
variable {α : Type}
/-- Make the kernel evaluate a packed table before it is passed on. -/
def fv (u : V) (k : V → α) : α := force u.x fun x => force u.c fun c => k ⟨x, c⟩
/-- The table with the single entry `x`. -/
def lit (x : ℕ) : V := force x fun x => ⟨x, x⟩
/-- This packs the tables `f lo`, `f (lo + 1)`, ... with indices below `hi` into one table, at
offsets `K` bits apart. -/
def pk (f : ℕ → V) (K hi k : ℕ) : ℕ → V := k.rec f fun k go lo => force (lo + 2 ^ k) fun m => cond (m.blt hi) ((go lo).add ((go m).shl (K * 2 ^ k))) (go lo)
/-- The table of the first `n` values of `f`, for `n` from 1 to 2048. -/
def vec (B n : ℕ) (f : ℕ → ℕ) : V := pk (fun i => lit (f i)) B n 11 0
/-- The product of two packed tables, which holds their convolution. -/
def prod (u v : V) : V := ⟨u.x * v.x, u.c * v.c⟩
/-- The table with index `d` that is passed to `k` is the sum over `v < n` of `μ v` times the table
`Q (d - v)`, with each term shifted up by `e * v` digits. -/
def cross (B W e n lo hi : ℕ) (μ : ℕ → ℕ) (Q : ℕ → V) (k : (ℕ → V) → α) : α :=
  fv ((prod (pk (fun i => lit (μ i)) (B * (W + e)) n 11 0) (pk Q (B * W) hi 11 lo)).take (B * (W * (hi - lo)))) fun T => k fun d => (T.shr (B * (W * (d - lo)))).take (B * W)
/-- A `Src` gives the mass `x i / 2 ^ s` to each `i` from `0` to `l`. Its tables are packed with `b`
bits per digit. -/
structure Src where
  (b l s : ℕ)
  x : ℕ → ℕ
/-- The table of the masses of a sum of `n` terms, added over windows of `m + 1` values. -/
def Src.sums (X : Src) (n m : ℕ) : V := V.conv X.b (n * X.l + 1) (V.rows X.b (X.l + 1) (vec X.b (X.l + 1) X.x) ⟨1, 1⟩ n) (Packed.one ⟨X.b, 1, m, 0, 0⟩)
/-- For a sum of `n` independent terms with the masses of `X`, the function passed to `k` gives, for
each `i < N`, the total mass of the values from `i - m` to `i`. This mass is scaled by `2 ^ r` and
rounded up. -/
def Src.tb (X : Src) (n m N r : ℕ) (k : (ℕ → ℕ) → α) : α := force n fun n => force ((X.sums n m).take (X.b * N)).x fun T => force (2 ^ (X.s * n)) fun σ =>
  k fun i => (dig X.b T i * 2 ^ r + (σ - 1)) / σ
/-- The sizes are in range, and no digit overflows for sums of up to `G` terms. -/
def Src.fit (X : Src) (G : ℕ) : Bool := decide (0 < X.b ∧ X.l < 129 ∧ G ≤ 7 ∧ ∀ n, n < G + 1 → (X.sums n 0).c < 2 ^ X.b)
/-- For `j < N`, the table with index `j` holds in digit `v` the product of `g (j - v)` and the mass
of `v` for a sum of `n` terms of `X`. -/
def Src.had (X : Src) (B n N r : ℕ) (g : ℕ → ℕ) (k : (ℕ → V) → α) : α := force (n * X.l + 1) fun W => X.tb n 0 W r fun μ => cross B W 1 W 0 N μ (fun j => lit (g j)) k
/-- The first `N` entries of the convolution of `v` with the first `n` entries of `u`. -/
def cut (B n N : ℕ) (u v : V) : V := (V.conv B n u v).take (B * N)
/-- The scales, in bits, are `r` for the noise, `r1` and `r2` for the two distances, and `r3` for a
shared term. Second moments are computed for the indices from `t0` to `t1 - 1`. -/
structure Hint where (b0 r r1 r2 r3 t0 t1 : ℕ)
variable (G b H : ℕ) (X Y : Src) (B : ℕ) (o : Hint)
/-- For `y < N`, digit `y` of this table bounds `c` times the probability that a distance, a sum of
`n` terms of `Y`, is less than `y`. The digits are scaled by `2 ^ r`. -/
def below (n N r c : ℕ) (k : V → α) : α := Y.tb n N N r fun β => fv (vec B N fun y => c * β (y - 1)) k
/-- The paper's n_z: a bound on the number of nonzero inner messages of `H` bits that agree with 0
in `z` components. -/
def ways (z : ℕ) : ℕ := chF G z * (2 ^ (H - b * z) - 1)
/-- This treats the pairs of symbols that select the same slot as the zero pair in `z` components.
It passes to `k` the masses of the noise weight in the other `G - z` components, and the tables of
first moments for the `Line` records. -/
def first (v : Win) (z : ℕ) (k : (ℕ → ℕ) → (ℕ → V) → α) : α := force (G * X.l) fun M => force (z * X.l + 1) fun W =>
  X.tb (G - z) 0 v.d1 o.r fun g => X.tb (G - z) v.d0 (v.d0 + 1) o.r fun lo => X.tb (G - z) M (M + v.d1 + 1) o.r fun hi => X.tb z 0 W o.r fun μ => X.had v.B z v.d1 o.r g fun R =>
  below Y v.B (G - z) (v.d1 + 1) o.r1 (ways G b H z * 2 ^ (v.S - (o.r + o.r + o.r1))) fun β => k (fun d => cond (d.beq v.d0) (lo d) (cond (d.beq v.d1) (hi (M + d)) (g d))) fun d =>
    cut v.B W (v.d1 + 1) (cond (d.beq v.d0) (vec v.B W fun x => μ x * lo (d - x)) (cond (d.beq v.d1) (vec v.B W fun x => μ x * hi (M + (d - x))) (R d))) β
/-- A bound on the number of pairs of inner messages with `a` and `c` prescribed slots, scaled by `2
^ e`. -/
def pairs (a c e : ℕ) : ℕ := (2 ^ (H - b * a) - 1) * 2 ^ (H - b * c) * 2 ^ e
/-- The tables for one pattern of agreements, which `n` pairs have. Only the second inner message
selects slot 0 in `j` components, only the first in `a`, and they share another slot in `c`. The
noise of the `j` components is added later. -/
def shape (j a c n : ℕ) (k : (ℕ → ℕ → V) → α) : α := X.tb (G - j - a) 0 o.t1 o.r fun g => X.had B a o.t1 o.r g fun R => Y.tb (G - j - c) (o.t1 + 1) (o.t1 + 1) o.r2 fun β' =>
  Y.had B c (o.t1 + 1) o.r3 (fun y => β' (y - 1)) fun S => below Y B (G - a - c) (o.t1 + 1) o.r1 n fun β =>
    k fun ε d => force (d + ε) fun y => cut B (c * X.l + 1) (o.t1 + 1) (S y) (cut B (a * X.l + 1) (o.t1 + 1) (R d) β)
/-- The sum of these tables over the four patterns with a given `j`. -/
def four (j e n : ℕ) (k : (ℕ → ℕ → V) → α) : α := shape G X Y B o j 0 0 (n * pairs b H j 0 e) fun P => shape G X Y B o j 0 1 (n * (G - j) * pairs b H j 1 e) fun Q =>
  shape G X Y B o j 1 0 (n * (G - j) * pairs b H 1 j e) fun R => shape G X Y B o j 1 1 (n * (G - j) * (G - j - 1) * pairs b H 1 (j + 1) e) fun S => k fun ε d => ((P ε d).add (Q ε d)).add ((R ε d).add (S ε d))
/-- The second moments are computed at a scale of `e` more bits than
`3 * o.r + o.r1 + o.r2 + o.r3`. -/
def second (e : ℕ) (k : (ℕ → V) → (ℕ → V) → α) : α := four G b H X Y B o 0 (e + o.r) 1 fun P => four G b H X Y B o 1 e G fun Q => X.tb 1 0 (1 * X.l + 1) o.r fun μ =>
  X.tb (G - 1) 0 o.t1 o.r fun g => Y.tb (G - 1) (o.t1 + 1) (o.t1 + 1) o.r2 fun β' => below Y B (G - 1) (o.t1 + 1) o.r1 (G * pairs b H 1 1 (e + o.r + o.r3)) fun β =>
  (fun (go : ℕ → ((ℕ → V) → α) → α) => go 0 fun p => go 1 (k p)) fun ε k => cross B (o.t1 + 1) 0 (1 * X.l + 1) (o.t0 - X.l) o.t1 μ (Q ε) fun Q =>
    X.had B 1 o.t1 o.r (fun j => g j * β' (j + ε - 1)) fun R => k fun d => ((P ε d).add (Q d)).add (cut B (1 * X.l + 1) (o.t1 + 1) (R d) β)
/-- Build the lines for `n` noise weights from `d` on, and pass them to `k`. Second moments are
included only from `o.t0` up to `o.t1`. -/
def each (v : Win) (f : ℕ → ℕ) (a p q : ℕ → V) (n : ℕ) : ℕ → (List Line → Bool) → Bool := n.rec (fun _ k => k []) fun _ go d k => force (d + 1) fun d' => force (f d) fun f => fv (a d) fun a =>
  cond (o.t0.ble d && d.blt o.t1) (fv (p d) fun p => fv (q d) fun q => (p.c + q.c).blt (2 ^ v.B) && force (dig v.B p.x d + dig v.B q.x d') fun x => fv (p.add q) fun p => go d' fun L => k (⟨f, x, a, p, true⟩ :: L))
    (go d' fun L => k (⟨f, 0, a, ⟨0, 0⟩, false⟩ :: L))
/-- The bounds `z` on the probabilities of the noise weights in one component, the paper's ψ. -/
def noise (b0 l s : ℕ) (z : List ℕ) : Src := ⟨b0, l, s, (z.getD · 0)⟩
/-- The binomial distribution of the weight of a fresh string. -/
def coin (b0 l : ℕ) : Src := ⟨b0, l, l, chF l⟩
/-- The side conditions on the sizes, for both sources. -/
def fits (l s : ℕ) (z : List ℕ) (b0 : ℕ) : Bool := decide (z.length = l + 1 ∧ 3 ≤ G ∧ H ≤ 3 * b) && (noise b0 l s z).fit G && (coin b0 l).fit G
/-- Check the side conditions, compute the line of every noise weight in the window, and pass them
to `k`. Second moments are computed only if an inner message has at most `2 b` bits. -/
def lines (h u l s : ℕ) (z : List ℕ) (v : Win) (o : Hint) (k : List Line → Bool) : Bool := (fun X Y => fits G b (h + u) l s z o.b0 && decide (v.d0 < v.d1 ∧ v.d1 < 1024 ∧ o.r + o.r + o.r1 ≤ v.S) &&
  first G b (h + u) X Y o v 0 fun f a => first G b (h + u) X Y o v 1 fun _ a' => (fun go => cond ((h + u).ble (2 * b) && (3 * o.r + o.r1 + o.r2 + o.r3).ble v.S && X.l.ble o.t0 && o.t0.blt o.t1 && o.t1.blt 1024)
    (second G b (h + u) X Y v.B o (v.S - (3 * o.r + o.r1 + o.r2 + o.r3)) (go fun d => (a d).add (a' d)))
    (o.t1.beq 0 && first G b (h + u) X Y o v 2 fun _ a'' => go (fun d => ((a d).add (a' d)).add (a'' d)) a a))
    fun a p q => each o v (fun d => f d * 2 ^ (v.S - o.r)) a p q (v.d1 + 1 - v.d0) v.d0 k) (noise o.b0 l s z) (coin o.b0 l)
/-- The part of `diag` from the inner messages that agree with 0 in `z` components. The noise in
these components cancels from the distance minus the noise weight. -/
def across (n z : ℕ) (k : V → α) : α := force ((G - z) * X.l) fun M => X.tb z X.l (X.l + 1) (X.s * z) fun m => X.tb (G - z) 0 (M + 1) (X.s * (G - z)) fun g =>
  below Y B (G - z) (n + 1) (G * X.l) (ways G b H z * m X.l) fun β => k (((V.conv B (M + 1) (vec B (M + 1) fun i => g (M - i)) β).shl (B * (z * X.l))).take (B * (n + 1)))
/-- The digits of the table passed to `k` are scaled by `2 ^ (G * s + G * l)`. -/
def diag (h l s : ℕ) (z : List ℕ) (B n b0 : ℕ) (k : V → Bool) : Bool := fits G b h l s z b0 && decide (h ≤ 2 * b ∧ n < 2048) &&
  across G b h (noise b0 l s z) (coin b0 l) B n 0 fun u => across G b h (noise b0 l s z) (coin b0 l) B n 1 fun v => fv (u.add v) k
end ShannonKEM.Slots
