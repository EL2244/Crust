import ShannonKEM.DecryptionFailures.PackedTables.Operations
import ShannonKEM.Specification.Fields.MinimumDistance
/-! This file defines `span`, a Boolean computation on packed tables that checks upper bounds on the
probability that the weight of the noise takes a given value or lies in a given interval. Slopes are
stored with an added offset of `2 ^ (k.c - 2)`, and the table `J` holds, at weight w, w times that
offset. -/
noncomputable section
namespace ShannonKEM.NoiseLaw.Packed
variable (k : Packed)
/-- The offset of the slopes, in every digit. -/
def lift : V := (k.cut 1 k.U).mul (2 ^ (k.c - 2))
/-- A guess for the slopes of a table from each weight to the next, with the offset added. -/
def tilt (u : V) : V := k.cut k.c ((k.room u).x + k.lift.x - u.x)
/- The functions `most`, `curve` and `base` only make guesses, and nothing is proved about them. -/
/-- Raise the digits of `z` to a running maximum, in eight rounds of shifts `f`. -/
def most (f : ℕ → ℕ → ℕ) (z : ℕ) : ℕ := sweep (fun r z => k.ts (f r z) z) z
/-- A guess for the bound on second differences: at least `A - B` and `f`, and changing by at most a
factor 2 from one weight to the next. -/
def curve (A B : V) (f : ℕ) : V := (fun u => (fun y => k.cut k.c (32 * k.U + k.most (fun r z => z <<< ((k.bm - 1) <<< r) &&& k.low (k.b - 2 ^ r))
  (k.most (fun r z => z >>> ((k.bm + 1) <<< r) &&& k.low (k.b - 2 ^ r)) (y + k.ts f y)))) (u + k.ts (u <<< (2 * k.bm) &&& k.low k.c) u)) (k.ts A.x B.x)
/-- A guess for the least entry of each column, copied to all weights. -/
def base (W : ℕ) : ℕ := (k.low k.c - k.most (fun r z => z >>> (k.bm <<< r)) (k.low k.c - W) &&& k.blk) * k.col
/-- This step passes to one more error outside the zone, the set of positions where the secret
vectors of the key may overlap. -/
def out' (J : V) (a e T : ℕ) (P F : V) (go : V → Bool) : Bool :=
  (fun X Y => force (k.dv (X.x - Y.x) (k.l * a + e - T)) fun x => k.le (F.add (k.tilt F)) ((k.room F).add k.lift) &&
    k.le X (Y.add ((k.cut (k.s + 1) x).mul (k.l * a + e - T))) && go (k.cut (k.s + 1) x))
  ((((k.next F).mul (k.l * a)).add (F.mul e)).add (J.mul a)) (((k.idx ((k.tilt F).shl k.bm)).mul a).add (P.mul T))
/-- This step passes to one error fewer inside the zone. -/
def zone' (J : V) (o c Q α T j ka : ℕ) (F W L : V) (go : V → V → Bool) : Bool :=
  (fun A p E => (fun B S Z => (fun y G1 R => (fun G => (fun X Y => force ((k.dv (k.ts X.x Y.x) ka &&& k.low k.c) + F.x) fun x => force (k.under (k.dv Z.x ka &&& k.low k.c)) fun z =>
    k.le A (B.add y) && k.le A (B.add ((y.shr k.bm).shr k.bm)) && k.le (y.shr k.bm) (y.mul 2) && k.le y (((y.shr k.bm).mul 2).add k.pad) &&
    k.le (W.add (G.shr k.bm)) (((k.room W).add k.lift).add (E.shr k.bm)) && k.le (G.add (W.mul 2)) (((((k.next W).mul 2).add p).add y).add k.lift) &&
    k.le R W && k.le (R.shr k.bm) R && k.le R ((R.shr k.bm).add k.pad) && k.le (X.add (F.mul ka)) (((k.cut k.c x).mul ka).add Y) &&
    k.le (L.shr k.bm) L && k.le E ((E.shr k.bm).add k.pad) && k.le (E.shr k.bm) E && k.le E ((p.mul 2).add (y.mul 3)) && k.le (S.add E) ((S.shr k.bm).add k.pad) &&
    k.le ((k.cut k.c z).mul ka) Z && go (k.cut k.c x) (k.cut k.c z))
  (((((k.next W).mul (k.l * o)).add (y.mul Q)).add ((S.add J).mul o)).mul T) ((((k.idx G).mul o).add (R.mul j)).mul T))
  (k.cut k.c (G1 - k.ts (G1 + 2 * W.x) (2 * (k.next W).x + p.x + y.x + k.lift.x))))
  (k.curve A B ((171 * k.ts E.x (2 * p.x)) >>> 9 &&& k.low k.c)) (((k.tilt W).x <<< k.bm &&& k.low k.c) + E.x) (k.cut k.c (k.base W.x)))
  (((((W.shr k.bm).mul 2).add k.pad).add (k.pad.shr k.bm)).add p) (k.cut k.c ((E.x &&& k.blk) * (k.idx ⟨k.col, 1⟩).x)) ((E.add (L.mul (k.l * o + 2 * c - 4 * o))).mul T))
  (((W.shr k.bm).shr k.bm).add W) (L.mul (2 * o - (2 * c + j))) (k.credit W.x ((α * j + 16) / 32))
/-- Alternate the two steps, as the `j` remaining errors move out of the zone. The steps inside the
zone are computed only near the end, from `H` errors down. -/
def run' (J : V) (a e o c Q H α : ℕ) (fin : V → Bool) (j : ℕ) : ℕ → V → V → V → V → Bool :=
  j.rec (fun T _ F W L => k.zone' J o c Q α T 0 (k.l * a + e + 1 - T) F W L fun W _ => fin W) fun j go T P F W L => force j fun j => force (T + 1) fun T' =>
    cond (j.blt H) (k.zone' J o c Q α T (j + 1) ((j + 2) * (k.l * a + e + 1 - T)) F W L fun W L => k.out' J a e T P F fun F' => go T' F F' W L) (k.out' J a e T P F fun F' => go T' F F' W L)
/-- The first table. Column `i` holds `2 ^ k.s` at the weights in interval `i`, and 0 elsewhere. -/
def start (As : List (ℕ × ℕ × ℕ)) : ℕ := As.rec 0 fun p _ z => z <<< k.b + ((k.col % 1 <<< (k.bm * (p.2.1 + 1))) >>> (k.bm * p.1)) <<< (k.bm * p.1 + k.s)
/-- Test every interval, together with the number of its column. -/
def each (As : List (ℕ × ℕ × ℕ)) (f : ℕ → ℕ × ℕ × ℕ → Bool) : ℕ → Bool := As.rec (fun _ => true) fun p _ go i => f i p && go (i + 1)
/-- For each triple `(A, B, τ)` in `As`, this checks that the weight of the noise lies in `[A, B]`
with probability at most `τ / 2 ^ s`. -/
def span (a e o d t Q H α s : ℕ) (As : List (ℕ × ℕ × ℕ)) : Bool :=
  (fun I F => decide (k.l * a + e + 3 * t ≤ 2 * e ∧ 2 * t * (k.l * o) ≤ (H + 2) * (k.l * a + e + 1 - t) ∧ As.length ≤ k.m ∧ k.s < k.b ∧ 2 * d + H ≤ 2 * o ∧ 4 * o ≤ k.l * o + 2 * d) &&
    k.le (I.shr k.bm) (I.add (k.cut 1 k.U)) && k.le I ((I.shr k.bm).shl k.bm) && k.le (I.add (k.cut 1 k.U)) ((I.shr k.bm).add k.pad) &&
    k.run' (I.mul (2 ^ (k.c - 2))) a e o d Q H α (fun W => each As (fun i p => ReedSolomon.every (p.2.1 + 1 - p.1) (fun v => (2 ^ k.s).ble (dig k.b F.x (k.m * (p.1 + v) + i))) &&
      (dig k.b W.x i * ShannonKEM.Tables.Metrics.chF (k.l * a + e) t * 2 ^ s).ble (p.2.2 * (ShannonKEM.Tables.Metrics.chF (k.l * o + (k.l * a + e)) t * 2 ^ k.s))) 0) t 0 ⟨0, 0⟩ F (V.mul 2 ⟨k.low (k.s + 1), 2 ^ (k.s + 1) - 1⟩) ⟨0, 0⟩)
  (k.idx (k.cut 1 k.U)) (k.cut (k.s + 1) (k.start As))
end ShannonKEM.NoiseLaw.Packed
