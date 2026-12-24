/-! This file defines the Boolean computation `P.cert`, which checks proposed bounds on the
distribution of the noise weight for a list of ranges of total overlap. One natural number packs a
digit for each noise weight under consideration, and signed digits are stored with the offset
`2^(w - 1)`. -/
noncomputable section
namespace ShannonKEM.Slots.Taylor
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:60 (priority := high) " &&& " => Nat.land
local infixl:58 (priority := high) " ^^^ " => Nat.xor
local infixl:75 (priority := high) " >>> " => Nat.shiftRight
/-- This is `f n`, but makes the kernel evaluate `n` first, and so only once. -/
def force (n : Nat) (f : Nat → Bool) : Bool := n.casesOn (f 0) fun m => f m.succ
/-- The test `f` holds for every number below `n`. -/
def every (n : Nat) (f : Nat → Bool) : Bool := n.rec true fun i r => r && f i
local notation:35 (priority := high) x:35 " && " y:36 => @Bool.rec (fun _ => Bool) false y x
/-- Each digit has `b` bits, the values are below `2^w`, and the digits stand for the `m` noise
weights from `v` on. The sender's secret vector has weight `t`, and the secret vectors of the key
have weight `a`. -/
structure P where (n l t a Q o c b w m v : Nat)
/-- A cell holds the data for one size `u`: the term `z` with its error `e`, a bound `a` for both
signs, and separate bounds `p` and `m` for the positive and the negative sign. -/
structure T where (z e a p m : Nat)
/-- A row of the recurrence holds, for each size `u`, the cell `now` for the current weight of the
sender's vector and the cell `old` for the previous weight. -/
inductive Ls where
  | nil
  | cons (u : Nat) (now old : T) (L : Ls)
/-- A range of total overlap is described by its ends `a` and `z`, the shape `h1`, `h2`, `h3`, `h4`
of its window, and its bounds `ψ`. The window consists of the cells to which `near` applies `win`
rather than `mid`. -/
structure B where (a z h1 h2 h3 h4 : Nat) (ψ : List Nat)
/-- These are the constants of one step of the recurrence. -/
structure R where (σ f C al be N far m tag : Nat)
/-- The state at the weight `i` of the sender's vector. The numbers `s`, `S`, `D` and `F` keep track
of the scale, `N` and `O` bound the whole current and previous rows, and `L` has the cells. -/
structure St where (i s S D F N O : Nat) (L : Ls)
namespace P
variable (k : P)
/-- The number with a 1 in every digit. -/
def U : Nat := (1 <<< (k.b * (k.m * 1)) - 1) / (2 ^ k.b - 1)
/-- The mask of the `r` lowest bits of every digit. -/
def low (r : Nat) : Nat := (2 ^ r - 1) * k.U
/-- `n` times the offset, in every digit. -/
def cu (n : Nat) : Nat := n * 2 ^ (k.w - 1) * k.U
/-- So many values can be added without reaching the highest bit of a digit. -/
def H : Nat := 2 ^ (k.b - k.w - 1)
/-- Keep the `w` lowest bits of every digit. -/
def cut (x : Nat) : Nat := x &&& k.low k.w
/-- In every digit, `y - x` is nonnegative and has at most `r` bits. -/
def fits (r x y : Nat) : Bool := x.ble y && (y - x &&& k.low r).beq (y - x)
/-- Compare all digits at once. -/
def le (x y : Nat) : Bool := k.fits (k.b - 1) x y
/-- Divide `x - y` by `2 ^ σ` in every digit, check that the result fits, and pass it on. -/
def quo (σ x y : Nat) (go : Nat → Bool) : Bool := k.fits (σ + k.w) y x && go (k.cut ((x - y) >>> σ))
/- The following functions serve to guess values. Nothing is proved about the guesses. -/
/-- The highest bit of every digit. -/
def gd : Nat := 2 ^ (k.b - 1) * k.U
/-- The difference in every digit, or 0 where it would be negative. -/
def ts (x y : Nat) : Nat := (fun d => (fun g => d &&& g - g >>> (k.b - 1)) (d &&& k.gd)) (x + k.gd - y)
/-- The maximum in every digit. -/
def mx (x y : Nat) : Nat := x + k.ts y x
/-- That difference divided by `e`, with an error upwards. -/
def dq (x y e : Nat) : Nat := k.cut ((k.ts x y * (2 ^ 30 / e + 1)) >>> 30) + k.U
/-- Roughly the absolute value of every signed digit, in the bits below the offset. -/
def abs (z : Nat) : Nat := (fun h => z ^^^ h - h >>> (k.w - 1)) (z &&& k.cu 1 ^^^ k.cu 1)
/-- The number of binary digits of `x`, up to 32. -/
def bits (x : Nat) : Nat := (32 : Nat).rec 0 fun j r => cond ((2 ^ j).ble x) j.succ r
/-- The terms of the rule for a position in which two vectors of the set have a one. -/
def s2 (N a2 a3 : Nat) : Nat := 2 * a2 + a3 + (4 * N + k.cu 4)
/-- Guess the four coefficients of the rule, which `cases` then checks. -/
def guess (a u N e2 e3 e4 e5 o1 o2 o3 o4 : Nat) (go : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (fun (z y : Bool) (x1 x2 : Nat → Nat) => (fun β A => (fun r2 r3 => (fun a2 => (fun x => (fun a2 a3 => (fun (φ : Nat → Nat → Nat → Nat → Nat → Nat) =>
    (fun a1 => go (cond z β (β - a1)) a1 a2 a3) (k.mx (k.mx (φ e3 o2 (k.cu 232) 3 1) (φ e4 o3 e2 6 5)) (cond z (k.mx A) id (φ e5 o4 e3 10 16))))
    fun e o f C q => k.dq (cond z id (k.mx (e - k.cu 8)) (k.mx (x1 o - (a2 + k.cu 8)) (x2 f - k.s2 N a2 a3))) (C * β + k.cu (224 - C)) (cond z (q + C) q))
    (k.cut (cond y a2 (a2 + k.cut (x >>> 1) + k.U))) (k.cut (cond y x 0)))
    (k.ts (x2 (k.cu 232)) (r2 + k.s2 N a2 0)))
    (cond (z && y) (k.mx (k.ts o2 r3)) id (k.ts (x1 o1) (r2 + k.cu 8))))
    (cond z (A + k.cu 224) (β + k.cu 223)) (4 * A + k.cu 232))
    (cond z (k.cu 1) (cond (a.beq 0) (k.mx (k.cu 1)) id (e2 - k.cu 231))) (k.mx (k.mx (k.ts e2 (k.cu 232)) (k.dq e3 (k.cu 232) 4)) (k.mx (k.dq e4 (k.cu 232) 11) (k.dq e5 (k.cu 232) 26))))
  (a.beq 0 && (1).ble u) (u.ble 4) (cond ((1).ble u) id fun _ => k.cu 99) (cond ((2).ble u) id fun _ => k.cu 99)
/-- This checks the cases for one position, with the coefficients `α - 2^(w - 1)`, `a1`, `a2` and
`a3`. All sums carry the offset `232 * 2^(w - 1)` in each digit. -/
def cases (u N e2 e3 e4 e5 o1 o2 o3 o4 α a1 a2 a3 : Nat) : Bool :=
  (fun r2 r3 r4 r5 s1 s2 s4 => (fun (q : Nat → Nat → Nat → Nat → Nat → Bool) s3 => q (k.cu 8) e2 e3 e4 e5 && (u.ble 0 || q s1 o1 o2 o3 o4) && (u.ble 1 || q s2 (k.cu 232) (k.cu 232) e2 e3) &&
    (u.ble 2 || k.le o1 (r4 + s3) && k.le o2 (r5 + s3)) && (u.ble 3 || k.le (k.cu 232) (r4 + s4) && k.le (k.cu 232) (r5 + s4)))
    (fun s x2 x3 x4 x5 => k.le x2 (r2 + s) && k.le x3 (r3 + s) && k.le x4 (r4 + s) && k.le x5 (r5 + s)) (s2 + (a2 + 2 * a3)))
  (α + a1 + k.cu 223) (3 * α + 4 * a1 + k.cu 221) (6 * α + 11 * a1 + k.cu 218) (10 * α + 26 * a1 + k.cu 214) (a2 + k.cu 8) (k.s2 N a2 a3) (4 * a2 + 6 * a3 + 8 * N)
/-- The terms of order 2 and 3 for a position in which three vectors outside the set have a one. -/
def f3 (x y : Nat) : Nat := 12 * x + 8 * y
/-- The terms of order 2 to 4 for a position in which four vectors outside the set have a one. -/
def f4 (x y z : Nat) : Nat := 24 * x + 32 * y + 16 * z
variable (r : R) (d : B) (u : Nat)
/-- This computes the bound for one sign of a cell inside the window. -/
def side (g y w0 w2 w3 w4 w5 v1 v2 v3 v4 : Nat) (go : Nat → Bool) : Bool :=
  (fun N e2 e3 e4 e5 o1 o2 o3 o4 => k.guess d.a u N e2 e3 e4 e5 o1 o2 o3 o4 fun α a1 a2 a3 => (fun α a1 π => k.le (N + w0) (k.cu 2) && k.cases u N e2 e3 e4 e5 o1 o2 o3 o4 α a1 a2 a3 && k.le α (π + k.cu 1) &&
    k.quo r.σ (2 ^ r.σ * g + r.al * (d.a * α + (d.z - d.a) * π + k.Q * a1 + k.o * u * a2 + k.c * (u * (u - 1) / 2) * a3) + r.be * y) (k.cu (r.al * d.a + r.be)) go)
    (k.cut α) (k.cut a1) (k.cut (k.ts α (k.cu 1))))
  (k.cut (k.cu 2 - w0)) (4 * w2 + k.cu 228) (f3 w2 w3 + k.cu 212) (f4 w2 w3 w4 + k.cu 160) (40 * w2 + 80 * (w3 + w4) + 32 * w5)
  (4 * v1 + k.cu 228) (8 * v1 + 4 * v2 + k.cu 220) (12 * v1 + f3 v2 v3 + k.cu 200) (16 * v1 + f4 v2 v3 v4 + k.cu 144)
variable (y x0 x1 x2 x3 x4 x5 : T) (go : T → Bool) (e z : Nat)
/-- A cell inside the window gets a bound for each sign, from coefficients that are chosen for it. -/
def win : Bool := (fun z' => (2 ^ r.σ * 2 + r.al * (d.a + (d.z - d.a) + k.Q + k.o * u + k.c * (u * (u - 1) / 2)) + r.be * 4).ble k.H && k.le (k.cu 2) (z' + z) &&
  k.side r d u (z + (e + 1) * k.U) y.p x0.p x2.p x3.p x4.p x5.p x1.m x2.m x3.m x4.m fun p => k.side r d u (z' + (e + 1) * k.U) y.m x0.m x2.m x3.m x4.m x5.m x1.p x2.p x3.p x4.p fun m =>
    (fun a => k.le p (a + k.cu 1) && k.le m (a + k.cu 1) && go ⟨z, e, a, p, m⟩) (k.cut (k.ts (k.mx p m) (k.cu 1)))) (k.cut (k.cu 2 - z))
/-- The cell that uses the bound `a` for both signs. -/
def both (z e a : Nat) : T := ⟨z, e, a, a + k.cu 1, a + k.cu 1⟩
/-- Outside the window, one linear rule gives the bound for both signs. -/
def mid : Bool := (fun g => k.le z (g + k.cu 1) && k.le (k.low (k.w - 1)) (g + z) &&
  k.quo r.σ (r.al * (4 * k.Q) * (x0.a + x1.a + x2.a) + r.al * (40 * k.Q / 13 + 1) * (x3.a + x4.a) + r.al * (16 * k.Q / 13 + 1) * x5.a + r.be * y.a) 0 fun q =>
    go (k.both z e (g + (e + 2) * k.U + q))) (k.abs z &&& k.low (k.w - 1))
/- The functions `win'` and `mid'` are `win` and `mid` with their parts unfolded, so that Lean's
kernel builds fewer terms. -/
def win' : {f // f = @win} := by apply Subtype.mk; delta win side guess cases quo le fits mx dq ts s2 f3 f4 cut T.p T.m; dsimp only
def mid' : {f // f = @mid} := by apply Subtype.mk; delta mid quo le fits abs both cut T.a; dsimp only
/-- Compute the bounds of a cell, by the rule for inside or for outside the window. -/
def near : Bool := @Bool.rec (fun _ => Bool) (mid'.1 k r y x0 x1 x2 x3 x4 x5 go e z) (win'.1 k r d u y x0 x1 x2 x3 x4 x5 go e z) ((2 * (r.m - d.h1)).ble u && u.succ.ble (min d.h2 (d.h3 + d.h4 * r.m)))
/-- The next term for disjoint vectors, from the two before it, with a bound on its rounding error. -/
def term (go : Nat → Nat → Bool) (A B : Nat) : Bool := (fun e => (A + B + (2 ^ r.σ + r.C)).ble k.H && e.ble (2 ^ (k.w - 2)) &&
  k.quo r.σ (A * x0.z + B * x1.z + k.cu (2 ^ r.σ + r.C)) (r.C * y.z + k.cu (A + B)) (go e)) ((A * x0.e + B * x1.e + r.C * y.e) >>> r.σ + 2)
/-- One cell: its term, and then its bounds. Far from the end, the bound for the whole row serves. -/
def cell : Bool := k.term r y x0 x1 (@Bool.rec (fun _ => _) (fun e z => go (k.both z e (r.N * k.U))) (k.near r d u y x0 x1 x2 x3 x4 x5 go) (r.far.ble 0)) (r.f * (k.n - 2 * k.a * u)) (r.f * (2 * k.a * (k.l - u)))
/-- The sizes in a row of the recurrence run from `k.l` down to 0. With `r.m` steps left, sizes
above `5 * r.m` are not needed. -/
def row (L : Ls) : T → T → T → T → T → (Ls → Bool) → Bool :=
  L.rec (fun _ _ _ _ _ go => go .nil) fun u x0 y _ ih x1 x2 x3 x4 x5 go =>
    @Bool.rec (fun _ => Bool) (ih x0 x1 x2 x3 x4 go) (k.cell r d u y x0 x1 x2 x3 x4 x5 fun w => ih x0 x1 x2 x3 x4 fun M => go (.cons u w x0 M)) (u.ble (5 * r.m))
/-- The function `row` with its parts unfolded, for the kernel. -/
def row' : {f // f = @row} := by apply Subtype.mk; delta row cell term quo fits both cut cu T.z T.e; dsimp only
/-- The cell of zeros. -/
def nil : T := ⟨0, 0, 0, 0, 0⟩
/-- One step takes the weight of the sender's vector from `i` to `i + 1`. Until only `J` steps are
left, the single number `N` bounds a whole row of the recurrence. -/
def step (J : Nat) (d : B) (x : St) (go : St → Bool) : Bool := x.casesOn fun i s S D F N O L => force (k.t - i - 1) fun m => force (i + 1) fun j => force (S + s) fun S => force (D * ((m + 1) * (k.n - i))) fun D =>
  force (bits ((D * 2 ^ ((40 - m) / 3)) >>> S)) fun s' => force (s' + s) fun σ => force ((m + 1) * 2 ^ s) fun f => force ((m + 1) * (m + 2) * (i * (k.n - i + 1))) fun C => force (j * 2 ^ s) fun al => force (m * (m + 1) * (j * i)) fun be =>
  force ((al * (9 * k.Q) * N + be * O) >>> σ + 2 ^ k.w) fun N' => force (F * (j * (k.n - i))) fun F =>
  (σ + k.w).blt k.b && (al * (4 * k.Q) * 12 + al * (40 * k.Q / 13 + 1) * 8 + al * (16 * k.Q / 13 + 1) * 4 + be * 4).ble k.H && ((m - J).ble 0 || N'.ble (3 * (2 ^ k.w - 1))) &&
  row'.1 k ⟨σ, f, C, al, be, N', m - J, m, d.z⟩ d L nil nil nil nil nil fun L => go ⟨j, s', S, D, F, N', N, L⟩
/-- Take `j` steps. -/
def run (J : Nat) (d : B) (go : St → Bool) (j : Nat) : St → Bool := j.rec go fun _ ih x => k.step J d x ih
/-- When the sender's vector has weight 0, the terms are given by signed binomial coefficients,
computed as the difference of the two tables `x` and `y`. -/
def init (go : Ls → Bool) (j : Nat) : Nat → Nat → Nat → Ls → Bool := j.rec (fun _ _ _ => go) fun _ ih u x y L =>
  k.quo 0 (k.cut ((2 ^ (k.w - 1 - u) * x) >>> (k.b * k.v)) + k.cu 1) (k.cut ((2 ^ (k.w - 1 - u) * y) >>> (k.b * k.v))) fun z => force z fun z =>
    force (u + 1) fun u' => force (x <<< (k.b * 1) + y) fun x' => force (y <<< (k.b * 1) + x) fun y' => ih u' x' y' (.cons u (k.both z 1 (2 ^ k.w * k.U)) nil L)
/-- The current cell at the end of a row, which is that of size 0. -/
def last (L : Ls) : T → T := L.rec id fun _ x _ _ ih _ => ih x
/-- The final test: each claimed bound is at least the coarse bound `old`, or at least the computed
one. -/
def fin (old : List Nat) (d : B) (x : St) : Bool := force (last x.L nil).p fun p => every k.m fun j => (old.getD (k.v + j) 0).ble (d.ψ.getD (k.v + j) 0) ||
  (p >>> (k.b * j) % 2 ^ k.b * 2 ^ (x.S + x.s + 64)).ble (d.ψ.getD (k.v + j) 0 * x.F + 2 ^ (k.w - 1) * 2 ^ (x.S + x.s + 64))
/-- All the ranges of total overlap in `ds` share the first `I` steps of the computation. -/
def cert (J I : Nat) (old : List Nat) (ds : List B) : Bool := decide (k.l + 3 < k.w ∧ k.w + 12 < k.b ∧ 2 * k.a * k.l ≤ k.n ∧ k.t ≤ k.n ∧ I ≤ k.t) &&
  k.init (fun L => k.run J ⟨0, k.Q, 0, 0, 0, 0, []⟩ (fun x => ds.all fun d => k.run J d (k.fin old d) (k.t - I) x) I ⟨0, 0, 0, 1, 2 ^ (k.w - 1), 2 ^ k.w, 0, L⟩) (k.l + 1) 0 1 0 .nil
end P
end ShannonKEM.Slots.Taylor
