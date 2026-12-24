import Validator.ValidatorParts.Lay
import Validator.ValidatorParts.Kec
/-! The reference rows of a group, and V's test of a program file against them. -/
namespace ByteValidator
def viewP (im : V) (x : Nat → Nat → F) (lo hi : List Nat) : F :=
  sum 64 (fun z => im[z]! * lsum lo (x · z)) + sum 64 fun z => im[64 + z]! * lsum hi (x · z)
def addRcV (c : V) (j : Nat) (a : V) : V := tab 1600 fun i => a[i]! + if i < 64 then c[64 * j + i]! else 0
def viewV (x A B C I : V) (n : Nat) : Nat → F
  | 0 => x[n]!
  | 1 => B[n % 1600]!
  | 2 => C[n % 1600]!
  | 3 => I[n % 1600]!
  | 4 => A[n % 1600]!
  | 5 => x[1663]! * (I[n % 1600]! + I[(512 + n) % 1600]!)
  | 6 => x[1662]! * (I[n % 1600]! + I[(256 + n) % 1600]!)
  | 7 => x[1663]! * x[1662]!
  | _ + 8 => x[n]! * x[512 + n]!
def pkV (x : V) (l z : Nat) : F := sum 8 fun u => ZE[u]! * x[64 * (l + u) + z]!
/-- Σ w_i (part i mod 4 of symbol i div 4). -/
def gatesV (x c w : V) : F :=
  let A := addRcV c 2 (chiV (LV (addRcV c 1 (chiV (LV (addRcV c 0 x))))))
  let B := LV A; let y := chiV x; let C := tab 1600 fun i => x[i]! + (x[nb i 1]! + 1) * y[nb i 2]!; let I := LiV C
  sum 112 fun i => w[i]! * sum 16 fun j => ZE[8 * j]! * let y := i / 4; let z := 16 * (i % 4) + j
    if y < 26 then sum 8 fun u => ZE[u]! * (plane y u).elim 0 fun p => viewV x A B C I (64 * p.2 + z) p.1 else pkV x (8 * (y - 26)) z +
      (sum 64 fun t => if Nat.testBit 0x9aab6c1b40100401 t then ZE[t % 8]! * x[64 * (8 * (y - 26) + t / 8) + z]! else 0) * pkV x (8 - 8 * (y - 26)) z
inductive Ex where
  | view (im : V) (lo hi : List Nat)
  | pub (k : Nat)
  | cst (c : F)
  | add (a b : Ex)
  | mul (a b : Ex)
  | sum (n : Nat) (f : Nat → Ex)
  | gates (v c w : Nat → Ex)
instance : Add Ex := ⟨.add⟩
instance : Mul Ex := ⟨.mul⟩
def mx (n : Nat) (f : Nat → Nat) : Nat := n.fold (fun i _ s => max s (f i)) 0
def lmx {α : Type} (l : List α) (f : α → Nat) : Nat := l.foldl (fun s a => max s (f a)) 0
namespace Ex
def ev (x : Nat → Nat → F) (w : Nat → F) : Ex → F
  | view im lo hi => viewP im x lo hi
  | pub k => w k
  | cst c => c
  | add a b => a.ev x w + b.ev x w
  | mul a b => a.ev x w * b.ev x w
  | sum n f => ByteValidator.sum n fun i => (f i).ev x w
  | gates v c u => gatesV (tab 1664 fun i => (v i).ev x w) (tab 192 fun i => (c i).ev x w) (tab 112 fun i => (u i).ev x w)
/-- A bound on the degree; 256 or more means none. -/
def deg : Ex → Nat
  | view _ lo hi => if (lo ++ hi).all (· < 2 ^ 19) then 1 else 256
  | pub k => if k < 2 ^ 25 then 1 else 256
  | cst _ => 0
  | add a b => max a.deg b.deg
  | mul a b => a.deg + b.deg
  | sum n f => mx n fun i => (f i).deg
  | gates v c u => if mx 1664 (fun i => (v i).deg) ≤ 1 ∧ mx 192 (fun i => (c i).deg) ≤ 1 ∧ mx 112 (fun i => (u i).deg) ≤ 1 then 5 else 256
end Ex
def msk (p : Nat → Bool) : V := tab 128 fun i => if p i then F.xb i else 0
def bitm (b : Nat) : V := tab 128 fun i => if i = b then 1 else 0
def SYM : Array V := tab 4 fun j => tab 128 fun i => if i / 16 = j then ZE[i % 16]! else 0
def il (s l : Nat) : Nat := 50 * s + 2 * l
def ol (s l : Nat) : Nat := 50 * s + 2 * l + 1
/-- Lane l of In + the Out before, in call b of a string that starts at call s; lane j of that string. -/
def io (s b l : Nat) : List Nat := il (s + b) l :: if b = 0 then [] else [ol (s + b - 1) l]
def bl (s j : Nat) : List Nat := io s (j / 17) (j % 17)
namespace ReferenceRows
open Ex
def w2 (k : Nat) : Ex := pub (4 * k)
def wd (im : V) (s i : Nat) : Ex := view im (bl s (2 * i)) (bl s (2 * i + 1))
def out (im : V) (s i : Nat) : Ex := view im [ol s (2 * i)] [ol s (2 * i + 1)]
def sy4 (s j : Nat) : Ex := view SYM[j % 4]! (bl s (4 + j / 4)) []
def dot (s o n k : Nat) : Ex := .sum n fun j => wd ZE s (2 + (o + j)) * w2 (k + j)
def rng {α : Type} (n : Nat) (f : Nat → List α) : List α := (List.range n).flatMap f
def skip (n : Nat) : List (Option Ex) := .replicate n none
/-- Out of call c is the half of In of call c + 1 that word k names. -/
def prow (c k : Nat) : List (Option Ex) := rng 4 fun i => [some (view XB [ol c (2 * i), il (c + 1) (2 * i)] [ol c (2 * i + 1), il (c + 1) (2 * i + 1)] +
  w2 k * view XB [il (c + 1) (2 * i), il (c + 1) (8 + 2 * i)] [il (c + 1) (2 * i + 1), il (c + 1) (8 + (2 * i + 1))])]
variable (T : Tables)
/-- Columns have nc + 1 calls; hints start at h0; message i has nm i + 1 calls from ms i on; cl i is the last call of c_i. -/
def nc : Nat := (4 + T.ns / 4) / 17
def cs (q : Nat) : Nat := (nc T + 11) * q
def h0 : Nat := cs T 40
def nm (i : Nat) : Nat := (4 + 2 * [640, 316, 156, T.NP3, 1624 + T.DL, 876][i]!) / 17
def cl : Nat → Nat
  | 0 => h0 T + 48
  | i + 1 => cl i + 4 + nm T i + 1
def ms (i : Nat) : Nat := cl T (i - 1) + 4
def col (q : Nat) : Ex := view ZE [il (h0 T) (2 * q)] [il (h0 T) (2 * q + 1)] + .sum T.ns fun j => sy4 (cs T q) j * w2 (T.PC + 64 * T.NB * q + (8 + j))
def msg : Ex := Ex.sum 7008 (fun i => sy4 (ms T 6) i * pub (4 * i + 1)) + .sum 640 fun i => wd ZE (ms T 1) (2 + i) * pub (4 * (7008 + i) + 1)
def round (i : Nat) : List (Option Ex) := rng 3 (fun h => prow (cl T i + h) (44 + h)) ++
  (some (view (msk fun b => 32 ≤ b && b < 64) [il (cl T i + 3) 16] [] + cst (.ofNat ((0x9ff80703 + 4 * (i + 1)) * 2 ^ 32))) ::
  rng 4 fun k => [some (out (msk (· < 480 - 128 * k)) (cl T i + 3) k + w2 (4 * i + k))])
def nameW (t : Nat) : Nat := if t < 4 then 34 + 2 * t else if t = 4 then 28 else 42
def names (t : Nat) : List (Option Ex) := let s := cl T 6 + 4 + t; let g := if t / 2 = 1 then w2 32 else cst 1
  some (g * (out (msk (· ≠ 0)) s 0 + out (bitm 1) s 0 + cst 1 + w2 (nameW t))) :: some (g * (out XB s 1 + w2 (nameW t + 1))) ::
  skip (if t / 2 = 1 then 4 else 0)
def entE (n : Nat) : Ex := (entIx n).elim (cst 0) fun i => wd ZE (ms T 5) (2 + i)
def checks : List (Option Ex) := let X := tab T.m3 fun n => Xt (wt n) 1 10; let b48 := bitm 48
  [some (wd ZE (ms T 2) (2 + 63) + w2 33 + .sum 113 fun j => (if j < 106 then wd ZE (h0 T + 35) (4 + j) else wd ZE (h0 T + 4) (j - 106)) * w2 (1447 + j)),
  some (wd ZE (ms T 3) (2 + 31) + dot (ms T 2) 0 316 1560),
  some (Ex.sum T.NP3 (fun j => cst (ByteValidator.sum T.m3 fun n => X[n]![j]!) * wd ZE (ms T 4) (2 + j)) + dot (ms T 3) 0 156 1876),
  some (Ex.sum 1664 (fun n => entE T n * w2 (T.PAL + (n + 64) % 1664)) + gates (entE T) (fun n => w2 (T.PRC + n)) (fun i => w2 (T.PW + i)) +
    dot (ms T 4) 0 T.NP3 2032 + dot (ms T 5) 1624 T.DL T.PS),
  some (Ex.sum 1752 (fun i => (view b48 (bl (ms T 6) (4 + i)) [] + if i < 1624 then wd ZE (ms T 5) (2 + i) else cst 0) * w2 (T.PT + i)) +
    dot (ms T 5) 1624 T.DL T.PU)]
/-- The rows from number 40 on; none: not used. -/
def rest : List (Option Ex) := rng 20 (fun q => [some (view (msk (· % 64 < 16)) [il (h0 T) (4 * q)] [il (h0 T) (4 * q + 2)])]) ++
  (rng 40 (fun q => rng 10 (fun l => prow (cs T q + nc T + l) (47 + 10 * q + l)) ++ skip (if T.g.size % 4 = 0 then 1 else 2)) ++
  (rng 40 (fun q => rng 4 fun k => [some (out XB (cs T q + nc T + 10) k +
    .sum 25 fun j => w2 (447 + 25 * q + j) * wd XB (h0 T + 4) (7 + 4 * (q + j) + k))]) ++
  (rng 7 (fun i => round T i ++ skip (if i = 0 then 2 else 0)) ++ (rng 6 (names T) ++ checks T))))
def rows : List (Option Ex × Nat) := (List.range 40).map (fun q => (some (col T q), q)) ++ (rest T).zipIdx 40
/-- The sum of the lanes, shifted, is a constant. -/
abbrev Lk := List Nat × UInt64 × UInt64
def caps (s n : Nat) : List Lk := rng (n + 1) fun b => rng 8 fun l => [(io s b (17 + l), 0, 0)]
def seg (s n : Nat) : List Lk := (io s n 16, 56, 0x9F) :: caps s n
def link (s j c : Nat) : List Lk := rng 8 fun l => [(bl s (j + l) ++ [ol c l], 0, 0)]
def links : List Lk := rng 40 (fun q => seg (cs T q) (nc T) ++ rng 10 fun l => seg (cs T q + nc T + l + 1) 0) ++
  (seg (h0 T + 4) 30 ++ (seg (h0 T + 35) 13 ++ (link (h0 T + 35) 220 (h0 T + 4 + 30) ++
  (rng 7 (fun i => rng 2 (fun h => seg (cl T i + h + 1) 0) ++ caps (cl T i + 3) 0) ++
  (rng 6 (fun i => seg (ms T (i + 1)) (nm T i) ++ (seg (cl T (i + 1)) 0 ++ link (cl T (i + 1)) 8 (ms T (i + 1) + nm T i))) ++
  rng 6 fun t => rng 25 fun l => [(il (cl T 6 + 4 + t) l :: if l < 8 then bl (h0 T + 35) (8 + 8 * t + l) else [], 0,
    if l = 16 then 0x9f60000000000000 else 0)])))))
end ReferenceRows
namespace PFile
variable (P : PFile) (fw : Nat)
/-- Half h of the fixed rows. -/
def half (h : Nat) : List Nat × UInt64 := let q := P.fx[h / 2]!; let l := fun i => q.1.getD i NOL
  if h % 2 = 0 then ([l 0, l 1, l 4].filter (· ≠ NOL), q.2.lo) else ([l 2, l 3, l 5].filter (· ≠ NOL), q.2.hi)
def linked (L : List ReferenceRows.Lk) : Bool :=
  let ix := (2 * P.fx.size).fold (fun h _ (a : Array Nat) => a.setIfInBounds ((P.half h).1.headD NOL) h) (.replicate (50 * P.ncall) 0)
  L.all fun t => let h := ix[t.1.headD 0]!; let u := P.half h; h / 2 < P.fx.size && u.1.isPerm t.1 && u.2 >>> t.2.1 == t.2.2
def dg (d : Array Nat) (q : Wire) : Nat :=
  if q.t = 0 then if q.ln.all fun l => l = NOL || l < 2 ^ 19 then 1 else 256
  else if q.t = 1 then max (max (lmx q.xs (d[·]!)) (lmx q.ls (d[·.1]!))) (lmx q.ps fun u => d[u.1]! + d[u.2]!)
  else if key fw d.size q < 2 ^ 25 then 1 else 256
def degs : Array Nat := P.W.foldl (fun d q => d.push (dg fw d q)) #[]
/-- The rows agree with the reference at (x, w). -/
def agree (T : Tables) (x : Nat → Nat → F) (w : Nat → F) : Bool := let a := P.vals fw x w
  (ReferenceRows.rows T).all (fun z => z.1.all fun e => a[P.az[z.2]!]! == e.ev x w) && lsum P.ones (fun i => a[P.az[i]!]!) == (ReferenceRows.msg T).ev x w
/-- The tests that read no coin; rows below fa get no word of kind 5 of the approval. -/
def fixedOk (fa : Nat) (T : Tables) : Bool := (T.NPW == 113 && T.NP3 ≤ 1024 && ReferenceRows.cl T 6 + 10 ≤ P.ncall) && P.linked (ReferenceRows.links T) &&
  (P.degs fw).all (· ≤ 8) && (ReferenceRows.msg T).deg ≤ 8 &&
  (ReferenceRows.rows T).all fun z => z.2 < fa && z.2 < P.az.size && !P.one z.2 && z.1.all (·.deg ≤ 8)
end PFile
def xR (r : Coin) (l z : Nat) : F := r (Fin.ofNat _ (64 * l + z))
def wR (r : Coin) (k : Nat) : F := r (Fin.ofNat _ (2 ^ 25 + k))
def cut3 (w : Nat → F) (k : Nat) : F := if k % 4 = 3 then 0 else w k
def PFile.selfTest (P : PFile) (fw fa : Nat) (T : Tables) (r : Coin) : Bool := P.fixedOk fw fa T && P.agree fw T (xR r) (cut3 (wR r))
end ByteValidator
