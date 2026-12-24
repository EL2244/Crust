import Verifier.TranscriptChannel
/-! The final stage's binary forest, hashed by the verifier; the 5-ary forests of hidden layers (jobs). All trees of a forest have one depth. -/
namespace TerminalVerifier
/-- m trees of depth d, arity ar -/
structure Forest where (ar d m : Nat) deriving Inhabited
def Forest.n (t : Forest) : Nat := t.m * t.ar ^ t.d
def forest (ar : Nat) (key : String) : M Forest := do
  let l := (← lp).v key; need (l ≠ [] ∧ l.all (· = l.head!) ∧ l.head! ≤ 32) "forest"; return ⟨ar, l.head!, l.length⟩
/-- byte planes of 64 rows -/
def planes (L : Nat) (c : Array UInt64) : ByteArray := let n := (L + 7) / 8; ⟨.ofFn (n := n * c.size) fun j =>
  let g := j.1 / (64 * n); let m := min 64 (c.size - 64 * g); (c[64 * g + j % (64 * n) % m]! >>> (8 * (j % (64 * n) / m)).toUInt64).toUInt8⟩
def leaf (x : Nat) : Nat → D4 → List Dat → M D4
  | _, o, [] => pure o
  | j, o, m :: l => do leaf x 0 (← hash 4 l.length j x o m) l
def node (h x : Nat) (l r : D4) : M (Nat × D4) := (x / 2, ·) <$> hash 5 h 0 (x / 2) {} { l, r }
def sib (h : Nat) (a : Nat × D4) : M (Nat × D4) := do let s := D4.rd (← getB 256) 0; if a.1 % 2 = 0 then node h a.1 a.2 s else node h a.1 s a.2
def up (h : Nat) : List (Nat × D4) → M (List (Nat × D4))
  | [] => pure []
  | [a] => do return [← sib h a]
  | a :: b :: l => if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then do return (← node h a.1 a.2 b.2) :: (← up h l) else do return (← sib h a) :: (← up h (b :: l))
/-- n levels above height h -/
def ups : Nat → Nat → List (Nat × D4) → M (List (Nat × D4))
  | 0, _, l => pure l
  | n + 1, h, l => do ups n (h + 1) (← up (h + 1) l)
def nat (d : ByteArray) : Nat := d.data.foldr (fun x s => 256 * s + x.toNat) 0
def D4.nat (d : D4) : Nat := d.a.toNat + 2 ^ 64 * (d.b.toNat + 2 ^ 64 * (d.c.toNat + 2 ^ 64 * d.d.toNat))
def unnat (x : Nat) : D4 := ⟨x.toUInt64, (x / 2 ^ 64).toUInt64, (x / 2 ^ 128).toUInt64, (x / 2 ^ 192).toUInt64⟩
def grind (h z : Nat) (m : Dat) : Nat → Nat → M Nat
  | 0, _ => throw "node work"
  | f + 1, t => do let d ← hash 5 h 0 t {} m; if d.d.toNat >>> (64 - z) = 0 then pure d.nat else grind h z m f (t + 1)
/-- sorted tree: the node over a ≤ b at the least nonce with z top zero bits -/
def gnode (h z a b : Nat) : M Nat := grind h z { l := unnat a, r := unnat b } (64 <<< z) 0
def gap (h z s m d : Nat) : M Nat := do
  let neg ← get64 1; let hi ← golomb m; let g := hi <<< s + nat (← getB s)
  need (if neg = 1 then g ≤ d else d + g < 2 ^ 256) "gap range"; if neg = 1 then gnode h z (d - g) d else gnode h z d (d + g)
def near (c : Bool) : M UInt64 := if c then get64 1 else pure 0
/-- one sorted level: merge bit if the next digest is near, else sign and gap -/
def gup (h z s m : Nat) : List Nat → M (List Nat)
  | [] => pure []
  | [d] => do return [← gap h z s m d]
  | d :: e :: l => do
    if (← near ((e - d) >>> s < 58 * m)) = 1 then return (← gnode h z d e) :: (← gup h z s m l)
    else return (← gap h z s m d) :: (← gup h z s m (e :: l))
def gups (N : Nat) (zb : Nat → Nat) : Nat → Nat → List Nat → M (List Nat)
  | 0, _, c => pure c
  | f + 1, h, c => let n := N >>> h; do gups N zb f (h + 1) (← gup (h + 1) (zb (h + 1)) (249 - n.log2 - zb h) (693 <<< (7 + n.log2) / 1000 / (n + 1)) c.mergeSort)
def sorted (t : Forest) (p : LP) (lf : List (Nat × D4)) : M (List D4) := do
  let jb := p.i "jb"; need (jb + 4 ≤ min (p.i "Mx" 13) t.d ∧ p.i "gv" ≤ 10) "gst"
  let zb := fun h => if h > jb then min (p.i "gv") (p.i "gw" - 1 - (t.n >>> h - 1).log2) else 0
  let c ← gups t.n zb (t.d - jb) jb ((← ups jb 0 lf).map (·.2.nat))
  need (c.length ≤ t.m) "cap"; let u ← (List.range (t.m - c.length)).mapM fun _ => nat <$> getB (256 - zb t.d)
  need (u.mergeSort = u) "cap order"; return (c ++ u).mergeSort.map unnat
def places (n m : Nat) : Nat → Nat → M (List Nat)
  | 0, _ => pure []
  | q + 1, a => do let x := a + (← golomb m); need (x < n) "position"; return x :: (← places n m q (x + 1))
def rootOf (t : Forest) (lf : List (Nat × D4)) (i : Nat) : M D4 := do
  match ← ups t.d 0 (lf.filter (·.1 / 2 ^ t.d = i)) with
  | [] => (.rd · 0) <$> getB 256
  | [e] => pure e.2
  | _ => throw "paths"
def roots (t : Forest) (p : LP) (lf : List (Nat × D4)) : M (List D4) := if p.i "gst" = 1 then sorted t p lf else (List.range t.m).mapM (rootOf t lf)
/-- the final stage's first step: empty draw, positions, columns of r symbols, paths, roots named -/
def commitFin (t : Forest) (L r q : Nat) : M (Array Nat × Array (Array UInt64)) := do
  need ((L + 7) / 8 * r ≤ 1024 ∧ 0 < (L + 7) / 8 * r ∧ t.n ≤ 4294967296) "leaf length"; let _ ← chal "salt"
  let pos ← places t.n (max 1 (t.n / (q + 1) * 69 / 100)) q 0; let col ← pos.mapM fun _ => getS r L; let c ← get
  let lf ← (pos.zip col).mapM fun e => (e.1, ·) <$> leaf e.1 1 c.sid (blocks88 (planes L e.2))
  let p ← lp; let rt ← roots t p lf
  rt.zipIdx.forM fun e => name e.1 5 t.d.toUInt64 (e.2 * (1 - p.i "gst")).toUInt64
  return (pos.toArray, col.toArray)
/-- root of a hidden tree (numbers from jo: 0 or 256) = its cap job, for `opens` -/
def root (t : Forest) (jo : Nat) : M Job := do
  let p ← lp; dig { bits := 256 * t.m, tg := ← ktag 5 jo 0 } (if p.i "zk" = 0 then p.i "dz" else 0)
def nodes (t : Forest) (pos : Array Nat) : Nat := ((List.range t.d).map fun h => (pos.toList.map (· / t.ar ^ (h + 1))).eraseDups.length).sum
/-- the query draw: q positions, at most tn nodes (0: no cap), and the rest of the coins -/
def query (kind : String) (t : Forest) (q thr gx tn : Nat) : M (Array Nat × Xof) := do
  need (thr ≠ 0) "query"; let r := X.draw t.n q (← chal kind thr gx)
  need (r.1.size = q ∧ (tn = 0 ∨ nodes t r.1 ≤ tn)) "too many nodes"; return r
/-- jobs for cap, nodes, columns (of k bits, chained from iv), dummies up to tn; gives the columns' jobs -/
def opens (t : Forest) (cap : Job) (jo : Nat) (iv : Option ByteArray) (pos : Array Nat) (k tn : Nat) : M (Array Nat) := do
  let jc ← addJob cap; let mut nd : List ((Nat × Nat) × Nat) := []; let mut jl := #[]
  for x in pos do
    let mut par := jc; let mut off := 32 * (x / t.ar ^ t.d)
    for e in [0:t.d] do
      let h := t.d - e; let ix := x / t.ar ^ h
      match nd.lookup (h, ix) with
      | some o => par := o
      | none => par ← addJob { bits := 256 * t.ar, tg := ← ktag 3 (jo + h) ix, par, off }; nd := ((h, ix), par) :: nd
      off := 32 * (x / t.ar ^ (h - 1) % t.ar)
    jl := jl.push (← addJob { bits := k, tg := ← ktag 2 jo x, par, off, iv })
  for _ in [nd.length:tn] do let _ ← addJob { bits := 0, ob := 0, tg := ← ktag 6 0 0 }
  return jl
/-- after `enter`: the chain starts and names the generated system e -/
def index (pre e : ByteArray) : M Unit := do begin pre; nameTree (6 + 16 * (← get).ly) (p64 e (8 * e.size).toUInt64) 0
/-- after `opens`: go to the next layer, taking the jobs -/
def enter : M (Array Job) := modifyGet fun c => (c.jobs, { c with jobs := #[], mi := 0, ly := c.ly + 1 })
end TerminalVerifier
