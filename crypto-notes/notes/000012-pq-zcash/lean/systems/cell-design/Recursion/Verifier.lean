import Recursion.Program
import CircuitAlgebra.NodePrograms
/-! The verifier of a child's proof as a program: both hash modes, narrow and wide shapes, the pinned level and regions. -/
namespace Recursion.Prog
open TowerField RowChecker
structure Pin where (rho a mm : Nat) deriving Inhabited
/-- first block, number of blocks, address bits, and variables of the product lane (0 without it) -/
structure Region where (base blocks s e : Nat)
structure Sh extends Shape where
  pin : Option Pin
  region : Option Region
def lg (n : Nat) := if n ≤ 1 then 0 else (n - 1).log2 + 1
namespace Sh
variable (s : Sh)
def wide := s.k0 == 7
def keyed := s.bin != 1
def last := s.lv.size - 1
def pinned (l : Nat) := if l = s.last then s.pin else none
def pw := if s.lv.size = 1 then s.rows + 3 * s.zk.toNat else 3 <<< s.lv.back!.k
def k1 := s.nfin + s.pin.get!.rho - 1
def k2 := s.nfin + (3 <<< s.pin.get!.mm) - 1
def mp := max (lg (max s.k1 s.k2)) (s.m s.last)
end Sh
def context (s : String) : Leaf.Dg := let b := s.toList.map Char.toNat
  Leaf.cmp 0 b.length 43 (Leaf.ofL (unflat BlakeCompression.IV)) (Leaf.wordsOf b)
/-- the constants that tell the classes of keys apart -/
def classes : Array Leaf.Dg := let k := context "pq shielded test proof class"; (Array.range 1024).map fun i => Leaf.cmp 0 8 75 k [.ofNat 64 i]
/-- length and flags of block i of a keyed hash of n words -/
def lfk (i n : Nat) : Nat := let last := (n - 1) / 8
  (if i = last then 8 * (n - 8 * last) else 64) ||| (16 ||| (i % 16 == 0).toNat ||| 2 * (i == last || i % 16 == 15).toNat ||| 8 * (i == last && last < 16).toNat) <<< 32

/-- the state is the program and the next register; the context says whether the circuit that runs it is wide -/
abbrev B := ReaderT Bool (StateM (Array Op × Nat))
def emit (o : Op) : B Reg := modifyGet fun (p, r) => (r, (p.push o, r + o.outs))
def lin (ts : List (T × Reg)) (c : T := T.zero) : B Reg := emit (.lin ts c)
def cf (c : T) := lin [] c
def add (a b : Reg) := lin [(one, a), (one, b)]
def not (a : Reg) := lin [(one, a)] one
def scl (c : T) (a : Reg) := lin [(c, a)]
def pack (w : V) := lin [(one, w[0]!), (yT, w[1]!), (y2T, w[2]!)]
def packs (w : V) : B V := (chunks 3 w).mapM pack
def words (n : Nat) : B V := (Array.range n).mapM fun _ => emit .inp
def elem : B Reg := do pack (← words 3)
def dot (a b : V) (c : Reg := 0) : B Reg := (chunks 8 (a.zip b)).foldlM (fun c g => emit (.dot g.toList c)) c
def mulAdd (a b c : Reg) := emit (.dot [(a, b)] c)
def mul (a b : Reg) := mulAdd a b 0
def mulk (a b : Reg) := emit (.mulk a b)
def enf (ps : List (Reg × Reg)) (c : Reg) : B Unit := discard (emit (.enf ps c))
def eq (a b : Reg) : B Unit := discard (emit (.eq a b))
def div (a b : Reg) : B Reg := do let q ← elem; enf [(q, b)] a; pure q
def bits (w lo : Nat) : B V := do
  let b ← (rng lo (64 - lo)).mapM fun _ => do let b ← emit .inp; enf [(b, b)] b; pure b
  eq (← lin (b.zipIdx.toList.map fun (x, i) => (nT (2 ^ (lo + i)), x))) w; pure b
def pad12 (w : Array (Option Reg)) : List (Option Reg) := (List.range 12).map fun i => w.getD i (some 0)
/-- one compression; returns its first register -/
def callAt (t : Reg) (lf : Nat) (w : Array (Option Reg)) : B Reg := do emit (.call t (← cf (nT (lf ||| 1 <<< 56))) (pad12 w) [] false)
def call (t lf : Nat) (w : Array (Option Reg)) : B Reg := do callAt (← cf (nT t)) lf w
/-- length and flags of a keyed hash of one full block -/
def full : Nat := 64 ||| 27 <<< 32
/-- a 64-byte output block -/
def xof (t : Reg) (lf : Nat) (w : V) : B V := do
  let r ← emit (.call t (← cf (nT (lf ||| (if ← read then 1 else 129) <<< 56))) (pad12 (w.map some)) [] true); pure (rng (r + 12) 8)
/-- a binary node: cur is the child that the bit b names -/
def node (t : Reg) (lf : Nat) (k cur : V) (b : Reg) : B V := do
  let ctl ← lin [(fmul (nT 60) (nT (2 ^ 57)), b)] (nT (lf ||| 1 <<< 56 ||| 12 <<< 57))
  pure (rng ((← emit (.call t ctl ((k.map some).toList ++ .replicate 8 none) cur.toList false)) + 12) 4)
/-- a ternary node: cur is child e1 + 2 e2 -/
def node3 (t : Reg) (cur : V) (e1 e2 : Reg) : B Reg := do
  emit (.call t (← lin [(fmul (nT 15) (nT (2 ^ 57)), e1), (fmul (nT 51) (nT (2 ^ 57)), e2)] (nT (full ||| 1 <<< 56 ||| 3 <<< 57))) (.replicate 12 none) cur.toList false)
def consts (d : Leaf.Dg) : B V := d.l.toArray.mapM fun x => cf (kT x)
def kx (k : V) (i : Nat) : B V := (k.zip classes[i]!.l.toArray).mapM fun (a, c) => lin [(one, a)] (kT c)
def parents (k : V) : Nat → Array V → Bool → B V
  | 0, cv, _ => pure cv[0]!
  | f+1, cv, root => if cv.size = 1 then pure cv[0]! else do
    let h := 2 ^ (lg cv.size - 1); let a ← parents k f (cv.extract 0 h) false; let b ← parents k f (cv.extract h) false
    pure (rng ((← call 0 (64 ||| (20 ||| 8 * root.toNat) <<< 32) ((k ++ a ++ b).map some)) + 12) 4)
/-- a keyed hash under a named key: the message words and the digest -/
def kh (net dom : String) (m : Array (Option Reg)) : B (V × V) := do
  let k ← consts (Cell.kd ⟨net, 0, 0, 0, 0, fun _ => 0⟩ dom); let mut s := k; let mut o : V := #[]; let mut cv : Array V := #[]; let n := (m.size + 7) / 8
  for i in [0:n] do
    let r ← call (i / 16) (lfk i m.size) (s.map some ++ m.extract (8 * i) (8 * i + 8)); o := o ++ rng (r + 4) 8; s := rng (r + 12) 4
    if i % 16 = 15 || i + 1 = n then cv := cv.push s; s := k
  pure (o.extract 0 m.size, ← parents k 8 cv true)

/-- In the keyed-data mode, key holds the tweak of the transcript and tree that of the trees; at' is the tweak of the last call. -/
structure Tr where
  (st key tree : V)
  (keyed : Bool := false) (at' : Reg := 0) (sealing : V := #[])
  (last : V := #[]) (lf : Nat := 0) (n : Nat := 0) (x : Nat := 0)
/-- how a proof's keys depend on its place: a tag word with the rank and then reg, a tag word with the level, or tweaks -/
inductive Kdf | tagged | level | tweaks
/-- the transcript of a proof (tag 1) or of a fold (tag 6) -/
def derive (kdf : Kdf) (tag name : Nat) (reg : V) (rank : Reg) : B Tr := do
  let keys (m : V) : B Tr := do
    let k ← xof 0 (8 * m.size ||| 75 <<< 32) ((← consts (context "pq shielded test proof keys")) ++ m); pure { st := reg, key := k.extract 4, tree := k.extract 0 4 }
  match kdf with
  | .tagged => keys (#[← lin [(nT 4096, rank)] (nT (tag <<< 54 ||| (tag == 1).toNat <<< 40 ||| name <<< 32))] ++ reg)
  | .level => keys #[← lin [(nT (2 ^ 28), rank)] (nT (tag <<< 54 ||| name <<< 32))]
  | .tweaks => do
    let b ← lin [(nT (2 ^ 46), rank)] (nT (name <<< 42)); pure { st := reg, key := #[← lin [(one, b)] (nT ((if tag = 1 then 5 else 6) <<< 54))], tree := #[b], keyed := true, lf := full }
abbrev BT := StateT Tr B
def step (m : Array (Option Reg)) : BT V := do
  let tr ← get
  if tr.keyed then
    let t ← lin [(one, tr.key[0]!)] (nT tr.n); let r ← callAt t full (tr.st.map some ++ m)
    set { tr with st := rng (r + 12) 4, last := rng r 12, at' := t, n := tr.n + 1, x := 0 }; return rng (r + 4) m.size
  let all := tr.st.map some ++ m; let mut s ← kx tr.key (tr.n + 1); let mut o : V := #[]; let mut r := 0; let n := (all.size + 7) / 8
  for b in [0:n] do
    r ← call 0 (lfk b all.size) (s.map some ++ all.extract (8 * b) (8 * b + 8)); o := o ++ rng (r + 4) 8; s := rng (r + 12) 4
  set { tr with st := s, last := rng r 12, lf := lfk (n - 1) all.size, n := tr.n + 1, x := 0 }; pure (o.extract 4 all.size)
def absorb (m : Array (Option Reg)) : BT V := do (chunks (if (← get).keyed then 8 else 124) m).flatMapM step
def fresh (n : Nat) : BT V := absorb (.replicate n none)
def wired (w : V) : BT Unit := discard (absorb (w.map some))
/-- the counter of the next output block of the last call -/
def nextBlock : BT Reg := do modify fun t => { t with x := t.x + 1 }; let t ← get; lin [(one, t.at')] (nT (if t.keyed then t.x <<< 30 else t.x))
def elems (n : Nat) : BT V := do packs (← fresh (3 * n))
def chal : BT Reg := do pack (← get).st
def squeeze (n : Nat) : BT V := do
  let mut w := (← get).st
  for _ in [0:(n + 3) / 8] do let c ← nextBlock; let t ← get; w := w ++ (← xof c t.lf t.last)
  pure w
def more : BT V := do let c ← nextBlock; let t ← get; pure (rng ((← callAt c t.lf (t.last.map some)) + 12) 4)

def powers (g : Reg) (n : Nat) : B V := (rng 1 (n - 1)).foldlM (fun p i => do pure (p.push (← mul p[i]! g))) #[1, g]
def squares (g : Reg) (n : Nat) : B V := (rng 0 n).foldlM (fun p i => do pure (p.push (← mul p[i]! p[i]!))) #[g]
/-- g, g^2 + g, and so on: n values -/
def subspace (g : Reg) (n : Nat) : B V := (rng 0 (n - 1)).foldlM (fun p i => do pure (p.push (← mulAdd p[i]! p[i]! p[i]!))) #[g]
def fold (v r : V) : B Reg := do
  let v ← r.foldlM (fun v x => (chunks 2 v).mapM fun p => do if p.size = 2 then mulAdd x (← add p[0]! p[1]!) p[0]! else mulAdd x p[0]! p[0]!) v
  pure v.back!
def prod (v : V) : B Reg := if v.isEmpty then pure 1 else (v.extract 1).foldlM (m := B) mul v[0]!
def eqAt (r : V) (i : Nat) : B Reg := do prod (← r.zipIdx.mapM fun (x, b) => if i.testBit b then pure x else not x)
def eqPad (a r : V) : B V := r.zipIdx.mapM fun (x, i) => lin [(one, x), (one, a.getD i 0)] one
def eqTab (r : V) (n : Nat) : B V := r.zipIdx.reverse.foldlM (fun t (x, b) => do
  let u ← t.flatMapM fun e => do let p ← (if b + 1 = r.size then pure x else mul e x); pure #[← add e p, p]
  pure (u.extract 0 ((n + 2 ^ b - 1) >>> b))) #[1]
def mle (v r : V) : B Reg := do
  let v ← (chunks 3 r).foldlM (fun v x => do
    if v.size ≤ 8 then pure #[← fold v x] else do let e ← eqTab x (2 ^ x.size); (chunks e.size v).mapM fun g => dot g e) v
  pure v.back!
def horner (v : V) (g : Reg) : B Reg := v.pop.reverse.foldlM (fun a x => mulAdd a g x) v.back!
/-- tables of products of the values s, three at a time -/
def tens (s : V) (mul : Reg → Reg → B Reg) : B (Array V) := (chunks 3 s).mapM fun g =>
  g.foldlM (fun t x => do pure (t ++ (← t.zipIdx.mapM fun (y, i) => if i = 0 then pure x else mul y x))) #[1]
def tfold (v : V) (tb : Array V) : B Reg := do
  pure (← tb.foldlM (fun v t => (chunks t.size v).mapM fun g => dot (g.extract 1) (t.extract 1) g[0]!) v).back!
/-- a sumcheck round: the challenge and the new claim -/
def round (t : Reg) : BT (Reg × Reg) := do
  let m ← elems 2; let r ← chal; let u ← mulAdd r m[1]! (← add t m[1]!); pure (r, ← mulAdd r u m[0]!)
def rounds (n : Nat) (t : Reg) : BT (V × Reg) := (rng 0 n).foldlM (fun (r, t) _ => do let (y, u) ← round t; pure (r.push y, u)) (#[], t)
/-- a round of degree n against the weight r: challenge, weights of the message, new claim -/
def wround (n : Nat) (r t : Reg) : BT (Reg × V × Reg) := do
  let m ← elems n; let x ← chal; let w ← ((← powers x n).extract 1).mapM fun y => (add y r : B Reg); pure (x, w, ← dot w m t)

/-- a leaf, its path, and block j of the hash over the tops of the level's trees -/
def openLeaf (l w d j t : Nat) (b : V) (key : Array V) (chain : V) : B (V × V) := do
  let ix ← lin (b.zipIdx.toList.map fun (x, i) => (nT (2 ^ i), x)) (nT (l <<< 40 ||| j <<< d))
  let mut data : V := #[]; let mut cur := key[0]!
  for s in [0:w / 8 + 1] do
    let r ← call 0 (lfk s (w + 1)) (cur.map some ++ (rng (8 * s) 8).map fun i => if i < w then none else if i = w then some ix else some 0)
    data := data ++ rng (r + 4) 8; cur := rng (r + 12) 4
  for o in [0:d] do cur ← if o + 1 < d then node 0 full key[o + 1]! cur b[o]! else node (← cf (nT (j / 16))) (lfk j (8 * t)) chain cur b[o]!
  pure (data.extract 0 w, cur)
/-- family 5: kind (1 leaf, 2 node, 3 root), code level, step and index; base adds the level and the geometry -/
def place (kind l step idx : Nat) : Nat := 5 <<< 54 ||| kind <<< 40 ||| l <<< 37 ||| step <<< 30 ||| idx
/-- The keyed-data mode: a chain over the leaf, its seal, two ternary nodes for three bits, then binary nodes. -/
def openKeyed (ternary : Bool) (l w d j : Nat) (b : V) (base : Reg) (sealing chain : V) : B (V × V) := do
  let at' (t s : Nat) := lin ((one, base) :: (List.range' s (d - s)).map fun i => (nT (2 ^ (i - s)), b[i]!)) (nT (t ||| j <<< (d - s)))
  let mut data : V := #[]; let mut cur : V := #[]
  for s in [0:max ((w - 4 + 7) / 8) 1] do
    let r ← callAt (← at' (place 1 l s 0) 0) full ((rng 0 12).map fun i => if i < 4 && s > 0 then some cur[i]! else if 8 * s + i < w then none else some 0)
    data := data ++ (rng r 12).extract (if s = 0 then 0 else 4); cur := rng (r + 12) 4
  if l = 0 && !sealing.isEmpty then
    let r ← callAt (← at' (place 1 l 127 0) 0) full (.replicate 12 none)
    let ts ← (rng 0 4).mapM fun q => lin [(one, r + q), (one, cur[q]!), (one, sealing[11 + q]!)]
    enf ((← (rng 0 8).mapM fun k => pack (sealing.extract k)).zip (rng (r + 4) 8)).toList (← pack ts); enf ((sealing.extract 3 11).zip (rng (r + 4) 8)).toList ts[3]!
    cur := rng (r + 12) 4
  let nt := if ternary then d / 3 else 0
  for s in [0:nt] do
    let (b0, b1, b2) := (b[3 * s]!, b[3 * s + 1]!, b[3 * s + 2]!)
    let p ← mulk b2 b1; let e2 ← add b2 p; let q ← mulk b0 e2; let f1 ← lin [(one, b1), (one, p), (one, q)]; let t ← at' (place 2 l (4 * s) 0) (3 * s + 3)
    let r ← node3 (← lin [(one, t), (nT (2 ^ 30), f1), (nT (2 ^ 31), p)]) cur (← add b0 q) e2
    enf [(p, ← pack (rng (r + 8) 3))] 0; enf [(p, r + 11)] 0
    cur := rng ((← node3 (← lin [(one, t)] (nT (3 <<< 30))) (rng (r + 12) 4) f1 p) + 12) 4
  for o in [3 * nt + 1:d + 1] do
    cur ← if o = d then node (← lin [(one, base)] (nT (place 3 l 0 j))) full chain cur b[o - 1]! else node (← at' (place 2 l (4 * (o - 1 - 2 * nt)) 0) o) full #[0, 0, 0, 0] cur b[o - 1]!
  pure (data.extract 0 w, cur)
def closeKeyed (ternary : Bool) (l d : Nat) (base : Reg) (tops : Array V) : B V :=
  if !ternary || d % 3 != 0 then pure tops.back! else
    (chunks 2 (tops.extract 1)).zipIdx.foldlM (fun cur (p, i) => do pure (rng ((← callAt (← lin [(one, base)] (nT (place 3 l 0 i))) full ((cur ++ p.flatten).map some)) + 12) 4)) tops[0]!
structure Opened where
  (rp fin seeds g1 g2 ri ra gam : V := #[])
  qs : Array (Array V × V × Nat) := #[]
  col : Array (V × V) := #[]
def opening (sh : Sh) (t : Reg) (root comb : V) : BT (Opened × Reg) := do
  let mk0 := (← get).tree; let ks ← (rng 0 24).mapM fun i => (kx mk0 i : B V)
  let mk ← if sh.keyed then pure #[0, 0, 0, 0] else kx mk0 31
  let mut o : Opened := {}; let mut t := t; let mut root := root; let mut comb := comb
  for l in [0:sh.lv.size] do
    let lv := sh.lv[l]!; let m := sh.m l; let inner := l < sh.last; let pn := sh.pinned l
    let mut vs : V := #[]; let mut pts : Array V := #[]; let mut nroot : V := #[]; let mut ze : V := #[]; let mut io : V := #[]; let mut nw := 3 * sh.nfin
    if inner then
      nroot ← fresh 4
      if let some p := sh.pinned (l + 1) then o := { o with seeds := ← squeeze (2 * p.rho) }; nw := sh.k1
      else pts := #[← subspace (← chal) m]; nw := 3
    else if let some p := pn then
      let (r, u) ← rounds p.mm t; t := u; io ← r.mapM fun x => (not x : B Reg); o := { o with rp := o.rp ++ r, fin := ← elems (sh.nfin >>> p.mm) }
      let z := (← get).st; enf [(z[2]!, ← emit .inp)] 1; ze ← subspace (← pack z) (max 2 (sh.mp - p.mm)); nw := sh.k2
    let wv := (← fresh (nw + 1)).pop
    if let some p := pn then
      let tb ← tens ze mul; let top := (wv.zipIdx.filter fun (_, i) => (i + 1) % 2 ^ p.mm = 0).map (·.1)
      let a ← tfold top tb; let b ← tfold o.fin tb; enf [(a, ← prod io)] b
      io ← io.mapM fun x => (div 1 x : B Reg); o := { o with g2 := wv }; ze := ze.set! 1 (← add ze[1]! ze[0]!)
    else if (sh.pinned (l + 1)).isSome then o := { o with g1 := wv }
    else if inner then vs ← packs wv else o := { o with fin := ← packs wv }
    let n := (lv.g + lv.t * lv.d + 63) / 64; let w ← squeeze (n + 3)
    let bs ← (rng 0 n).flatMapM fun i => (bits w[i]! (if i = 0 then lv.g else 0) : B V); let g ← pack (w.extract n)
    let width := if l = 0 then sh.rows + 3 * sh.zk.toNat + (if sh.keyed then 0 else sh.ns) else 3 <<< lv.k; let mut roots : Array V := #[]; let mut chain := mk
    for j in [0:lv.t] do
      let b := bs.extract (j * lv.d) (j * lv.d + lv.d)
      let (data, rt) ← if sh.keyed then openKeyed (sh.bin == 0) l width lv.d j b mk0[0]! (← get).sealing chain else openLeaf l width lv.d j lv.t b ks chain
      if sh.keyed then roots := roots.push rt; chain := rt
      else if j % 16 = 15 || j + 1 = lv.t then roots := roots.push rt; chain := mk else chain := rt
      let nk := if l = 0 then data.size - 3 * sh.zk.toNat else 0
      let v ← dot comb (data.extract 0 nk ++ (← packs (data.extract nk)))
      let s ← (rng 0 (if pn.isSome then sh.mp else m)).mapM fun s => (lin ((List.range' s (lv.d - s)).map fun i => (cantor[i - s]!, b[i]!)) (omega ((j <<< lv.d) >>> s)) : B Reg)
      if let some p := pn then
        let u ← prod (← (io.zip s).mapM fun (a, b) => (add a b : B Reg)); let e ← words 3
        enf [(u, v), (e[1]!, ze[0]!), (e[2]!, ze[1]!)] e[0]!
        let y ← add (← mulk s[p.mm]! e[2]!) e[1]!; let y ← add (← mulk s[p.mm]! y) e[0]!
        vs := vs.push (← pack #[0, y, 0]); o := { o with col := o.col.push (data, s) }
      else vs := vs.push v; pts := pts.push s
    let cur ← if sh.keyed then closeKeyed (sh.bin == 0) l lv.d mk0[0]! roots else parents mk 8 roots true
    for i in [0:4] do eq cur[i]! root[i]!
    root := nroot
    let g ← powers g vs.size; t ← dot vs (g.extract 1) t
    if let some p := pn then
      let (ri, u) ← rounds (lg sh.pw) t; let (ra, u) ← rounds (sh.mp - p.mm) u; t := u
      o := { o with gam := g, ri, ra, rp := o.rp ++ ra.extract 0 (m - p.mm) }
    else
      let k := if inner then sh.lv[l + 1]!.k else m; let (r, u) ← rounds k t; t := u
      o := { o with qs := o.qs.push (pts, g, o.rp.size), rp := o.rp ++ r }
      if inner then comb ← eqTab r (2 ^ k) else o := { o with ra := r }
  pure (o, t)
def closing (sh : Sh) (o : Opened) (wt t : Reg) : B Unit := do
  let kapf (r : V) : B V := r.mapM fun x => do div (← not x) x
  let kap ← if o.qs.isEmpty then pure #[] else kapf o.rp
  let mut acc := 0
  for l in [0:o.qs.size] do
    let (pts, g, off) := o.qs[l]!
    let e ← pts.mapM fun s => do prod (← (s.zip (kap.extract off)).mapM fun (a, b) => add a b)
    acc ← (o.rp.extract off (if l + 1 < o.qs.size then o.qs[l + 1]!.2.2 else o.rp.size)).foldlM (m := B) mul (← dot e (g.extract 1) acc)
  let mut wt ← add wt acc; let fe ← mle o.fin o.ra
  let some p := sh.pin | enf [(fe, wt)] t
  if sh.mp > sh.m sh.last then wt ← mulAdd wt o.ra.back! wt
  let ki ← kapf o.ri; let ka ← kapf o.ra; let mu := 2 ^ p.mm; let n := max sh.k1 sh.k2
  let ei ← eqTab o.ri sh.pw; let ea ← eqTab o.ra ((n + mu - 1) / mu)
  let cj ← ((chunks 2 o.seeds).extract 0 p.rho).mapM fun s => do
    let mut u := s[0]!; let mut a := s[1]!
    for (k, b) in ki.zipIdx do
      if b > 0 then a ← mulk a a
      u ← mul u (← add k a)
    pure u
  let gp ← (rng 0 n).mapM fun i => pack #[o.g1.getD i 0, o.g2.getD i 0, 0]
  let comb (v : V) : B V := (rng 0 (min mu v.size)).mapM fun i => dot ((v.zipIdx.filter fun (_, j) => j % mu = i).map (·.1)) ea
  let cj ← comb cj; let gp ← comb gp
  let e ← (o.col.zip (o.gam.extract 1)).mapM fun ((u, s), g) => do
    let tb ← tens (s.extract 0 p.mm) mulk; let u ← dot u ei; let a ← tfold cj tb; let b ← tfold gp tb
    let f ← ((s.extract p.mm).zip ka).mapM fun (a, b) => add b a
    let x ← mulAdd u a b; pure (x, ← prod (f.push g))
  let e ← dot (e.map (·.1)) (e.map (·.2)); let pa ← prod o.ra; let pi ← prod o.ri
  enf [(← dot #[e, fe] #[pa, wt], pi)] t

structure Front where
  (t z s6 : Reg) (ap mu xz gp ub lag : V)
def theta : Array Nat := #[0xb78381df676d4d1b, 0xfd6b7ae67ee16d1b, 0xb91a0f2e9713ec10, 0xb91a0f2e9713ec11]
def rv : Array Nat := #[0xa181e7d66f5ff795, 0xb973d466f5c9d0ca, 0x5eed70a1716ac784, 0x461f4311ebfce0da]
/-- a round of a zerocheck against the weight r -/
def zround (r t : Reg) : BT (Reg × V × Reg) := do
  let m ← elems 2; let x ← chal; let w := #[← add r x, ← mulAdd x x r]; pure (x, w, ← dot w m t)
/-- the front end for a wide child -/
def wideFront (sh : Sh) : BT Front := do
  let (ln, lt) := (sh.lanes, sh.nb - 11)
  let th ← squares (← chal) 19; let p ← pack (← more); let ks := (← more) ++ (← more)
  let sq ← squares p (sh.nb + 2); let r := (← (rng 3 3).mapM fun b => (cf (fixedR b) : B Reg)) ++ sq.pop; let mu ← powers sq.back! (ln + 1)
  let mut tg := 0; let mut xz : V := #[]
  for rb in r do let (x, _, u) ← zround rb tg; tg := u; xz := xz.push x
  let y ← elems 7; let y := y.push (← y.foldlM (fun s e => do let s ← add s e; mul s s) 0)
  let g ← powers (← chal) 7; let h255 ← dot (y.extract 1) (g.extract 1) y[0]!; let h ← elems 765
  let s ← subspace (← chal) 10; discard (div 1 s[8]!)
  let mut h := (h.extract 0 255).push h255 ++ h.extract 255
  for x in chunks 3 s do h ← (do let e := (← tens x mul)[0]!; (chunks e.size h).mapM fun q => dot (q.extract 1) (e.extract 1) q[0]! : B V)
  let lag ← (rng 0 256).mapM fun d => (do div s[8]! (← lin [(one, s[0]!)] (omega d)) : B Reg)
  let mut t := h.back!; let mut xs : V := #[]
  for _ in [0:lt + 15] do
    let m ← elems 3; let x ← chal; let u ← mulAdd x m[2]! m[1]!; let u ← mulAdd x u (← lin [(one, t), (one, m[1]!), (one, m[2]!)])
    t ← mulAdd x u m[0]!; xs := xs.push x
  let gp := (xs.extract (lt + 1)).reverse; let ub := #[xs[lt]!] ++ xs.extract 0 lt
  let pt ← (#[gp[6]!, ub[0]!] ++ gp.extract 10 ++ ub.extract 1).mapM fun x => (not x : B Reg)
  let kp ← ks.mapM fun k => ((rng 0 (pt.size + 6)).foldlM (fun v i => do pure (v.push (← mulk v[i]! v[i]!))) #[k] : B V)
  let ej ← eqTab (gp.extract 7 10) 6; let mut om := 0
  let xp (s j : Nat) := (List.range j).foldl (fun a _ => fmul a a) (nT (2 ^ s))
  for j in (List.range 8).reverse do
    let u ← eqTab (th.extract j (j + 3)) 8; let tau ← eqTab (th.extract (j + 3) (j + 5)) 4
    let f ← (rng 0 8).mapM fun b => (do prod ((← (pt.zip (kp[b]!.extract j)).mapM fun (x, k) => add x k).push u[b]!) : B Reg)
    let q ← (rng 0 6).mapM fun b => (lin [(one, f[b]!), (one, f[6]!), (xp (5 - b) j, f[7]!)] : B Reg)
    let a ← dot ej q; let b ← mle lag (th.extract (j + 5) (j + 13))
    let v ← prod (#[a, b] ++ (← (rng 0 6).mapM fun i => (lin [(fadd one (xp (2 ^ i) j), gp[i]!)] one : B Reg)))
    om ← dot #[v, om] #[← lin ((theta.map nT).zip tau).toList, g[1]!]
  let ev ← elems (5 + 2 * ln); enf [(om, ← mulAdd ev[0]! ev[1]! ev[2]!)] t
  let ap ← powers (← chal) (6 + 3 * ln); let a := ap[6 + 3 * ln]!
  let mu ← mu.zipIdx.mapM fun (m, i) => (if i = 0 then pure a else mul m a : B Reg)
  t ← dot #[ev[0]!, ev[1]!, tg] #[ap[1]!, ap[2]!, a] ev[2]!
  for q in [1:ln + 2] do t ← dot #[ev[2 * q + 1]!, ev[2 * q + 2]!] #[← mulAdd mu[q]! ev[2 * q + 2]! ap[3 * q]!, ap[3 * q + 1]!] t
  pure ⟨t, 0, 0, ap, mu, xz.extract 0 3 ++ xz, gp.extract 6 ++ gp.extract 0 6, ub, lag⟩
/-- the weight of the ring switch for a wide child -/
def ring (f : Front) (uw sg rw : V) : B Reg := do
  let mut r ← rw.mapM fun _ => elem; let mut a := 0; let u ← (uw ++ f.ub).mapM not
  for j in (List.range 64).reverse do
    if j < 63 then r ← (r.zip rw).mapM fun (x, y) => if j > 0 then mul x x else do enf [(x, x)] y; pure y
    let g ← (u.zip (r.extract 0 9 ++ r.extract 19)).mapM fun (x, y) => add x y
    let k (i : Nat) := lin [(nT (rv[i]! ^^^ rv[i + 1]!), r[10]!)] (nT rv[i]!)
    let v0 ← k 0; let b ← mulAdd r[11]! (← add v0 (← k 2)) v0; let c ← mle f.lag (#[r[9]!] ++ r.extract 12 19)
    a ← dot #[← prod (g ++ #[b, c]), a] #[sg[j / 32]!, a]
  pure a
structure RegionClaims where
  (x y v3 lane row v4 : V)
def regionClaims (q : Region) (ap : V) (o : Nat) (xz xq rl rs : V) (v1 t : Reg) : B (RegionClaims × Reg) := do
  let v3 ← words 3; let mut all := 1; let mut lt : V := #[0, 0]; let mut u ← pack v3
  for b in [0:rs.size] do
    let p1 ← mul xz[8 + b]! rs[b]!; let e ← lin [(one, xz[8 + b]!), (one, rs[b]!)] one; let p0 ← add e p1
    if b ≥ q.s then u ← mul u p0
    lt ← (lt.zip #[q.base, q.base + q.blocks]).mapM fun (l, n) => if n.testBit b then dot #[p0, p1] #[all, l] else mul p0 l
    all ← mul all e
  let t ← mulAdd v1 (← lin [(one, all), (one, lt[0]!), (one, lt[1]!)]) (← add t u)
  let c : RegionClaims := ⟨xz.extract 0 (8 + q.s), rl ++ rs.extract 0 q.s, v3, #[], #[], #[]⟩
  if q.e = 0 then return (c, t)
  let n ← #[1, 2, 4, 8].mapM fun b => not ap[b]!; let p ← (#[1, 2, 4, 8].zip n).mapM fun (b, n) => div ap[b]! n; let v4 ← words 3
  let k ← prod (#[ap[o]!] ++ n ++ (← (rs.extract q.s).mapM not))
  pure ({ c with lane := xq.extract 4 10, row := p ++ xq.extract 0 4 ++ xq.extract 10, v4 }, ← mulAdd k (← pack v4) t)
structure Claims where
  (a1 a2 z s6 : Reg) (xw rl s v1 coef xg rw v2 st : V)
  region : Option RegionClaims
/-- the places of the pads in order -/
def padPos (i : Nat) : Nat := if i < 31 then 97 + i else if i < 96 then 160 + i else 159 - i
def verifyT (sh : Sh) (x : V) : BT Claims := do
  let (nb, ln, k0, lo, zk) := (sh.nb, sh.lanes, sh.k0, sh.lo, sh.zk); let xe := sh.region.elim 0 (·.e)
  -- (true, w): the next pad enters with weight w; (false, r): everything so far is scaled by r
  let mut ops : Array (Bool × Reg) := #[]
  let xs := #[1] ++ x; wired xs
  let h ← fresh (4 + if sh.ns = 0 then 0 else if sh.keyed then 15 else sh.rows + 2 + sh.ns); let root := h.extract 0 4; let ha := h.extract 4
  modify fun t => { t with sealing := ha }
  let mut ww : V := #[]; let mut xq : V := #[]; let mut g16 := 0; let mut n2w := 0; let mut f : Front := ⟨0, 0, 0, #[], #[], #[], #[], #[], #[]⟩
  if sh.wide then f ← wideFront sh else
    let mut r : V ← (rng 0 6).mapM fun b => (cf (fixedR b) : B Reg); let mut p ← chal; let mut c2 := 0
    if xe > 0 then
      let mut t := 0; let mut x1 : V := #[]
      for b in [0:xe] do
        let (y, w, u) ← wround 5 p t; t := u; ww := ww ++ w; x1 := x1.push y
        if b + 1 < xe then p ← mul p p
      let v ← elems 10; let gr ← squares (← chal) 4
      let a ← prod #[v[0]!, v[2]!, v[4]!, v[6]!]; let b ← prod #[v[1]!, v[3]!, v[5]!, v[7]!]; t ← dot #[a, b] #[v[8]!, v[9]!] t
      let a ← fold (v.extract 0 8) (gr.extract 0 3); let b ← fold (v.extract 8) (gr.extract 0 1)
      c2 ← dot #[gr[3]!, gr[4]!] #[← add a b, t] a; g16 := gr[4]!; let ex := xe - (nb + 2)
      for rb in gr.pop ++ x1.extract 0 ex do let (y, w, u) ← wround 8 rb c2; c2 := u; ww := ww ++ w; xq := xq.push y
      p := xq.back!; r := r ++ x1.extract ex
    let sq ← squares p (nb + 8 - r.size); r := r ++ sq.pop
    let mu ← powers sq.back! (ln + 1 + (min xe 1)); n2w := ww.size
    let rc ← elems 63; let z ← chal; let zp ← squares z 6
    let s6 ← lin [(one, zp[6]!), (one, zp[4]!), (one, zp[2]!), (one, z)]; discard (div 1 s6)
    let mut t ← mul (← horner rc z) s6; let mut xz : V := #[]
    if xe > 0 then t ← mulAdd mu[ln + 2]! c2 t
    for rb in r do
      if xz.size ≥ 6 && xe > 0 && xq.size < xe + 4 then
        let (y, w, u) ← wround 8 rb t; t := u; ww := ww ++ w.extract 2; xq := xq.push y; xz := xz.push y; ops := ops ++ #[(true, w[0]!), (true, w[1]!)]
      else let (y, w, u) ← zround rb t; t := u; xz := xz.push y; ops := ops ++ w.map (true, ·)
    let mut l1 := 0
    if zk then let m ← elems 2; l1 ← chal; t ← mulAdd l1 (← mulAdd l1 m[1]! m[0]!) t; ops := ops ++ #[(true, l1), (true, ← mul l1 l1)]
    let nx := 9 * min xe 1; let ev ← elems (4 + 2 * ln + nx); let ap ← powers (← chal) (5 + 3 * ln + nx)
    if xe > 0 then
      let v := ev.extract (4 + 2 * ln); let g ← prod (← (rng 0 4).mapM fun j => (mulAdd v[2 * j]! v[2 * j + 1]! v[8]! : B Reg))
      t ← dot (v.push g) ((ap.extract (6 + 3 * ln)).push mu[ln + 2]!) t
    for q in [0:ln + 2] do
      let (ca, cb) := if q = 0 then (1, 2) else (3 * q, 3 * q + 1)
      let u ← if q = 0 then add ev[1]! ap[ca]! else mulAdd mu[q]! ev[2 * q + 1]! ap[ca]!
      t ← dot #[ev[2 * q]!, ev[2 * q + 1]!] #[u, ap[cb]!] t
      if zk then for i in [ca, cb] do ops := ops.push (true, ← mul l1 ap[i]!)
    f := ⟨t, z, s6, ap, mu, xz, xz.extract 0 8, #[], #[]⟩
  let (ap, mu, xz) := (f.ap, f.mu, f.xz)
  let mut t ← mulAdd (← fold xs (xz.extract 0 3)) ap[5 + 3 * ln]! f.t
  let e ← eqTab (xz.extract 3 6) 8; let mut coef : V := Array.replicate 32 0
  for l in [0:ln] do coef := coef.set! (4 * l) ap[3 * l + 3]! |>.set! (4 * l + 1) ap[3 * l + 4]! |>.set! (4 * l + 2) mu[l + 1]! |>.set! (4 * l + 3) ap[3 * l + 5]!
  coef := coef.set! 8 (← scl (dotW 0) (← mul mu[ln + 1]! e[0]!))
  for i in [0:8] do coef := coef.set! (16 + i) (← scl (dotW i) (← mul ap[3 * ln + 3]! e[i]!)); coef := coef.set! (24 + i) (← mul ap[3 * ln + 4]! e[i]!)
  let padded (n : Nat) (t : Reg) : BT (V × Reg × Array (Bool × Reg)) := (rng 0 n).foldlM (fun (r, t, o) _ => do
    let (y, u) ← round t; pure (r.push y, u, ← if zk then do pure (o ++ #[(false, y), (true, 1), (true, ← mulAdd y y y)]) else pure o)) (#[], t, #[])
  let (rs, u, o1) ← padded (if sh.region.isSome then nb else 0) t; let (rl, u, o2) ← padded 8 u; t := u; ops := ops ++ o1 ++ o2
  let sc ← prod (rl ++ rs); let mut l2 := 0
  if zk then let m ← elems 1; l2 ← chal; t ← mulAdd l2 m[0]! t; ops := ops.push (true, l2)
  let s ← elems 64; let sg := #[← chal, ← pack (← more)]
  let v1 ← words 3; let mut region := none
  if let some q := sh.region then let (c, u) ← regionClaims q ap (6 + 3 * ln) xz xq rl rs (← pack v1) t; region := some c; t := u
  else t ← add t (← pack v1)
  let mut a := 0
  for j in (List.range 64).reverse do a ← dot #[sg[j / 32]!, a] #[← lin (moore[j]!.zip s).toList, a]
  let (rr, u, o3) ← padded k0 (← add t a); t := u; ops := ops ++ o3
  let mut comb ← eqTab rr sh.rows; let mut l3 := 0
  if zk then let m ← elems 2; l3 ← chal; t ← mulAdd l3 (← mulAdd l3 m[1]! t) m[0]!; comb := comb ++ #[l3, ← scl yT l3, ← scl y2T l3]
  let us ← (rng 0 (if sh.keyed then 0 else sh.ns)).mapM fun k => (dot comb (ha.extract k) : B Reg)
  let star := comb[(166 >>> lo) + 1]!
  let rowc ← if xe > 0 && zk then #[42, 45].mapM fun q => (pack (comb.extract q) : B Reg) else pure #[]
  let (op, u) ← opening sh t root (us ++ comb.extract 0 (sh.rows + 1)); t := u; let rp := op.rp
  -- the final weight
  let rw := rp.extract 0 lo ++ rr ++ rp.extract lo; let v2 ← words 3
  let u ← prod (← eqPad xz (rw.extract 0 3)); let u ← mul u (← eqAt (rw.extract 3) (sh.one >>> 3)); let u ← mulAdd u ap[5 + 3 * ln]! (← pack v2)
  let mut wt ← mul u sc
  let mut cv := rl ++ (if rs.isEmpty then xz.extract 8 else rs); let nv := 8 + nb; let (n1, n2) := (5 + k0, 8 + k0); let mut zh := 0; let mut ih := 0
  if zk then cv := cv ++ #[← eqAt (cv.extract n2) 0, l2]; zh ← eqAt (rw.extract n2) 0; ih ← mul (← eqAt (rw.extract n1 n2) 2) zh
  cv := cv ++ #[sg[1]!, sg[0]!]
  if sh.wide then wt ← add wt (← ring f rl sg rw) else
    for j in [0:64] do
      if j = 32 then cv := cv.pop
      if j > 0 then cv ← cv.mapM fun y => (mul y y : B Reg)
      let g ← eqPad cv rw
      let u ← if zk then do
          let u ← mulAdd cv[nv]! zh (← prod (g.extract n2)); let u ← (g.extract n1 n2).foldlM (m := B) mul u
          (g.extract 0 n1).foldlM (m := B) mul (← mulAdd cv[nv + 1]! ih u)
        else prod g
      wt ← mulAdd u cv.back! wt
  if zk then
    let et ← eqTab (rp.extract 0 8) 256; let mut u ← mul (← mul l2 star) et[96]!
    if xe > 0 then
      let part (w : V) (o : Nat) (a : Reg) : B Reg := do
        let s ← #[0, 1].mapM fun k => let p := w.zipIdx.filter fun (_, i) => (i + o) % 2 = k; dot (p.map (·.1)) (p.map fun (_, i) => et[97 + (i + o) / 2]!)
        dot s rowc a
      let e ← eqTab (xq.extract 0 3) 8; let n3 ← not xq[3]!; let n4 ← not xq[4]!; let gw ← e.mapM fun e => (mul e n3 : B Reg)
      let g8 ← mul (← not xq[0]!) xq[3]!; let gw := gw ++ #[g8, ← add g8 xq[3]!]; let b := 6 + 3 * ln
      let k0 ← mul n4 ap[b]!; let k1 ← mul xq[4]! ap[b]!; let k2 ← mul n4 gw[0]!
      let dw ← (rng 0 18).mapM fun i => (if i < 2 then mul k1 gw[i]! else if i < 10 then mul k0 gw[i]! else if i = 10 then mul k0 gw[1]! else mul k2 ap[b + i - 10]! : B Reg)
      let y ← mul (← part (ww.extract 0 (5 * xe)) 18 0) g16; let y ← part (ww.extract (5 * xe) n2w) (18 + 5 * xe) y
      let d ← part dw 0 0; let h ← eqAt (xq.extract 5) 0
      let y ← dot #[y, d] #[mu[ln + 2]!, h]; u ← mulAdd (← part (ww.extract n2w) (18 + n2w) y) sc u
    wt ← mulAdd u zh wt
    let mut qa := #[← horner (et.extract 128 191) f.z]; let mut qb := #[f.s6]; let mut i := 0
    for (isPad, y) in ops do
      if isPad then qa := qa.push y; qb := qb.push et[padPos i]!; i := i + 1
      else qa := #[← dot qa qb]; qb := #[y]
    wt ← mulAdd wt l3 (← mul (← dot qa qb) zh)
  closing sh op wt t
  pure ⟨ap[1]!, ap[2]!, f.z, f.s6, f.gp, rl, s, v1, coef, xz.extract 6, rw, v2, (← get).st, region⟩
/-- x holds the child's statement, id and rank -/
def verify (kdf : Kdf) (sh : Sh) (reg x : V) : B Claims := do (verifyT sh (x.push 0)).run' (← derive kdf 1 sh.dom reg x[5]!)
end Recursion.Prog
