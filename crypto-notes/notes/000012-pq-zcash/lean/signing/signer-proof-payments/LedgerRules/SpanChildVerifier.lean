import LedgerRules.SpanVerifier
/-! The text of a node's child verifier and fold (at the pool shape), as a program over the op language. Variables below 3000 are the frame's.
    ev lists where the builder took columns and how an honest prover fills hints; it is advice and does not enter the text. -/
namespace LedgerRules.BackendDecider.WideChildrenModel
open LedgerRules.ChainCircuits CompiledCircuits
inductive Ev | w (v : Nat) | e (r lo n : Nat) | c (r : Nat) (free : Bool) | s (i : Nat) | h (kind v : Nat) (a : List (List Nat))
structure B where
  ops : Array Op := #[.app (.cst 0) [], .app (.cst 1) []]
  zs : List Nat := []
  pub : List Nat := []
  nv : Nat := 3000
  ev : Array Ev := #[]
abbrev M := StateM B
abbrev E := List Nat      -- registers; 0 and 1 hold 0 and 1; three limbs an element
def emit (o : Op) : M Nat := modifyGet fun b => (b.ops.size, { b with ops := b.ops.push o })
def op (o : Opc) (a : E) : M Nat := emit (.app o a)
def outs (r n : Nat) : M E := (List.range n).mapM fun j => emit (.out j r)
def note (e : Ev) : M Unit := modify fun b => { b with ev := b.ev.push e }
def zero (r : Nat) : M Unit := modify fun b => { b with zs := r :: b.zs }
def cst (c : Nat) : M Nat := op (.cst (.ofNat 64 c)) []
def csts (w : Ws) : M E := w.toList.mapM (cst ·.toNat)
def xr (a b : Nat) : M Nat := op .xor [a, b]
def sc (c : U) (a : Nat) : M Nat := op (.sc c.toBitVec) [a]
def eqk (a b : Nat) : M Unit := do zero (← xr a b)
def var (i : Nat) : M Nat := op (.var i) []
/-- a free word that sits in the next call that reads it; one in an auxiliary column -/
def new : M Nat := do var (← modifyGet fun b => (b.nv, { b with nv := b.nv + 1 }))
def word : M Nat := do note (.w (← get).nv); new
def news (n : Nat) : M E := (List.range n).mapM fun _ => new
def elem : M E := [0, 1, 2].mapM fun _ => word
def hint (kind : Nat) (a : List E) : M Unit := do note (.h kind (← get).nv a)
def copy (a : Nat) : M Nat := do hint 0 [[a, 0, 0]]; let v ← new; eqk v a; pure v
def Z : E := [0, 0, 0]
def O : E := [1, 0, 0]
def k (a : Nat) : E := [a, 0, 0]
def add (a b : E) : M E := (a.zip b).mapM fun x => xr x.1 x.2
def nt (a : E) : M E := add a O
def fd (p : List (E × E)) (c : E) : M Nat := op .fdot (p.flatMap (fun x => x.1 ++ x.2) ++ c)
def is (p : List (E × E)) (c : E) : M Unit := do (← outs (← fd p c) 3).forM zero
def dot (p : List (E × E)) (c : E := Z) : M E := (List.range ((p.length + 7) / 8)).foldlM (fun c i => do let r ← fd ((p.drop (8 * i)).take 8) c; note (.e r 0 3); outs r 3) c
def mad (a b : E) (c : E := Z) : M E := dot [(a, b)] c
def mulk (a b : Nat) : M Nat := do let r ← op .dot [a, b]; note (.e r 0 1); pure r
def div (a b : E) : M E := do hint 1 [a, b]; let q ← elem; is [(q, b)] a; pure q
def bits (w lo : Nat) : M E := do let r ← op .bits [w]; note (.e r lo (64 - lo)); let b ← outs r 64; (b.take lo).forM zero; pure (b.drop lo)
def call (t len fl : Nat) (hi : Bool) (a : E) : M E := do let r ← op (.call len fl hi) ((← cst t) :: a.rightpad 12 0); note (.c r !hi); outs r (if hi then 8 else 4)
def node (t fl : Nat) (key cur : E) (b : Nat) : M E := do let r ← op (.node fl) ((← cst t) :: key ++ b :: cur ++ (← news 4)); note (.c r false); outs r 4
def lfk (i n : Nat) : Nat × Nat := let l := (n - 1) / 8; (if i = l then 8 * (n - 8 * l) else 64, 16 + (i % 16 == 0).toNat + 2 * (i == l || i % 16 == 15).toNat + 8 * (i == l && l < 16).toNat)
def kx (key : E) (i : Nat) : M E := do add key (← csts (ws4 (cls .z i)))
def parents (key : E) : List E → M E
  | [a, b] => call 0 64 28 false (key ++ a ++ b)
  | [a, b, c] => do call 0 64 28 false (key ++ (← call 0 64 20 false (key ++ a ++ b)) ++ c)
  | l => pure (l.headD [])
def cut {α} (n : Nat) (l : List α) : List (List α) := (List.range ((l.length + n - 1) / n)).map fun i => (l.drop (n * i)).take n
def kh (key m : E) : M E := do parents key (← (cut 16 (cut 8 m).zipIdx).mapM (·.foldlM (fun s (x, i) => call (i / 16) (lfk i m.length).1 (lfk i m.length).2 false (s ++ x)) key))
structure Ts where
  (st key km last : E)
  (lf : Nat × Nat)
  (n x : Nat)
abbrev N := StateT Ts M
def start (st : E) (tw lv : Nat) : M Ts := do
  let o ← call 0 40 75 true ((← csts (xof LedgerRules.ChainCircuits.ByteBridge.IV 32 "pq shielded test proof keys".toUTF8 4)) ++ (← xr (← cst tw) (← sc 4096 lv)) :: st); pure ⟨st, o.drop 4, o.take 4, [], (0, 0), 0, 0⟩
/-- absorbs m; the inputs of the last call are named, for further output blocks -/
def ab (m : E) (fresh : Bool) : N Unit := (cut 124 m).forM fun m => do
  let t ← get; let l := cut 8 (t.st ++ m); let mut s ← kx t.key (t.n + 1); let mut a := []
  for (x, i) in l.zipIdx do
    a := (s ++ x).rightpad 12 0
    if i + 1 = l.length ∧ fresh then a ← a.zipIdx.mapM fun (r, j) => if j < (if i = 0 then 8 else 4) ∨ r = 0 then copy r else pure r
    s ← call 0 (lfk i (m.length + 4)).1 (lfk i (m.length + 4)).2 false a
  set { t with st := s, last := a, lf := lfk (l.length - 1) (m.length + 4), n := t.n + 1, x := 0 }
def rd (n : Nat) : N E := do let m ← news n; ab m true; pure m
def els (n : Nat) : N (List E) := do pure (cut 3 (← rd (3 * n)))
def ch : N E := do pure ((← get).st.take 3)
def more (hi : Bool) : N E := do let t ← get; set { t with x := t.x + 1 }; call (t.x + 1) t.lf.1 t.lf.2 hi t.last
def sq (n : Nat) : N E := do pure ((← get).st ++ (← (List.range ((n + 3) / 8)).mapM fun _ => more true).flatten)
def round (t : E) (p : E := Z) : N (E × E) := do let m ← els 2; let r ← add p (← ch); pure (r, ← mad r (← mad r m[1]! (← add t m[1]!)) m[0]!)
def rounds (n : Nat) (t : E) (p : List E := []) : N (List E × E) := (List.range n).foldlM (fun (l, t) i => do let (r, t) ← round t (p.getD i Z); pure (l ++ [r], t)) ([], t)
def iter (n : Nat) (f : E → M E) (x : E) : M (List E) := (List.range n).foldlM (fun l _ => do pure (l ++ [← f (l.getLastD Z)])) [x]
def pows (g : E) (n : Nat) : M (List E) := do pure (O :: (← iter (n - 1) (mad · g) g))
def prod (v : List E) : M E := v.tail.foldlM (mad · ·) (v.headD O)
def fold (v r : List E) : M E := do pure ((← r.foldlM (fun v x => (cut 2 v).mapM fun p => do mad x (← add p[0]! (p.getD 1 Z)) p[0]!) v).headD Z)
def eqAt (r : List E) (i : Nat) : M E := do prod (← r.zipIdx.mapM fun (x, b) => if i.testBit b then pure x else nt x)
def eqPad (a r : List E) : M (List E) := r.zipIdx.mapM fun (x, i) => do nt (← add x (a.getD i Z))
def eqT (r : List E) (n : Nat) : M (List E) := r.zipIdx.reverse.foldlM (fun t (x, b) => do
  pure ((← t.mapM fun e => do let p ← (if b + 1 = r.length then pure x else mad e x); pure [← add e p, p]).flatten.take ((n + 2 ^ b - 1) / 2 ^ b))) [O]
def mle (v r : List E) : M E := do pure ((← (cut 3 r).foldlM (fun v x => do
  if v.length ≤ 8 then pure [← fold v x] else let e ← eqT x (2 ^ x.length); (cut e.length v).mapM fun g => dot (g.zip e)) v).headD Z)
def horner (v : List E) (g : E) : M E := v.dropLast.reverse.foldlM (mad · g ·) (v.getLastD Z)
def tens (mul : E → E → M E) (s : List E) : M (List (List E)) := (cut 3 s).mapM (·.foldlM (fun t x => do pure (t ++ x :: (← t.tail.mapM (mul · x)))) [O])
def tfold (v : List E) (tb : List (List E)) : M E := do pure ((← tb.foldlM (fun v t => (cut t.length v).mapM fun g => dot (g.tail.zip t.tail) g[0]!) v).headD Z)
def lin (c : Nat) (l : List (U × Nat)) : M Nat := do op .xor ((← cst c) :: (← l.mapM fun x => sc x.1 x.2))
def kap (r : List E) : M (List E) := r.mapM fun x => do div (← nt x) x
def step {α} (n o : Nat) (l : List α) : List α := (cut n (l.drop o)).filterMap (·.head?)
/-- one level: t columns of W words, f on each (words, points); the cap must be root -/
def opn {α} (l d t g W m : Nat) (root : E) (f : E → E → M α) : N (List α × E) := do
  let n := (g + t * d + 63) / 64; let w ← sq (n + 3); let b := (← (w.take n).zipIdx.mapM fun (x, i) => bits x (if i = 0 then g else 0)).flatten
  let mk := (← get).km; let ks ← (List.range 32).mapM fun i => kx mk i; let mut R := []; let mut rt := []; let mut c := ks[31]!
  for (b, j) in ((cut d b).take t).zipIdx do
    let x ← news W; let mut u ← kh ks[0]! (x ++ [← lin (l * 2 ^ 40 + j * 2 ^ d) (b.zipIdx.map fun (y, i) => ((2 ^ i).toUInt64, y))])
    for (y, o) in b.zipIdx do u ← if o + 1 < d then node 0 27 ks[o + 1]! u y else node (j / 16) (lfk j (8 * t)).2 c u y
    if j % 16 = 15 ∨ j + 1 = t then rt := rt ++ [u]; c := ks[31]! else c := u
    R := R ++ [← f x (← (List.range m).mapM fun s => lin (om (j * 2 ^ d / 2 ^ s)).a.toNat ((b.drop s).zipIdx.map fun (y, i) => (cb[i]!, y)))]
  (← add (← parents ks[31]! rt) root).forM (zero ·); pure (R, (w.drop n).take 3)
structure Cl where
  (row sel ids blk wd : List E)
  (z s6 v : E)
def fr (b : Nat) : U := (let x := kf (2 ^ 2 ^ b).toUInt64; x * inv (1 + x)).a
/-- the child verifier at the pool shape; leaves the two matrix claims -/
def ver (xs : E) (ids : List E) : N (List Cl) := do
  ab xs false; let m ← rd 66; let ps ← iter 14 (fun p => mad p p) (← ch); let r := (← (List.range 6).mapM fun b => do pure (k (← cst (fr b).toNat))) ++ ps.take 14; let mu ← pows ps[14]! 2
  let rc ← els 63; let z ← ch; let zp ← iter 6 (fun p => mad p p) z; let s6 ← add (← add zp[6]! zp[4]!) (← add zp[2]! z); discard (div O s6); let mut t ← mad (← horner rc z) s6
  let mut xz := []; let mut P : List (Bool × E) := []
  for a in r do let q ← els 2; let x ← ch; let w := [← add a x, ← mad x x a]; t ← dot (w.zip q) t; xz := xz ++ [x]; P := P ++ w.map (false, ·)
  let q ← els 2; let l1 ← ch; t ← mad l1 (← mad l1 q[1]! q[0]!) t; P := P ++ [(false, l1), (false, ← mad l1 l1)]
  let v ← els 6; let ap ← pows (← ch) 8
  for (i, a, b) in [(0, ap[1]!, ap[2]!), (1, ap[3]!, ap[4]!), (2, ap[6]!, ap[7]!)] do
    let u ← if i = 0 then add v[1]! a else mad mu[i]! v[2 * i + 1]! a
    t ← dot [(v[2 * i]!, u), (v[2 * i + 1]!, b)] t; P := P ++ [(false, ← mad l1 a), (false, ← mad l1 b)]
  t ← mad (← fold (xs.map k) (xz.take 3)) ap[8]! t
  let e ← eqT ((xz.drop 3).take 3) 8; let dw := (eq #[kf (fr 3), kf (fr 4), kf (fr 5)]).map (inv · |>.a); let dc ← (← mad mu[2]! e[0]!).mapM (sc dw[0]! ·)
  let d ← e.zipIdx.mapM fun (y, i) => do pure (← (← mad ap[6]! y).mapM (sc dw[i]! ·), ← mad ap[7]! y)
  let cf := [ap[3]!, ap[4]!, mu[1]!, ap[5]!, Z, Z, Z, Z, dc].rightpad 16 Z ++ d.map (·.1) ++ d.map (·.2)
  let pd := fun n t => (List.range n).foldlM (fun (l, t, P) _ => do let (r, t) ← round t; pure (l ++ [r], t, P ++ [(true, r), (false, O), (false, ← mad r r r)])) (([], t, []) : List E × E × List (Bool × E))
  let (rl, t1, p) ← pd 8 t; let s0 ← prod rl; let q ← els 1; let l2 ← ch; t ← mad l2 q[0]! t1; P := P ++ p ++ [(false, l2)]
  let s ← els 64; let sg := [← ch, (← more false).take 3]; hint 4 ([z, ap[1]!, ap[2]!, O] ++ xz.take 8 ++ rl ++ s); let v1 ← elem
  t ← add (← add t v1) (← (List.range 64).reverse.foldlM (fun a j => do dot [(sg[j / 32]!, ← [0, 1, 2].mapM fun l => lin 0 (s.zipIdx.map fun (y, i) => ((dual[j]!)[i]!.a, y[l]!))), (a, a)]) Z)
  let (rr, t1, p) ← pd 6 t; P := P ++ p; let c0 ← eqT rr 52; let q ← els 2; let l3 ← ch; t ← mad l3 (← mad l3 q[1]! t1) q[0]!
  let sy := fun (a : E) => do pure [a[2]!, ← xr a[0]! a[2]!, a[1]!]
  let y1 ← sy l3; let cy := c0 ++ [l3, y1, ← sy y1]; let c := (← (List.range 8).mapM fun i => dot (cy.zip ((m.drop (4 + i)).map k))) ++ c0 ++ [l3]
  let rt ← rd 4; let sd ← sq 204; let gg := (← rd 598).dropLast
  let (A, g) ← opn 0 13 48 21 63 14 (m.take 4) fun x s => do pure (← dot (c.zip ((x.take 60).map k ++ [x.drop 60])), s)
  let g0 := (← pows g 48).tail; let (r1, t1) ← rounds 5 (← dot ((A.map (·.1)).zip g0) t); let c1 ← eqT r1 32
  let (rb, t1) ← rounds 4 t1; let fin ← els 31; let z0 ← ch; hint 2 [k z0[2]!]; is [(k z0[2]!, k (← word))] O; let ze ← iter 5 (fun p => mad p p p) z0; let g2 := (← rd 544).dropLast
  let tb ← tens (mad · ·) ze; let a ← tfold ((step 16 15 g2).map k) tb; let b ← tfold fin tb; let io ← rb.mapM (nt ·); is [(a, ← prod io)] b; let io ← io.mapM (div O ·); let z1 ← add ze[1]! z0
  let (D, g) ← opn 1 13 16 16 96 10 rt fun x s => do
    let v ← dot (c1.zip (cut 3 x)); let u ← prod (← (io.zip s).mapM fun (a, b) => add a (k b)); hint 3 [u, v, z0, z1]; let e ← elem; is [(u, v), (k e[1]!, z0), (k e[2]!, z1)] (k e[0]!)
    pure ([0, ← xr (← mulk s[4]! (← xr (← mulk s[4]! e[2]!) e[1]!)) e[0]!, 0], x, s)
  let g1 := (← pows g 16).tail; let (ri, t1) ← rounds 7 (← dot ((D.map (·.1)).zip g1) t1); let (ra, t1) ← rounds 6 t1
  let rp := r1 ++ rb ++ ra.take 5; let rw := rp.take 2 ++ rr ++ rp.drop 2; hint 5 (xz.drop 6 ++ rw ++ cf); let v2 ← elem
  let u ← prod (← eqPad (rw.take 3) (xz.take 3)); let mut wt ← mad (← mad (← mad u (← eqAt (rw.drop 3) 2069)) ap[8]! v2) s0
  let mut cv := rl ++ xz.drop 8; cv := cv ++ [← eqAt (cv.drop 14) 0, l2, sg[1]!, sg[0]!]; let zh ← eqAt (rw.drop 14) 0; let ih ← mad (← eqAt ((rw.drop 11).take 3) 2) zh
  for j in [0:64] do
    if j = 32 then cv := cv.dropLast
    if 0 < j then cv ← cv.mapM fun x => mad x x
    let f ← eqPad cv rw; wt ← mad (← prod ((← mad cv[21]! ih (← prod ((← mad cv[20]! zh (← prod (f.drop 14))) :: (f.drop 11).take 3))) :: f.take 11)) (cv.getLastD Z) wt
  let et ← eqT (rp.take 8) 256; wt ← mad (← mad (← mad l2 c0[42]!) et[96]!) zh wt
  let (q, _) ← P.foldlM (fun (q, p) (s, w) => if s then do pure ([(← dot q, w)], p) else let p := if p = 127 then 191 else p + 1; pure (q ++ [(w, et[p]!)], p)) ([(← horner ((et.drop 128).take 63) z, s6)], 96)
  wt ← mad wt l3 (← mad (← dot q) zh)
  let kp ← kap rp; let e ← A.mapM fun x => do prod (← (x.2.zip kp).mapM fun (a, b) => add (k a) b)
  wt ← add wt (← prod ((← dot (e.zip g0)) :: rp)); let fe ← mle fin ra; wt ← mad wt ra[5]! wt
  let ki ← kap ri; let ka ← kap ra; let ei ← eqT ri 96; let ea ← eqT ra 38
  let cj ← (cut 2 sd).mapM fun s => do pure (← ki.zipIdx.foldlM (fun (u, a) (y, b) => do let a ← (if 0 < b then mulk a a else pure a); pure (← mad u (← add y (k a)), a)) (k s[0]!, s[1]!)).1
  let h := fun (v : List E) => (List.range 16).mapM fun i => dot ((step 16 i v).zip ea)
  let cj ← h cj; let gp ← h (gg.zipIdx.map fun (x, i) => [x, g2.getD i 0, 0])
  let e ← (D.zip g1).mapM fun ((_, x, s), g) => do
    let tb ← tens (fun a b => do pure (k (← mulk a[0]! b[0]!))) ((s.take 4).map k); let u ← dot ((x.map k).zip ei); let a ← tfold cj tb; let b ← tfold gp tb
    pure (← mad u a b, ← prod ((← ((s.drop 4).zip ka).mapM fun (a, b) => add b (k a)) ++ [g]))
  let e ← dot e; let pa ← prod ra; let pi ← prod ri; is [(← dot [(e, pa), (fe, wt)], pi)] t1
  pure [⟨xz.take 8, [ap[1]!, ap[2]!, O], [], s, rl, z, s6, v1⟩, ⟨xz.drop 6, cf, ids, rw.drop 8, rw.take 8, [], [], v2⟩]
/-- ids of each child; block and id bits of the own accumulator and of the children's -/
structure Nd where
  ids : List (List Nat)
  (nb ib nc ic : Nat)
  zk : Bool
/-- the node: each child's proof on its header, then the fold of all claims into the accumulator of the own header; zk = pads -/
def text (g : Nd) : M Unit := do
  let ⟨ids, nb, ib, nc, ic, zk⟩ := g; let ng := nb + 2; let pt := 2 * nb + 15 + ib
  [2, 3, 4, 5, 1, 0].forM (note <| .w ·); let own ← (List.range (13 + 3 * pt)).mapM var; let key := (own.drop 2).take 4; let mut C := []; let mut bind := []; let mut v2 := []
  for (pk, j) in ids.zipIdx do
    let o := 1000 * j + 1000; note (.s j); ((if pk.length = 1 then [] else List.range' (o + 500) pk.length) ++ [o + 1]).forM (note <| .w ·); let s ← if pk.length = 1 then pure [1] else (List.range' (o + 500) pk.length).mapM var
    let mix := fun (f : Nat → Nat) => lin 0 ((pk.zip s).map fun (i, b) => ((f i).toUInt64, b)); let id ← mix id; let w ← (List.range' o (58 + 6 * nc + 3 * ic)).mapM var; eqk w[0]! id
    eqk 1 (← s.tail.foldlM (fun r b => do is [(k r, k b)] Z; xr r b) s[0]!); (← add (w.drop 2) key).forM zero
    let h ← kh (← csts ka) w; let p := cut 3 (w.drop 10)
    let (c, t) ← (ver (1 :: h ++ [id, w[1]!, 0]) (← (List.range ib).mapM fun b => do pure (k (← mix (· / 2 ^ b % 2))))).run (← start key (2 ^ 54 + 2 ^ 40 + 2 ^ 32) w[1]!); note (.s j)
    C := C ++ ((⟨p.take (nc + 2), [], (p.drop (2 * nc + 10)).dropLast, (p.drop (nc + 2)).take nc, (p.drop (2 * nc + 2)).take 8, [], [], p.getLastD Z⟩ : Cl) :: c).map (·, j)
    bind := bind ++ t.st ++ (← xr id (← sc 256 w[1]!)) :: (c.take 1).flatMap (·.v); v2 := v2 ++ (c.drop 1).flatMap (·.v)
  let tr ← start key (6 * 2 ^ 54 + 2 ^ 40) (← xr own[1]! (← sc (2 ^ 20) own[0]!)); let mut pw := []; bind := bind ++ v2
  if zk then
    pw ← news (3 * pt); let a ← kh (← csts (dk "pq shielded testfp" #[])) pw; let t ← (List.range 15).mapM fun _ => word; let w ← news 12; bind := bind ++ t ++ (← kh (← csts (dk "pq shielded testfc" #[])) w)
    for q in [0:4] do is (((t.drop q).map k).zip ((w.drop 4).map k)) (k (← op .xor [w[q]!, a[q]!, t[11 + q]!]))
  let (bind', C', pw') := (bind, C, pw)
  let ((mu, r, t), _) ← (do ab bind' false; let mu ← pows (← ch) (C'.length - 1); pure (mu, ← rounds pt (← dot ((C'.map (·.1.v)).zip mu)) (cut 3 pw')) : N _).run tr
  let br := (r.drop ng).take nb; let sr := r.drop (ng + nb + 8); let e64 ← eqT ((r.drop 8).take 6) 64; let e32 ← eqT (sr.take 5) 32; let b64 ← eqT (br.take 6) 64
  let us ← C.mapM fun (x, j) => do
    note (.s j)
    let a ← if x.z = [] then eqPad x.row (r.take ng) else do
      let l ← (List.range 64).mapM fun i => do div x.s6 (← add x.z (k (← cst (om i).a.toNat)))
      pure ((← eqPad x.row (r.take 8)) ++ (← dot (l.zip e64)) :: (← eqPad [] ((r.take ng).drop 14)))
    let b ← if x.sel = [] then eqPad x.ids sr else do pure ((← dot (x.sel.zip e32)) :: (← eqPad x.ids (sr.drop 5)))
    let c ← if x.z = [] then eqPad x.blk br else do pure ((← dot (x.blk.zip b64)) :: (← eqPad [] (br.drop 6)))
    let u ← prod (a ++ b ++ c ++ (← eqPad x.wd ((r.drop (ng + nb)).take 8))); note (.s j); pure u
  let s ← dot (us.zip mu); let v ← elem; is [(s, v)] t; (← add (own.drop 10) (r.flatten ++ v)).forM zero
  let h ← kh (← csts ka) own; modify ({ · with pub := h ++ own.take 2 })
def build (g : Nd) : B := ((text g).run {}).2
def B.prog (b : B) : Prog := ⟨b.ops, b.zs, b.pub, []⟩
def stm (g : Nd) : Stm := let p := (build g).prog; p.stm (p.run ⟨fun _ => [], fun _ => 0, fun _ _ => []⟩ 0 (fun _ _ => ()) ()).regs
/-- variables below 3000 as in the frame -/
def over (F L : Lay) : Lay := { L with var := fun j => if j < 3000 then F.var j else L.var j }
def check (g : Nd) (b : ByteArray) (cap : Nat) (F L : Lay) : Bool := let T := tableC b; CompiledCircuits.check T cap (stm g) (index T).find (build g).prog (over F L)
end LedgerRules.BackendDecider.WideChildrenModel
