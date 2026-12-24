import CircuitAlgebra.InstructionSet
/-! The verifier of a child proof and the relation of a merge proof, written as lists of instructions. ProgramSoundness checks a circuit against such a list. -/
namespace RowChecker
open TowerField
structure Level where (k d t g : Nat) deriving Inhabited
structure Shape where
  (nb rows lanes : Nat) (zk : Bool) (ns bin nfin dom : Nat) (lv : Array Level)
def nT (n : Nat) : T := kT (BitVec.ofNat 64 n)
instance : Inhabited T := ⟨T.zero⟩
/-- tags: 1 transcript and shape id, 2 column, 3 node, 4 digests of roots and of the children's statements, 5 the prover's coins, 6 accumulation, 7 header -/
def tweak (tag level step idx : Nat) : Nat := tag <<< 54 ||| level <<< 50 ||| step <<< 40 ||| idx
def chunks (n : Nat) (a : Array α) : Array (Array α) := (Array.range ((a.size + n - 1) / n)).map fun i => a.extract (i * n) (i * n + n)
namespace Shape
variable (s : Shape)
def k0 := s.lv[0]!.k
def lo := 8 - s.k0
def zb := if s.zk then 256 >>> s.lo else 0
def m (l : Nat) := s.nb + 8 - ((s.lv.extract 0 (l + 1)).map (·.k)).sum
def cap := (s.nfin <<< (s.m 0 - s.m (s.lv.size - 1))) >>> s.lo
def one := s.zb * 256 + 168
def sid : Nat := if s.dom > 0 then s.dom <<< 32 else
  let e := #[s.nb, s.rows, s.lanes, s.zk.toNat, s.ns, s.bin, s.nfin, s.lv.size] ++ s.lv.flatMap fun l => #[l.k, l.d, l.t, l.g]
  let h := (chunks 8 e).foldl (fun k c => H (.ofNat 64 (tweak 1 13 0 0)) (k ++ (List.range 8).map fun i => .ofNat 64 (c.getD i 0))) [0, 0, 0, 0]
  ((h.headD 0).toNat % 256) <<< 32
end Shape
def fixedR (b : Nat) : T := let x := nT (2 ^ 2 ^ b); fmul x (finv (fadd one x))
def dotW (i : Nat) : T := finv ((List.range 3).foldl (fun s b => fmul s (fadd (fixedR (3 + b)) (nT (1 - i >>> b % 2)))) one)
/-- b_0 = 1, b_i^2 + b_i = b_(i-1), constant bit clear -/
def cantor : Array T := Id.run do
  let mut piv : Array (Nat × Nat) := Array.replicate 64 (0, 0)
  let red := fun (piv : Array (Nat × Nat)) (v p : Nat) => (List.range 64).reverse.foldl (fun (s : Nat × Nat) i => if s.1.testBit i then (s.1 ^^^ piv[i]!.1, s.2 ^^^ piv[i]!.2) else s) (v, p)
  for i in [1:64] do
    let r := red piv (fadd (fmul (nT (2^i)) (nT (2^i))) (nT (2^i))).c0.toNat (2^i)
    piv := piv.set! r.1.log2 r
  let mut c := #[one]
  for i in [1:64] do c := c.push (nT (red piv c[i-1]!.c0.toNat 0).2)
  c
def omega (x : Nat) : T := (List.range 64).foldl (fun s i => if x.testBit i then fadd s cantor[i]! else s) T.zero
/-- moore[j][i] = (X^i)^(2^-j) -/
def moore : Array (Array T) := let p := (Array.range 63).foldl (fun (a : Array (Array T)) _ => a.push (a.back!.map fun e => fmul e e)) #[(Array.range 64).map fun i => nT (2^i)]
  (Array.range 64).map fun j => p[(64 - j) % 64]!

abbrev B := StateM (Array Instr × Nat)
abbrev V := Array Reg
def emit (i : Instr) (n : Nat := 1) : B Reg := modifyGet fun (p, r) => (r, (p.push i, r + n))
def rng (a n : Nat) : V := Array.range' a n
/-- registers 0 and 1 hold the constants 0 and 1 -/
def build (m : B α) : List Instr × α := let r := m.run (#[.lin [] T.zero, .lin [] one], 2); (r.2.1.toList, r.1)
def lin (ts : List (T × Reg)) (c : T := T.zero) : B Reg := emit (.lin ts c)
def cf (c : T) := lin [] c
def add (a b : Reg) := lin [(one, a), (one, b)]
def not (a : Reg) := lin [(one, a)] one
def scl (c : T) (a : Reg) := lin [(c, a)]
def pack (w : V) := lin [(one, w[0]!), (yT, w[1]!), (y2T, w[2]!)]
def packs (w : V) : B V := (chunks 3 w).mapM pack
def words (n : Nat) (hint := false) : B V := (Array.range n).mapM fun _ => emit (.inp hint)
def dot (a b : V) (c : Reg) : B Reg := (chunks 8 (a.zip b)).foldlM (fun c g => emit (.dot g.toList c)) c
def mulAdd (a b c : Reg) := emit (.dot [(a, b)] c)
def mul (a b : Reg) := mulAdd a b 0
def eqk (a b : Reg) : B Unit := do let d ← add a b; discard <| emit (.enf [] d) 0
def bit : B Reg := do let b ← emit (.inp false); discard <| emit (.enf [(b, b)] b) 0; pure b
def pad12 (w : Array (Option Reg)) : List (Option Reg) := (List.range 12).map fun i => w.getD i (some 0)
/-- tweak constant plus the level word -/
def tw (lv : Reg) (t : Nat) := lin [(one, lv)] (nT t)
def hw (lv : Reg) (t : Nat) (w : V) : B V := do let t ← tw lv t; let r ← emit (.hash t (pad12 (w.map some))) 16; pure (rng (r + 12) 4)
structure Tr where
  st : V
  tag : Nat
  lv : Reg := 0
  last : V := #[]
  n : Nat := 0
  x : Nat := 0
abbrev BT := StateT Tr B
def step (m : Array (Option Reg)) : BT V := do
  let tr ← get; let t ← tw tr.lv (tr.tag ||| (tr.n + 1)); let r ← emit (.hash t (pad12 (tr.st.map some ++ m))) 16
  set { tr with st := rng (r + 12) 4, last := rng r 12, n := tr.n + 1, x := 0 }; pure (rng (r + 4) m.size)
def fresh (n : Nat) : BT V := (chunks 8 (Array.replicate n none)).flatMapM step
def wired (w : V) : BT Unit := (chunks 8 (w.map some)).forM fun c => discard (step c)
def elems (n : Nat) : BT V := do packs (← fresh (3 * n))
def chal : BT Reg := do pack (← get).st
def more : BT V := do modify fun t => { t with x := t.x + 1 }; let t ← get; hw t.lv (t.tag ||| t.x <<< 40 ||| t.n) t.last
def powers (g : Reg) (n : Nat) : B V := (rng 1 (n - 1)).foldlM (fun p i => do pure (p.push (← mul p[i]! g))) #[1, g]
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
    if v.size ≤ 8 then pure #[← fold v x] else do let e ← eqTab x (2 ^ x.size); (chunks e.size v).mapM fun g => dot g e 0) v
  pure v.back!
def horner (v : V) (g : Reg) : B Reg := v.pop.reverse.foldlM (fun a x => mulAdd a g x) v.back!
/-- one plain sumcheck round: returns (challenge, new claim) -/
def round (t : Reg) : BT (Reg × Reg) := do
  let m ← elems 2; let r ← chal; let u ← mulAdd r m[1]! (← add t m[1]!); pure (r, ← mulAdd r u m[0]!)
def openLeaf (sh : Shape) (sid lv l j : Nat) (b : V) : B (V × V) := do
  let d := b.size; let salt := if l = 0 && sh.zk && sh.ns = 0 then 4 else 0; let zero := 4 * (sh.bin / 2)
  let w := if l = 0 then sh.rows + 3 * sh.zk.toNat + sh.ns else 3 <<< sh.lv[l]!.k; let total := w + salt + zero
  let idx := fun (base s : Nat) => lin ((one, lv) :: (List.range' s (d - s)).map fun i => (nT (2 ^ (i - s)), b[i]!)) (nT (base ||| sid ||| j <<< (d - s)))
  let mut data : V := #[]; let mut cur : V := #[]
  for s in [0:max ((max total 4 + 3) / 8) 1] do
    let r ← emit (.hash (← idx (tweak 2 l s 0) 0) ((List.range 12).map fun i => if i < 4 && s > 0 then some cur[i]! else if 8 * s + i < total && 8 * s + i ≥ zero then none else some 0)) 16
    data := data ++ (rng r 12).extract (if s = 0 then zero + salt else 4); cur := rng (r + 12) 4
  let nt := if sh.bin = 0 then d / 3 else 0
  for s in [0:nt] do
    let (b0, b1, b2) := (b[3*s]!, b[3*s+1]!, b[3*s+2]!)
    let p ← emit (.mulk b2 b1); let q ← emit (.mulk b0 (← add b2 p)); let t ← idx (tweak 3 l (4 * s) 0) (3 * s + 3)
    let tl ← lin [(one, t), (nT (2^40), b1), (nT (2^40), q), (nT (3 * 2^40), p)]
    let r ← emit (.nodeZero tl cur[0]! cur[1]! cur[2]! cur[3]! b0 b1 b2 p q false) 16
    cur := rng ((← emit (.nodeZero (← lin [(one, t)] (nT (3 * 2^40))) (r+12) (r+13) (r+14) (r+15) b0 b1 b2 p q true) 16) + 12) 4
  for o in [3*nt:d] do
    cur := rng (← emit (.nodePub (← idx (tweak 3 l (4 * (o - 2 * nt)) 0) (o + 1)) cur[0]! cur[1]! cur[2]! cur[3]! b[o]!) 4) 4
  pure (data.extract 0 w, cur)
structure Claims where
  (a1 a2 z s6 s6i : Reg) (xw rl v1 coef xg rw v2 st : V)
def padPos (i : Nat) : Nat := if 97 + i < 128 then 97 + i else 160 + i
def verifyT (sh : Shape) (sid lv : Nat) (x : V) : BT Claims := do
  let (nb, ln, k0, lo, zk) := (sh.nb, sh.lanes, sh.k0, sh.lo, sh.zk)
  -- ops: (true, w) = next pad enters with weight w; (false, r) = everything so far is scaled by r
  let mut ops : Array (Bool × Reg) := #[]
  let xs := #[1] ++ x; wired xs
  let h ← fresh (if sh.ns > 0 then 6 + sh.rows + sh.ns else 4); let mut root := h.extract 0 4; let ha := h.extract 4
  let mut r : V ← (rng 0 6).mapM fun b => cf (fixedR b); let mut p ← chal
  for _ in [0:nb+2] do r := r.push p; p ← mul p p
  let mu ← powers p (ln + 1)
  let rc ← elems 63; let z ← chal; let mut zp := #[z]
  for i in [0:6] do zp := zp.push (← mul zp[i]! zp[i]!)
  let s6 ← lin [(one, zp[6]!), (one, zp[4]!), (one, zp[2]!), (one, z)]; let s6i ← emit (.div 1 s6 0 0)
  let mut t ← mul (← horner rc z) s6; let mut xz : V := #[]
  for rb in r do
    let m ← elems 2; let y ← chal; let w1 ← add rb y; let w2 ← mulAdd y y rb
    t ← dot #[w1, w2] m t; xz := xz.push y; ops := ops ++ #[(true, w1), (true, w2)]
  let mut l1 := 0
  if zk then
    let m ← elems 2; l1 ← chal; t ← mulAdd l1 (← mulAdd l1 m[1]! m[0]!) t; ops := ops ++ #[(true, l1), (true, ← mul l1 l1)]
  let ev ← elems (4 + 2 * ln); let ap ← powers (← chal) (5 + 3 * ln)
  for q in [0:ln+2] do
    let (ca, cb) := if q = 0 then (1, 2) else (3 * q, 3 * q + 1)
    let u ← if q = 0 then add ev[1]! ap[ca]! else mulAdd mu[q]! ev[2*q+1]! ap[ca]!
    t ← dot #[ev[2*q]!, ev[2*q+1]!] #[u, ap[cb]!] t
    if zk then for i in [ca, cb] do ops := ops.push (true, ← mul l1 ap[i]!)
  t ← mulAdd (← fold xs (xz.extract 0 3)) ap[5 + 3 * ln]! t
  let e ← eqTab (xz.extract 3 6) 8; let mut coef : V := Array.replicate 32 0
  for l in [0:ln] do coef := coef.set! (4*l) ap[3*l+3]! |>.set! (4*l+1) ap[3*l+4]! |>.set! (4*l+2) mu[l+1]! |>.set! (4*l+3) ap[3*l+5]!
  coef := coef.set! 8 (← scl (dotW 0) (← mul mu[ln+1]! e[0]!))
  for i in [0:8] do
    coef := coef.set! (16+i) (← scl (dotW i) (← mul ap[3*ln+3]! e[i]!)); coef := coef.set! (24+i) (← mul ap[3*ln+4]! e[i]!)
  let mut rl : V := #[]
  for _ in [0:14] do
    let (y, u) ← round t; t := u; rl := rl.push y
    if zk then ops := ops ++ #[(false, y), (true, 1), (true, ← mulAdd y y y)]
  let v1 ← words 3 true; let v1f ← pack v1; let mut l2 := 0; let mut wst := 0
  if zk then
    let m ← elems 1; l2 ← chal; wst ← mul v1f l2; t ← mulAdd wst m[0]! t; ops := ops.push (true, wst)
  let s ← elems 64; let sg := #[← chal, ← pack (← more)]
  t ← mulAdd v1f (← mle s (rl.extract 8)) t
  let mut a := 0
  for j in (List.range 64).reverse do a ← dot #[sg[j/32]!, a] #[← lin (moore[j]!.zip s).toList, a] 0
  t ← add t a
  let mut rr : V := #[]
  for _ in [0:k0] do
    let (y, u) ← round t; t := u; rr := rr.push y
    if zk then ops := ops ++ #[(false, y), (true, 1), (true, ← mulAdd y y y)]
  let mut comb ← eqTab rr sh.rows; let mut l3 := 0
  if zk then
    let m ← elems 2; l3 ← chal; t ← mulAdd l3 (← mulAdd l3 m[1]! t) m[0]!; comb := comb ++ #[l3, ← scl yT l3, ← scl y2T l3]
  let us ← (rng 0 sh.ns).mapM fun k => (dot comb (ha.extract k) 0 : B Reg)
  let star := comb[(166 >>> lo) + 1]!; comb := us ++ comb.extract 0 (sh.rows + 1)
  let nl := sh.lv.size; let mut rp : V := #[]; let mut fin : V := #[]; let mut qs : Array (Array V × V × Nat) := #[]
  for l in [0:nl] do
    let v := sh.lv[l]!; let m := sh.m l; let inner := l + 1 < nl; let mut pts : Array V := #[]; let mut nroot : V := #[]
    if inner then
      nroot ← fresh 4; let mut s := #[← chal]
      for b in [1:m] do s := s.push (← mulAdd s[b-1]! s[b-1]! s[b-1]!)
      pts := #[s]
    let nw := if inner then 3 else 3 * sh.nfin
    let wv ← fresh (nw - nw % 8); let wl ← step ((rng 0 8).map fun i => if i = 7 || i < nw % 8 then none else some 0)
    let fv ← packs ((wv ++ wl).extract 0 nw); let mut vs : V := if inner then fv else #[]; if !inner then fin := fv
    let n := (v.g + v.t * v.d + 63) / 64; let mut w := (← get).st
    for _ in [0:(n + 2) / 4] do w := w ++ (← more)
    let bits ← (rng 0 n).flatMapM fun i => do let lo := if i = 0 then v.g else 0; pure (rng (← emit (.bits w[i]! lo (64 - lo)) (64 - lo)) (64 - lo))
    let g ← pack (w.extract n); let mut roots : V := #[]
    for j in [0:v.t] do
      let b := bits.extract (j * v.d) (j * v.d + v.d); let (data, rt) ← openLeaf sh sid lv l j b; roots := roots ++ rt
      let nk := if l = 0 then sh.ns + sh.rows else 0
      let pk ← packs (data.extract nk); vs := vs.push (← dot comb (data.extract 0 nk ++ pk) 0)
      pts := pts.push (← (rng 0 m).mapM fun s => lin ((List.range' s (v.d - s)).map fun i => (cantor[i - s]!, b[i]!)) (omega ((j <<< v.d) >>> s)))
    let cur ← (chunks 8 (roots.extract 4)).zipIdx.foldlM (fun cur (c, i) => (hw lv (tweak 4 l 0 i ||| sid) (cur ++ c) : B V)) (roots.extract 0 4)
    for i in [0:4] do eqk cur[i]! root[i]!
    root := nroot
    let gp := (← powers g vs.size).extract 1; t ← dot vs gp t; qs := qs.push (pts, gp, rp.size)
    let k := if inner then sh.lv[l+1]!.k else m
    for _ in [0:k] do let (y, u) ← round t; t := u; rp := rp.push y
    if inner then comb ← eqTab (rp.extract (rp.size - k)) (2 ^ k)
  -- final weight
  let rw := rp.extract 0 lo ++ rr ++ rp.extract lo; let v2 ← words 3 true
  let u ← prod (← eqPad xz (rw.extract 0 3)); let u ← mul u (← eqAt (rw.extract 3) (sh.one >>> 3)); let u ← mulAdd u ap[5 + 3 * ln]! (← pack v2)
  let mut wt ← mul u (← prod rl)
  let mut cv := rl.extract 0 8 ++ xz.extract 8; let nv := 8 + nb; let (n1, n2) := (5 + k0, 8 + k0); let mut zh := 0; let mut ih := 0
  if zk then
    cv := cv ++ #[← eqAt (cv.extract n2) 0, l2]; zh ← eqAt (rw.extract n2) 0; ih ← mul (← eqAt (rw.extract n1 n2) 2) zh
  cv := cv ++ #[sg[1]!, sg[0]!]
  for j in [0:64] do
    if j = 32 then cv := cv.pop
    if j > 0 then cv ← cv.mapM fun y => (mul y y : B Reg)
    let f ← eqPad cv rw
    let u ← if zk then do
        let u ← mulAdd cv[nv]! zh (← prod (f.extract n2)); let u ← (f.extract n1 n2).foldlM (m := B) mul u
        (f.extract 0 n1).foldlM (m := B) mul (← mulAdd cv[nv+1]! ih u)
      else prod f
    wt ← mulAdd u cv.back! wt
  if zk then
    let et ← eqTab (rp.extract 0 8) 256; wt ← mulAdd (← mul (← mul wst star) et[96]!) zh wt
    let mut qa := #[← horner (et.extract 128 191) z]; let mut qb := #[s6]; let mut i := 0
    for (isPad, y) in ops do
      if isPad then qa := qa.push y; qb := qb.push et[padPos i]!; i := i + 1
      else qa := #[← dot qa qb 0]; qb := #[y]
    wt ← mulAdd wt l3 (← mul (← dot qa qb 0) zh)
  let kap ← rp.mapM fun y => do emit (.div (← not y) y 1 0)
  let mut acc := 0
  for l in [0:nl] do
    let (pts, gp, off) := qs[l]!
    let e ← pts.mapM fun s => do prod (← (s.zip (kap.extract off)).mapM fun (a, b) => add a b)
    acc ← (rp.extract off (if l + 1 < nl then qs[l+1]!.2.2 else rp.size)).foldlM (m := B) mul (← dot e gp acc)
  let fe ← mle fin (rp.extract qs[nl-1]!.2.2); wt ← add wt acc; discard <| emit (.enf [(fe, wt)] t) 0
  pure ⟨ap[1]!, ap[2]!, z, s6, s6i, xz.extract 0 8, rl, v1, coef, xz.extract 6, rw, v2, (← get).st⟩
def verifyIn (sh : Shape) (key x : V) (lv : Reg := 0) : B Claims := let sid := sh.sid; (verifyT sh sid lv x).run' { st := key, tag := tweak 1 0 0 sid, lv }

structure Dims where (ng ib nb : Nat)
def Dims.len (d : Dims) := d.ng + 5 + d.ib + d.nb + 9
structure Cl where
  row : V
  skip : Option (Reg × Reg × Reg)
  tab : Option V
  (sel blk word : V) (v : Reg)
def accumulate (dm : Dims) (cl : Array Cl) : BT V := do
  let mu ← powers (← chal) (cl.size - 1); let mut t ← dot (cl.map (·.v)) mu 0; let mut out : V := #[]; let mut r : V := #[]
  for _ in [0:dm.len - 1] do
    let (y, u) ← round t; t := u; r := r.push y; out := out ++ (← get).st.extract 0 3
  let o := dm.ng + dm.nb; let (pr, br, wr, sr) := (r.extract 0 dm.ng, r.extract dm.ng o, r.extract o (o + 8), r.extract (o + 8))
  let e64 ← eqTab (pr.extract 8 14) 64; let e32 ← eqTab (sr.extract 0 5) 32
  let us ← cl.mapM fun x => (do
    let f ← match x.skip with
      | none => eqPad x.row pr
      | some (y, s6, s6i) => do
        let l ← (rng 0 64).mapM fun i => do emit (.div s6 (← lin [(one, y)] (omega i)) 2 s6i)
        pure ((← eqPad x.row (pr.extract 0 8)).push (← dot l e64 0) ++ (← eqPad #[] (pr.extract 14)))
    let g ← match x.tab with
      | none => eqPad x.sel sr
      | some t => do pure (#[← dot t e32 0] ++ (← eqPad x.sel (sr.extract 5)))
    prod (f ++ g ++ (← eqPad x.blk br) ++ (← eqPad x.word wr)) : B Reg)
  let s ← dot us mu 0; let vw ← words 3 true; discard <| emit (.enf [(s, ← pack vw)] t) 0; pure (out ++ vw)
def header (len : Nat) (lv : Reg := 0) : Tr := { st := #[0, 0, 0, 0], tag := tweak 7 0 0 (len <<< 32), lv }
def accCl (d : Dims) (p : V) : Cl := let o := d.ng + d.nb + 8
  ⟨p.extract 0 d.ng, none, none, p.extract o (o + 5 + d.ib), p.extract d.ng (d.ng + d.nb), p.extract (d.ng + d.nb) o, p[o + 5 + d.ib]!⟩
def newCl (k : Claims) (idb : V) : B (Array Cl) := do
  pure #[⟨k.xw, some (k.z, k.s6, k.s6i), some #[k.a1, k.a2, 1], #[], k.rl.extract 8, k.rl.extract 0 8, ← pack k.v1⟩,
    ⟨k.xg, none, some k.coef, idb, k.rw.extract 8, k.rw.extract 0 8, ← pack k.v2⟩]
structure Node where
  (id k child : Nat) (two : Bool) (dm : Dims) (cd : Option Dims) (csh : Shape) (vk0 vk1 : Array Nat)
def node (nd : Node) : B Unit := do
  let key ← words 4; let ht ← if nd.cd.isSome then emit (.inp false) else pure 1
  let mut cl : Array Cl := #[]; let mut bind : V := #[]; let mut st : V := #[]; let mut kinds := []
  for copy in [0:nd.k] do
    let b ← if nd.two then bit else pure 0
    kinds := (nT (2 ^ copy), b) :: kinds
    let (k, d, c) ← match nd.cd with
      | some cd => do
        let (w, h) ← (fresh (8 + 3 * cd.len)).run (header (3 * cd.len))
        for i in [0:4] do eqk w[i]! key[i]!
        let hc ← emit (.inp false); eqk (← emit (.less hc ht)) 1
        pure (← verifyIn nd.csh key (h.st ++ #[← lin [(one, b)] (nT nd.child), hc, 0]) (← scl (nT (2^28)) hc), w.extract 4 8, #[accCl cd (← packs (w.extract 8))])
      | none => do
        let d ← words 4; let vk ← (rng 0 4).mapM fun i => lin [(nT (nd.vk0[i]! ^^^ nd.vk1[i]!), b)] (nT nd.vk0[i]!)
        pure (← verifyIn nd.csh vk (d ++ #[0, 0, 0]), d, #[])
    st := st ++ d; bind := bind ++ k.st ++ k.v1 ++ k.v2
    cl := cl ++ c ++ (← newCl k ((rng 0 nd.dm.ib).map fun i => if i = 0 && nd.two then b else (nd.child.testBit i).toNat))
  let acc ← (do wired bind; accumulate nd.dm cl).run' { st := key, tag := tweak 6 0 0 (nd.id <<< 32) }
  let cur ← (chunks 8 (st.push (← lin kinds))).zipIdx.foldlM (fun cur (c, i) => hw 0 (tweak 4 15 nd.id i) (cur ++ c)) #[0, 0, 0, 0]
  let (_, h) ← (wired (key ++ cur ++ acc)).run (header acc.size)
  for (r, i) in (h.st ++ #[← cf (nT nd.id), ht, 0]).zipIdx do discard <| emit (.pub (1 + i) r) 0
def nodeProg (nd : Node) : List Instr := (build (node nd)).1
/-! The stamp node. -/
structure Stamp where
  (id k lo hi : Nat) (dm : Dims) (cd : Option Dims) (csh : Shape) (ch : Array (Nat × Nat × Nat)) (kagg ksn : Array Nat)
def hchain (key : Array Nat) (a : Array (Option Reg)) : B (V × V) := do
  let c := chunks 8 a
  c.zipIdx.foldlM (fun (o, s) (m, i) => do
    let r ← emit (.hash (← cf (nT (11 <<< 54 ||| 39 <<< 44 ||| (decide (i + 1 = c.size)).toNat <<< 43 ||| i))) (pad12 (s.map some ++ m))) 16
    pure (o ++ rng (r + 4) m.size, rng (r + 12) 4)) (#[], ← key.mapM (cf ∘ nT))
def within (x a b : Reg) : B Unit := do eqk (← emit (.less x a)) 0; eqk (← emit (.less b x)) 0
def sel (b : Reg) (x y : V) : B V := (chunks 3 (x.zip y)).flatMapM fun g => do
  let d ← g.mapM fun (p, q) => add p q; let m ← words g.size true
  discard <| emit (.enf [(b, ← pack (d ++ #[0, 0]))] (← pack (m ++ #[0, 0]))) 0; (m.zip g).mapM fun (p, q) => add p q.1
def stamp (nd : Stamp) : B Unit := do
  let key ← words 4; let ht ← emit (.inp false); within ht (← cf (nT nd.lo)) (← cf (nT nd.hi))
  let mut cl : Array Cl := #[]; let mut bind : V := #[]; let mut v2 : V := #[]; let mut st : Array V := #[]
  for _ in [0:nd.k] do
    let mut s : V := #[1]
    if nd.ch.size > 1 then
      s ← words nd.ch.size
      for j in [1:s.size] do discard <| emit (.enf [(← lin ((s.extract 0 j).toList.map ((one, ·))), s[j]!)] 0) 0
      eqk (← lin (s.toList.map ((one, ·)))) 1
    let mix := fun (f : Nat × Nat × Nat → Nat) => lin ((nd.ch.map (nT ∘ f)).zip s).toList
    let cid ← mix (·.1)
    let (k, d, c, hc) ← match nd.cd with
      | some cd => do
        let hc ← emit (.inp false); within hc (← mix (·.2.1)) (← mix (·.2.2)); eqk (← emit (.less hc ht)) 1
        let (w, h) ← hchain nd.kagg (#[some cid, some hc] ++ Array.replicate (8 + 3 * cd.len) none)
        for i in [0:4] do eqk w[2+i]! key[i]!
        pure (← verifyIn nd.csh key (h ++ #[cid, hc, 0]) (← scl (nT (2^28)) hc), w.extract 6 10, #[accCl cd (← packs (w.extract 10))], hc)
      | none => do let d ← words 4; pure (← verifyIn nd.csh key (d ++ #[cid, 0, 0]), d, #[], 0)
    st := st.push d; bind := bind ++ k.st.push (← lin [(one, cid), (nT 256, hc)]) ++ k.v1; v2 := v2 ++ k.v2
    cl := cl ++ c ++ (← newCl k (← (rng 0 nd.dm.ib).mapM fun i => mix fun e => (e.1.testBit i).toNat))
  let acc ← (do wired (bind ++ v2); accumulate nd.dm cl).run' { st := key, tag := tweak 6 0 0 (nd.id <<< 32) }
  let z ← nd.ksn.mapM (cf ∘ nT)
  for _ in [0:nd.k.log2] do st ← (chunks 2 st).mapM fun p => do let b ← bit; sel b p[0]! (← hw 0 0 (z ++ p[0]! ++ p[1]!))
  let id ← cf (nT nd.id); let (_, h) ← hchain nd.kagg ((#[id, ht] ++ key ++ st[0]! ++ acc).map some)
  for (r, i) in (h ++ #[id, ht, 0]).zipIdx do discard <| emit (.pub (1 + i) r) 0
def stampProg (nd : Stamp) : List Instr := (build (stamp nd)).1
end RowChecker
