import LedgerRules.SignatureRowVerifier
import HiddenChildCommitment.VerifierText
import Words.Keccak12
/-! The verifier of the hidden child.
Variables: 193.. the statement; 256 b + j = word j of call b (messages, openings, tags); 256 b + 193.. hints. F = K[Y]/(Y^3 + Y + 1). -/
namespace CompiledCircuits.ServiceTables
open TowerField Leaf SignatureRow
/-! Arithmetic; a product by a constant is linear. -/
def cF (c : T) : F := ⟨cs c.c0, cs c.c1, cs c.c2⟩
def kF (x : Tm) : F := pack [x]
instance : OfNat F n := ⟨kF (cs (.ofNat 64 n))⟩
def sk (c : K) (x : F) : F := ⟨sc c x.a, sc c x.b, sc c x.c⟩
def sF (c : T) (x : F) : F := sk c.c0 x + sk c.c1 x.y + sk c.c2 x.y.y
def pk (a b c : F) : F := a + b.y + c.y.y
def cst? : F → Option T
  | ⟨.app (.cst a) .nil, .app (.cst b) .nil, .app (.cst c) .nil⟩ => some ⟨a, b, c⟩
  | _ => none
/-- c + <a, b>, eight products a row; n only names the rows (the builder computes some values twice) -/
def dt (a b : List F) (c : F := 0) (n : Nat := 0) : F := let p := a.zip b
  (cut 8 (p.filter fun x => (cst? x.1).isNone && (cst? x.2).isNone)).foldl (fun c g => pack (R 3 (.out · (ap .fdot (g.flatMap (fun x => x.1.l ++ x.2.l) ++ c.l ++ [cs (.ofNat 64 n)]))))) (p.foldl (fun c x => match cst? x.1, cst? x.2 with | some k, _ => c + sF k x.2 | _, some k => c + sF k x.1 | _, _ => c) c)
def ml (a b : F) (c : F := 0) : F := dt [a] [b] c
instance (priority := high) : Mul F := ⟨(ml · ·)⟩
def mk (a b : F) (c : F := 0) : F := if (cst? a).isSome then a * b + c else kF (ap .dot [a.a, b.a, c.a])  -- in K
/-- the same value, in words of its own -/
def mat (x : F) : F := pack (x.l.map fun | .app (.cst a) .nil => cs a | a => ap .dot [a])
def mats (l : List F) : List F := l.map fun x => match x.a with | .app .xor _ | .app (.sc _) _ => mat x | _ => x
def sumF (l : List F) : F := l.foldl (· + ·) 0
def sl (l : List α) (o n : Nat) : List α := (l.drop o).take n
def it (n : Nat) (f : α → α) (a : α) : List α := (List.range (n - 1)).scanl (fun a _ => f a) a
def eqf (r : List F) (n : Nat := 0) : List F := r.foldl (fun o x => let p := o.map (dt [·] [x] 0 n); o.zipWith (· + ·) p ++ p) [1]
def tens (h l : List F) : List F := h.flatMap fun a => l.map (a * ·)
def ten (m : F → F → F) (r : List F) (n : Nat := 512) : List F := r.foldl (fun o x => (o ++ o.map (m · x)).take n) [1]
def evt (f : List F) : List (List F) → F
  | t :: l => if f.length = 1 then f[0]! else evt ((cut t.length f).map (dt · t)) l
  | [] => f[0]!
/-- the sum of products in four strands -/
def sumd (a b : List F) : F := let n := a.length / 4; let s := fun (l : List F) c => R n (l[4 * · + c]!); dt (a.drop (4 * n)) (b.drop (4 * n)) (sumF (R 4 fun c => dt (s a c) (s b c)))
/-- x^(2^32) on each coordinate -/
def bar (x : F) : F := mat (Nat.repeat (fun y => let o := dt [y] [y] 0 1; ⟨o.a, x2 o.b o.c, o.b⟩) 32 x)
def Y : T := ⟨0, 1, 0⟩
def p2 := BitVec.twoPow 64
def inv (a : K) : K := (List.range' 1 63).foldl (fun r i => kmul r (sq i a)) 1
/-- Cantor basis -/
def CB : Array K := #[0x1, 0x19c9369f278adc02, 0xa181e7d66f5ff794, 0x5db84357ce785d08, 0xb973d466f5c9d0ca, 0x521ac889831a075e, 0x33ce8beddc8a656, 0xb5846c4e07b91010, 0x4087b8cbb37a32ec, 0xd0d3888c0ae17c, 0xafd5ac70237f2222,
  0xe3f5af99cc3aaaf8, 0x5a1db3b16a0b58b8, 0x9947c54fe7ee248, 0xe8eaf0e0068f544, 0xa2a113500b4b4f5a, 0xe96f9805d6ce0bb0, 0x53496f8b5c9edd4c, 0xad325cb6f4ac2a9e, 0x4a8dcf8bd7ede826, 0xa3e9c552b6434210, 0x5fa92ad9c9bc7ed0,
  0xa389f910cd7734de, 0xe916f3dfca4609d8, 0xf89578714bd28f96, 0x564dda59237a3352, 0xad33bc6cc75aed38, 0x57a3104fcd0e5f34, 0xb0f502e4cd60039a, 0xeb42e79f91f49f8c, 0x54e5bf3774b3f850, 0xb66864e6ec14b4d2, 0xed57ce778f0d6244]
theorem CB_sq : ∀ i < 32, kmul CB[i + 1]! CB[i + 1]! ^^^ CB[i + 1]! = CB[i]! := by decide +kernel
def om (x : Nat) : K := (List.range 33).foldl (fun r i => if x.testBit i then r ^^^ CB[i]! else r) 0
def lgc (x : Nat) : Nat := if x ≤ 1 then 0 else (x - 1).log2 + 1
/-! Transcript. all: the calls are terms; else their outputs are variables, and the events sp stand for the rows of zeroH. log, ext: advice for the layout. -/
structure St where (all : Bool) (sp : Array IndexedVerifierText.Sp := #[]) (ext : Array Tm := #[]) (cv : List Tm) (inp : List Tm := []) (gw : Tm := cs 0) (nb : Nat := 1) (nw : Nat := 1) (z : Array (String × Tm) := #[]) (log : Array (String × Nat × Nat × Nat) := #[])
abbrev M := StateM St
def vw (c : Nat) : Tm := ap (.var c) []
def blk : M Nat := modifyGet fun s => (s.nb, { s with nb := s.nb + 1 })
def word (x : String) (k : Nat) (o : Nat := k) : M Nat := modifyGet fun s => (256 * s.nw + 193, { s with nw := s.nw + 1, log := s.log.push (x, 256 * s.nw + 193, k, o) })
def hint (x : String) (k : Nat := 3) (o : Nat := k) : M F := do let c ← word x k o; pure (pack (R k fun i => vw (c + i)))
def zeros (n : String) (x : List Tm) : M Unit := modify fun s => { s with z := s.z ++ x.map (n, ·) }
def zero (n : String) (x : F) : M Unit := zeros n x.l
def zeroH (n : String) (x : List Tm) : M Unit := do if (← get).all then zeros n x
def onLast (f : IndexedVerifierText.Sp → IndexedVerifierText.Sp) : M Unit := modify fun s => { s with sp := s.sp.modify (s.sp.size - 1) f }
def name (t : Tm) : M Nat := modifyGet fun s => (2 ^ 20 + s.ext.size, { s with ext := s.ext.push t })
/-- x AND y = z -/
def band (n : String) (x y z : Tm) : M Nat := do let t := ap .band [x, y]; zeroH n [x2 z t]; name t
def ws (b o n : Nat) : List Tm := R n fun i => vw (256 * b + o + i)
/-- counter: index or step, kind, level, height or block. Transcript calls (1 step, 2 squeeze) have no level; tree calls (4 column, 5 node) have the kind numbers of the tower -/
def tg (k a b : Nat) : K := .ofNat 64 ((if k < 4 then a else a * 2 ^ 36) + k * 2 ^ 32 + b * 2 ^ 40 + rung(0x332, 0x334) * 2 ^ 48)
/-- call b: keyed BLAKE3 on a counter and 12 words -/
def G (o : Opc) (b : Nat) (x : List Tm) : M (List Tm) := do pure (if (← get).all then R 8 (.out · (ap o x)) else ws b 184 4 ++ ws b 180 4)
/-- n words, eight a call; the coin -/
def recw (n : Nat) : M (List F × F) := do
  let l ← (List.range ((n + 7) / 8)).mapM fun i => do
    let b ← blk; let s ← get; let x := s.cv.map (ap .dot [·]) ++ ws b 168 8; let hi := n ≤ 8 * i + 8; let o ← G (.call 64 27 hi) b (cs (tg 1 s.sp.size 0) :: x)
    set { s with cv := o.take 4, inp := x, gw := o[7]!, sp := s.sp.push ⟨b, hi, [], 0, 0, b, 0, []⟩ }; pure (x.drop 4, o.drop 4)
  pure (((l.flatMap (·.1)).take n).map kF, pack l.getLast!.2)
def trip (w : List F) : List F := (cut 3 w).map fun x => pack (x.map (·.a))
def recv (n : Nat) : M (List F × F) := do let (w, c) ← recw (3 * n); pure (trip w, c)
def sqz (n : Nat) : M (List F) := do let s ← get; pure ((← (List.range n).mapM fun j => do let b ← blk; onLast (fun x => { x with sq := x.sq ++ [b] }); G (.call 64 27 true) b (cs (tg 2 (s.sp.size - 1) j) :: s.inp)).flatten.map kF)
def finv (a : F) : M F := do let h ← hint "inv"; zero "inv" (ml a h 1); pure h
/-- rounds E_d(r): h_1..h_d, coin x, v += sum (r + x^i) h_i -/
def rnds (d : Nat) (r : List F) (v : F) : M (List F × F) := r.foldlM (fun (o, v) r => do let (h, x) ← recv d; pure (o ++ [x], dt ((it d (· * x) x).map (· + r)) h v)) ([], v)
/-- n plain rounds; the coins, last first -/
def srnd (n : Nat) (c : F) : M (List F × F) := (List.range n).foldlM (fun (o, c) _ => do let (e, r) ← recv 2; pure (r :: o, ml r (ml r e[1]! c) e[0]!)) ([], c)
/-! Layers: twelve rounds of Keccak-p, output to input. -/
def RHO := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def RC : List Nat := [0x8000000080008008, 0x80000001, 0x8000000000008080, 0x8000000080008081, 0x800000008000000a, 0x800a, 0x8000000000000080, 0x8000000000008002, 0x8000000000008003, 0x8000000000008089, 0x800000000000008b, 0x8000808b]
def IA (b : Bool) : T := if b then ⟨1, 0, 1⟩ else ⟨0, 1, 1⟩  -- 1/Y, 1/(1 + Y)
def L3 : List (T × T × T) := [(⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩), (⟨0, 0, 0⟩, ⟨1, 1, 1⟩, ⟨0, 1, 1⟩), (⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩)]  -- Lagrange on 0, 1, Y
structure Lf where (c : F) (ey zl zh : List F)
def tab0 (f : Lf) (al col ql qh : List F) : F :=
  let L := R 8 fun o => [dt ql (f.zl.drop o), dt (ql.drop (8 - o)) f.zl]; let H := R 8 fun o => dt qh (f.zh.rotateLeft o); let cr := (R 64 fun o => dt L[o % 8]! [H[o / 8]!, H[(o / 8 + 1) % 8]!]).toArray
  (List.range 5).foldr (fun y g => dt (f.c :: R 5 fun x => f.ey[(2 * x + 3 * y) % 5]!) (g :: R 5 fun x => let o := RHO[x + 5 * y]!; dt [al[x + 5 * y]!, col[(x + 1) % 5]!] [cr[o]!, cr[(o + 1) % 64]!])) 0
def eq8 (r : List F) : List F := let t := eqf (r.take 2); let u := t.tail.map (· * r[2]!); let u := (r[2]! + sumF u) :: u; t.zipWith (· + ·) u ++ u
def pw2 (k : Nat) (l : List F) : F := sumF (l.zipIdx.map fun (a, i) => sk (p2 (k * i)) a)
def copy (l : List F) : M (List F) := l.mapM fun s => do let d ← hint "copy"; zero "copy" (d + s); pure d
def layers (r wl : List F) (v : F) : M (List F × Lf × F) := do
  let (r, f, v, t) ← RC.foldlM (fun (r, f, v, t) k => do
    let u ← r.mapM fun _ => recv 2; let z ← (List.range 7).mapM fun _ => recv 3; let (h, x) ← recv 6; let x2 := x * x; let yh := z[6]!.2
    let zl := eq8 ((sl z 3 3).map (·.2)); let zh := eq8 ((z.take 3).reverse.map (·.2)); let s8 := fun (a : List F) => a.zipIdx.map fun (a, i) => sF (fmul (IA (i.testBit 0)) (fmul (IA (i.testBit 1)) (IA (i.testBit 2)))) a
    let ey := R 5 fun y => let l := L3.getD (y % 3) (Y, Y, Y); let e := fun a b c => sF l.1 a + sF l.2.1 b + sF l.2.2 c; e yh (x * yh) (x2 * yh) + if y < 3 then e 1 x x2 else 0
    let p := ey.zipIdx.map fun (e, y) => sF (IA (3 ≤ y)) e; let (a, c) ← recv 5; let pick := fun (l : List F) (g : Nat → Bool) => sumF (l.zipIdx.filterMap fun (a, j) => if g j then some a else none)
    let rc := dt [pick zl k.testBit, pick zh fun j => j ≠ 0 && k.testBit (8 * j + 7)] [zh[0]!, zl[7]!]
    let T := R 5 fun x => dt [a[(x + 1) % 5]!, if x = 0 then rc else 0] [a[(x + 2) % 5]!, ey[0]!] (a[x]! + a[(x + 2) % 5]!); let col := T.map (· * sumF p)
    -- the layer above, copied; above the first layer c = 0 and the rest is free
    let o ← (if t.isEmpty then do pure ((← copy [0]) ++ trip ((List.range' (← word "" 57 0) 57).map (kF ∘ vw))) else copy (Lf.c f :: f.ey ++ f.zl.tail ++ f.zh.tail)); let one := fun l : List F => (sumF l + 1) :: l
    let al := R 20 fun l => ml T[l % 5]! p[l / 5]! col[(l + 4) % 5]!; let al := al ++ R 5 fun x => col[x]! + col[(x + 4) % 5]! + sumF (R 4 (al[x + 5 * ·]!))
    let A := u.map (fun (h, c) => (c, ml c h[1]! h[0]!)) ++ z.map (fun (h, c) => (c, ml c (ml c h[2]! h[1]!) h[0]!)) ++ [(x, h[0]!), (x2, dt [x, x2] [h[2]!, dt [x, x2] (h.drop 4) h[3]!] h[1]!),
      (c, dt [c, c * c] [a[1]!, dt [c, c * c] (a.drop 3) a[2]!] a[0]!), (o[0]!, tab0 ⟨o[0]!, sl o 1 5, one (sl o 6 7), one (o.drop 13)⟩ al col (s8 zl) (s8 zh))]
    pure (u.map (·.2), Lf.mk c ey zl zh, v + dt A.unzip.1 A.unzip.2 ((sumF (z.flatMap (·.1))).y + sumF h + h.foldr (fun a s => (a + s).y) 0),
      t ++ r.zip (u.map (sumF ·.1)) ++ if t.isEmpty then [(dt (wl.map (· * p[0]!)) T, pw2 1 (s8 zl) * pw2 8 (s8 zh))] else [])) (r, ⟨0, [], [], []⟩, v, [])
  pure (r.map mat, ⟨f.c, mats f.ey, mats f.zl, mats f.zh⟩, dt t.unzip.1 t.unzip.2 v)
/-! Commitment. Level = (fold bits, queries, depth, ground bits); the last level is pinned by rho seeds, its low mm bits by a coordinate test. -/
structure Sh where
  (J LR rho A mm MR : Nat)
  chid : List Nat
  lv : List (Nat × Nat × Nat × Nat)
variable (S : Sh)
def Sh.m (l : Nat) : Nat := S.LR + lgc 30 - ((S.lv.take (l + 1)).map (·.1)).sum
def Sh.k (l : Nat) : Nat := if l = 0 then 30 * 2 ^ S.LR else 2 ^ S.m l
def Sh.nr (l : Nat) : Nat := if l = 0 then 16 * S.J else (S.k (l - 1) + S.k l - 1) / S.k l
def Sh.w (l : Nat) : Nat := S.nr l * if l = 0 then 1 else 3
def cap (d : Nat) : Nat := min (d % 3) 1
def tops (l : Nat) : M (List F × F) := do let x ← recw (4 * S.lv[l]!.2.1 * 2 ^ cap S.lv[l]!.2.2.1); onLast ({ · with cm := (x.1.length + 7) / 8 }); pure x
/-- a node: x sits in the slot named by the bits a, b; output, and the index part of the counter -/
def node (l t : Nat) (x : List Tm) (a b : Tm) : M (List Tm × Tm × Nat) := do
  let n ← blk; let o ← G (.tri 27) n (ws n 166 1 ++ ws n 176 4 ++ ws n 168 8 ++ [a, b]); zeroH "cur" ((o.drop 4).zipWith x2 x); pure (o.take 4, x2 (vw (256 * n + 166)) (cs (tg 5 l t)), n)
/-- up the tree from x with index tp: three bits are two ternary digits, a last bit picks a top; bits (lowest first), output, index left -/
def path (l t : Nat) (x : List Tm) (tp : Tm) : Nat → M (List F × List IndexedVerifierText.Gp × List Tm × Tm)
  | h + 3 => do
    let c ← word "bit" 3; let e := R 7 (Tm.out · (ap (.dig c) [])); let (x, tl, lo) ← node l t x e[3]! e[4]!; let (x, tq, up) ← node l (t + 1) x e[5]! e[6]!; let b := (if (← get).all then e.take 3 else ws 0 c 3).reverse.map kF
    zeroH "tag" [ap .xor [sc (p2 h) (x2 e[5]! (sc 5 e[6]!)), tq, tl], ap .xor [tq, sc (p2 h) (pw2 1 b).a, tp]]; let y ← path l (t + 2) x tq h; pure (y.1 ++ b, .tri lo up c (c + 1) (c + 2) :: y.2.1, y.2.2)
  | 2 => do
    let e := ap (.bit1 (← word "bit" 0)) []; let (x, tq, a) ← node l t x e (cs 0); zeroH "tag" [ap .xor [tq, sc 2 e, tp]]; let y ← path l t x tq 1
    pure (y.1 ++ [kF (if (← get).all then e else sc HiddenVerifierText.i1 (x2 (vw (256 * a + 167)) (cs HiddenVerifierText.v0)))], .one a :: y.2.1, y.2.2)
  | 1 => do let c ← word "bit" 1; let b := kF (vw c); zeroH "bit" (ml b b b).l; pure ([b], [.cap c], x, x2 tp b.a)
  | 0 => pure ([], [], x, tp)
/-- g gam, .., by fours -/
def pows (n : Nat) (g : F) : List F := let a := (it 5 (· * g) g).tail; let e := mat a[2]!; ((it ((n + 3) / 4) (·.map (· * e)) a).flatten).take n
def prod (p : F) (x r : List F) : F := (x.zip r).foldl (fun p (x, r) => p * (x + r)) p
def sub (n : Nat) (x : F) : List F := it n (fun x => mk x x x) x
def nat (n : Nat) : Tm := cs (.ofNat 64 n)
/-- opens level l under the index mask: weights, points, columns, the claim -/
def query (l : Nat) (gam mask : F) (top cr r0 ru ze : List F) (c : F) : M ((List F × List F × List (List F)) × F) := do
  let (_, n, d, gr) := S.lv[l]!; let per := 64 / d; let jm := S.LR - 4; let mm := ru.length; let cw ← sqz (((n + per - 1) / per + 7) / 8); let g := pows n gam; let st := fun j => cF ⟨om (j <<< d), .ofNat 64 (j <<< d), 0⟩
  let s4 ← (List.range 4).mapM fun k => do let s ← word "stratum" 2 (20 - 5 * k); zero "stratum" (pack (ws 0 s 2) + st k); pure s
  let q ← (List.range n).mapM fun j => do
    let bs ← (List.range (1 + (S.w l - 5) / 8)).mapM fun _ => blk; let im := x2 (vw (256 * bs[0]! + 166)) (cs (tg 4 l 0)); let u := ((ws bs[0]! 176 4 ++ bs.flatMap (ws · 168 8)).take (S.w l)).map kF
    let (b, gs, x, tp) ← path l 0 (← bs.zipIdx.foldlM (fun x (b, a) => G (.call 64 27 false) b (x2 im (cs (tg 4 l a)) :: x.take 4 ++ ws b 168 8)) (ws bs[0]! 176 4)) im d
    let o := if j < n / 4 * 4 then st (j / 4 * 4) + pack (ws 0 s4[j % 4]! 2) else st j; zeroH "tag" [x2 o.b tp]
    let os := (← (cut 3 (List.range jm)).mapM fun h => do let c ← word "bit" h.length; let B := pack (ws 0 c h.length); zeroH "bit" (ml B B ⟨B.a, B.c, x2 B.b B.c⟩).l; pure (List.range' c h.length)).flatten  -- bits off the mask
    let e := os.map (kF ∘ vw); let ix := mat (pw2 1 e); let s0 := mat (sumF (kF o.a :: (b.zipIdx ++ e.zipIdx).map fun (b, h) => sk CB[h]! b)); let t := (sl top (4 * j * 2 ^ cap d) 8).map (·.a); let y := trip ((x.zipWith x2 t).map kF)
    for (y, a) in y.zip (trip (((t.drop 4).zipWith x2 t ++ t).map kF |>.take 4)) do zeroH "top" (if cap d = 0 then y else ml b[0]! a y).l
    let mut V := dt cr (if l = 0 then u else trip u)
    if mm ≠ 0 then
      let z := sub (mm + 2) s0; let ru := ru.map (· + 1); let e ← hint "coord"; zero "coord" (dt [prod V z ru.dropLast, kF e.b, kF e.c] ((z[mm - 1]! + ru.getLast!) :: ze) (kF e.a))
      V := (kF (ap .dot [e.b, z[mm]!.a, e.c, (z[mm]! + z[mm + 1]!).a, e.a])).y
    pure (ix, kF (x2 im (nat (j <<< d))), s0, u, V, IndexedVerifierText.Qr.mk j bs[0]! (256 * (← name ix.a) + 193) (if j < n / 4 * 4 then some (s4[j % 4]! + 1) else none) bs.tail os gs)
  let ix ← ((cut per q).zip cw).mapM fun (a, w) => do
    let y := (pw2 d (a.map (·.2.1))).a; let e := a.length * d; let am ← band "mask" w.a (pw2 d (a.map fun _ => mask + kF (nat (2 ^ d - 2 ^ jm)))).a y; let s := x2 (pw2 d (a.map (·.1))).a y
    pure (IndexedVerifierText.Ix.mk (← if e = 64 then (fun _ => none) <$> zeroH "index" [x2 s w.a] else some <$> band "index" w.a (nat (2 ^ e - 1)) s) am (a.map (·.2.2.2.2.2)))
  let gb ← band "grind" (← get).gw (nat (2 ^ gr - 1)) (cs 0); onLast ({ · with g := gr, gb, l, ix }); let u := q.map (·.2.2.2.1); let p := sumd g (q.map (·.2.2.2.2.1)); let cb := ten ml (r0.tail.map bar) (S.w 0)
  pure ((g, q.map (·.2.2.1), u), if l = 0 then ml (r0[0]! + kF (cs CB[32]!)) (p + bar (sumd (pows n (bar gam)) (u.map (dt cb ·)))) (c + p) else c + p)
/-- the table has value v at pt -/
def opn (top pt : List F) (v mask : F) : M Unit := do
  let nb := 5 + lgc S.J; let mm := S.mm; let J := S.lv.length - 1; let m := S.m J; let k := S.k J; let x := (sl pt (5 + nb + lgc 30) S.LR).reverse ++ sl pt (5 + nb) (lgc 30) ++ sl pt 5 nb
  let u ← x.mapM fun x => do let u ← hint "norm"; zero "norm" (ml u (x + 1) x); pure u
  let (s, sg) ← recv 32; let lo := (eqf (pt.take 3) 1).map mat; zero "value" (ml (dt (eqf (sl pt 3 2) 1) ((cut 8 s).map (dt lo ·))) (x.foldl (fun C x => C * (x + 1)) 1) v)
  let cf := fun (z o j : Nat) => (List.range 3).foldl (fun a b => if z.testBit b then kmul a (sq (64 - j) CB[2 ^ (o + b)]!) else a) 1
  let md := R 32 fun i => mat (sumF (R 8 fun z => sk (cf z 0 (i % 8)) s[i / 8 * 8 + z]!))
  let (r0, c) ← srnd nb ((List.range 32).foldr (fun j c => dt [c, sumF (R 4 fun z => sk (cf z 3 j) md[8 * z + j % 8]!)] [c, sg]) 0)
  let mut c := c; let mut top := top; let mut r := r0; let mut cr := ten ml r0.tail (S.nr 0); let mut Q := []; let mut zs := []; let mut sd := []; let mut gp := []
  for l in [1:J + 1] do
    let (t, zt) ← tops S l; let pin := l = J ∧ S.rho ≠ 0
    if pin then sd ← sqz ((S.rho + 3) / 4)
    let (w, gam) ← recw (if pin then k + S.rho else 4)
    if pin then gp := w.dropLast else c := ml gam (trip w)[0]! c; zs := zs ++ [(gam, zt, S.m (l - 1))]
    let (q, c1) ← query S (l - 1) gam mask top cr r0 [] [] c; top := t; let (y, c2) ← srnd S.lv[l]!.1 c1; Q := Q ++ [q]; r := y ++ r; c := c2; cr := ten ml y (S.nr l)
  let (ru, c0) ← srnd mm c; let (f, ze) ← recw (if mm = 0 then 3 * k + 1 else 3 * (k >>> mm)); let f := (trip f).take (k >>> mm); let mut gam := ze; let z := it (m - mm + 1) (fun x => ml x x x) ze
  if mm ≠ 0 then
    zero "zeta in k" (ml (kF ze.c) (← hint "zeta" 1) 1); let (w, g) ← recw (k + 3 * 2 ^ mm); gam := g
    zero "zeta" (evt (R (f.length + 2) fun a => f.getD a 0 + w[(a + 1) * 2 ^ mm - 1]!) ((cut 3 z).zipIdx.map fun (z, b) => ten ml z ((f.length + 1) / 8 ^ b + 1)))
    gp := R (max gp.length (w.length - 1)) fun i => gp.getD i 0 + (w.dropLast.getD i 0).y
  let (q, c1) ← query S J gam mask top cr r0 ru [ze, ze + z[1]!] c0; let (rt, c2) ← srnd m c1; r := ru ++ rt.take (m - mm) ++ r; Q := Q ++ [q]
  -- weight of the folded point: 32 conjugates, the out-of-domain points, the queries
  let cj := it 32 (·.map fun e => e * e) ((u ++ [sg]).map mat)
  let mut A := sumF ((cut 8 cj).map fun g => dt (g.map fun y => prod y.getLast! y.tail r.tail) (g.map (·[0]! + r[0]!))) + sumF (zs.map fun (g, z, n) => prod g (it n (fun x => ml x x x) z) r)
  let tt := (cut 3 rt).map (ten ml ·); let lw := lgc (S.w J); let zj := ((cut 2 sd).take S.rho).map fun s => mat (prod (mat s[0]!) (it lw (fun a => mk a a) (mat s[1]!)) rt)
  for ((g, s0, col), l) in Q.zipIdx do
    let n := S.m l; let x := s0.map (sub (n + 1))
    if l = J ∧ S.rho ≠ 0 then
      let a := g.zipWith (prod · · rt) x; let W := mat (sumF a); let xt := fun x => R ((lgc S.rho + 2) / 3) fun b => ten mk (sl x (3 * b) 3) ((S.rho - 1) / 8 ^ b + 1)
      let Z := (rt.drop lw).foldl ml (sumd (g.zipWith (fun g x => g * evt zj (xt x)) x) (col.map (evt · tt)))
      zero "last" (dt [evt f tt, if mm = 0 then g.getLast! else 1] [(rt.drop (m - mm)).foldl ml (if mm = 0 then A + W else A), dt [evt (gp.take k) tt, evt (gp.drop k) tt] [W, sumd a (x.map (·[m]!))] Z] c2)
    else A := A + sumd (g.zipWith (prod · · (r.take (n - 1))) x) (x.map (·[n - 1]! + r[n - 1]!))
  if S.rho = 0 then zero "last" (ml (evt f tt) A c2)
/-! The relation. A row has 30 x 16 words: 0.. leaf and nodes, 240 tag, 244 lo, hi, 252 exit, 256 prev, 260 record, 264 chain id, 268 positions, 271 w w, 272 sel, 273 bits, 274 run, start, end, 280 state, 288 sums, 404 digest out, 408 borrows, 416 sums with message words, 472 digest out of the row before, 476 free.
A term: table (A, B, C), place (lam, q), weight co Y^(ka%3) th^(ka/3), word (-1 the constant, -2-i statement word i), view (bytes in mask j, or bit j), row factor (this, next, all). -/
structure Te where (t lam q ka : Nat) (w : Int) (vw j rf co : Nat)
def bt (t l q k w j : Nat) : List Te := [⟨t, l, q, k, w, 1, j, 0, 1⟩]
def wr (t l q k : Nat) (w : Int) (n : Nat := 1) (rf : Nat := 0) (m : Nat := 255) (co : Nat := 1) : List Te := R n fun h => ⟨t, l, q, k + h, if w < 0 then w - h else w + h, 0, m, rf, co⟩
def kc (l q k c : Nat) : List Te := wr 1 l q k (-1) 1 0 255 c
def KA0 : List Nat := [0xdd7b310ecfa0d906, 0x40ac9aceb22094ea, 0xbae0d2c11854518a, 0xe20cc9f03ffa39c7]
def fams : List (List Te) := let m := S.MR; List.map (fun x : Nat × (Nat → List Te) => (R x.1 x.2).flatten) [
  (52, fun a => bt 0 (a / 4) (a % 4) 0 272 a), (52, fun a => wr 1 (a / 4) (a % 4) 0 (16 + 4 * a) 4), (14, fun a => bt 0 a 4 0 273 a), (14, (wr 1 · 4 0 252 4)), (52, fun a => bt 2 (a / 4) 6 0 272 a ++ bt 2 (a / 4 + 1) 6 0 272 a),
  (14, fun a => bt 2 a 6 0 273 a), (1, fun _ => bt 2 0 6 0 273 24 ++ bt 0 14 0 0 273 25 ++ bt 0 14 1 0 273 26 ++ wr 1 14 1 0 (-2) 4 ++ KA0.zipIdx.flatMap fun x => kc 14 1 (4 + x.2) x.1), (2, fun a => wr 1 14 a 4 284 2 ++ wr 1 14 a 6 282 2), (1, fun _ => wr 1 14 0 4 472 4), (1, fun _ => wr 2 15 4 0 404 4), (1, fun _ => wr 2 15 4 0 472 4 1), (1, fun _ => wr 1 14 0 0 260 4),
  (m, fun a => bt 0 a 5 0 274 a ++ kc a 5 4 1), (m, fun a => wr 1 (8 + a) 5 0 404 4), (m, (bt 1 · 5 4 273 24)), (m, fun a => bt 0 (8 + a) 5 0 276 a ++ wr 1 (8 + a) 5 0 (-8 - 6 * a) 4 ++ wr 1 (8 + a) 5 4 (-12 - 6 * a) 1 0 255 (2 ^ 24)),
  (m, fun a => wr 1 (8 + a) 5 4 270 1 0 0x38), (m, fun a => bt 0 a 7 0 275 a ++ kc a 7 0 1 ++ kc a 7 1 1), (m, fun a => bt 1 a 7 0 274 a), (m, (bt 1 · 7 1 273 26)), (3, fun a => bt 0 (8 + a) 7 0 273 (16 + a)), (3, fun a => wr 1 (8 + a) 7 0 244 8),
  (3, fun a => wr 1 (8 + a) 7 0 (4 * a) 4), (3, fun a => wr 1 (8 + a) 7 4 (4 * a + 4) 4), (4, fun a => bt 0 (12 + a) 7 0 273 (20 + a)), (4, fun a => wr 1 (12 + a) 7 0 252 4), (4, fun a => wr 1 (12 + a) 7 0 (224 + 4 * a) 4),
  (1, fun _ => bt 0 11 7 0 273 24 ++ bt 0 15 6 0 273 24 ++ (S.chid ++ [0xab05000000000000, 0xab04000000000000, 0xac00000000000000]).zipIdx.flatMap (fun x : Nat × Nat => kc 11 7 x.2 x.1) ++ kc 15 6 1 0x1b00000028 ++ kc 15 6 2 0xA54FF53A3C6EF372 ++ kc 15 6 3 0xBB67AE856A09E667),
  (1, fun _ => wr 2 11 7 0 264 6 ++ wr 2 11 7 7 271), (1, fun _ => wr 2 11 7 6 270 1 0 0x80 ++ wr 2 11 7 7 270 1 0 7 (1 + 2 ^ 32)), (1, fun _ => wr 2 15 6 0 280 2 ++ wr 2 15 6 2 286 2),
  (5, fun a => bt 2 15 0 a 273 24 ++ (bt 2 15 0 0 273 (16 + a)).take (3 - a) ++ (bt 2 15 0 1 273 (20 + a)).take (4 - a) ++ (bt 2 15 0 2 273 (25 + a)).take (2 - a)), (2, fun a => bt 2 15 0 (3 + a) (411 + 4 * a) 63),
  (1, fun _ => wr 2 15 1 0 256 4), (1, fun _ => wr 2 15 1 0 260 4 1), (1, fun _ => wr 2 15 1 4 274 ++ wr 2 15 1 4 276 ++ wr 2 15 1 4 274 1 1 ++ wr 2 15 1 4 275 1 1 ++ wr 2 15 2 0 275 1 2), (1, fun _ => wr 2 15 3 0 404 4),
  (2, fun a => wr 2 15 3 a (396 + a) ++ wr 2 15 3 a (399 - a)), (2, fun a => wr 2 15 3 (2 + a) (402 + a) 1 0 0x33 (2 ^ 16) ++ wr 2 15 3 (2 + a) (402 + a) 1 0 0xcc (inv (p2 16)).toNat)]
/-- the word that feeds lane n of call a -/
def src (a n : Nat) : Nat := if n = 20 then (if a = 0 then 269 else if a < 14 then 268 else 270) else if n < 4 then (if a = 14 then 256 else 264) + n else 16 * a + n - 4
/-- BLAKE3's last call as adders on half words: where message word 0 enters round r; nodes and adders, packed as the format digest reads them -/
def msg (r : Nat) : List Nat := r.repeat (fun s => BlakeCompression.wordOrder.map (s[·]!)) (List.range 16)
def msc (r : Nat) : List (Nat × Nat) := (msg r).zipIdx.filter (·.1 < 9)
def b3 : Array Nat × Array Nat := Id.run do
  let mut b := #[84, 85, 86, 87]; let mut d := #[80, 81, 82, 83]; let mut n := #[]; let mut a := #[]
  for u in [0:29] do for g in [0:4] do
    let i := (g + u / 2 % 2) % 4; let j := (g + 3 * (u / 2 % 2)) % 4; let on := fun x => if u < 28 then x else 0
    if u < 28 then let m := (msg (u / 4))[8 * (u / 2 % 2) + 2 * g + u % 2]!; a := a.push (89 + 8 * u + g + 1024 * (if m < 8 then m + 1 else if m = 8 then 63 else 0) + 2 ^ 20 * (256 + 4 * u + g))
    a := a.push (on (353 + 4 * u + g) + 1024 * (b[i]! + 1) + 2 ^ 20 * (8 * u + g)); n := n.push (d[j]! + 4096 * (96 + 8 * u + g) + 2 ^ 24 * (16 - 8 * (u % 2))); d := d.set! j (479 + n.size)
    a := a.push (on (93 + 8 * u + (g + 2 - 2 * (u % 2)) % 4) + 1024 * (d[j]! + 1) + 2 ^ 20 * (8 * u + 4 + g))
    if u < 28 then n := n.push (b[i]! + 4096 * (100 + 8 * u + g) + 2 ^ 24 * (12 - 5 * (u % 2))); b := b.set! i (479 + n.size)
  (n, a)
/-- format digest: a TurboSHAKE128 chain over shape, terms, adders -/
def fd : List K := let j := fun (l : List Nat) => ",".intercalate (l.map toString)
  let s := ";".intercalate (S.lv.map fun x => j [x.1, x.2.1, x.2.2.1, x.2.2.2]) ++ if S.rho = 0 then "" else "/" ++ j ([S.rho, S.A, S.mm].take (2 + S.mm))
  let w := [S.J, S.LR, 12, 14, S.MR, 0] ++ R 26 (fun i => (sl s.toList (8 * i) 8).foldr (·.toNat + 256 * ·) 0) ++ (fams S).flatten.flatMap (fun e => [e.t + 4 * e.lam + 128 * e.q + 2 ^ 11 * e.ka + 2 ^ 16 * e.vw + 2 ^ 20 * e.j + 2 ^ 28 * e.rf + 2 ^ 32 * (e.w % 2 ^ 32).toNat, e.co]) ++ (b3.1 ++ b3.2).toList
  (cut 16 (w ++ [w.length])).zipIdx.foldl (fun k (m, i) => (Words.keccak12 (k ++ (R 16 (m.getD · 0) ++ [i + 0xae * 2 ^ 56, 0, 0, 0, 0]).map (.ofNat 64)).toArray).toList.take 4) [0, 0, 0, 0]
/-- A set of tuples (0 = absent, v + 1 = value v of that slot) stands for the sum of the products of its values; factored by a fixed rule into pairs. The counter of prts bounds the depth of its recursion, and the verifier passes 20. -/
def srt [LT α] [DecidableLT α] [BEq α] (l : List α) : List α := (l.mergeSort fun a b => !(b < a)).eraseReps
def pj (T : List (List Nat)) (m : Nat) := srt (T.map (·.zipIdx.map fun x => if m.testBit x.2 then x.1 else 0))
def fin (T : List (List Nat)) (p : List (F × F)) : F := ((if T.length = 1 then id else mats) [dt p.unzip.1 p.unzip.2 0 (T.flatten.foldl (fun h x => (521 * h + x) % (2 ^ 61 - 1)) 1)])[0]!
def prts (val : Nat → Nat → F) : Nat → List (List Nat) → List (F × F)
  | 0, _ => []
  | f + 1, T => let ev := fun T => fin T (prts val f T); let act := (List.range 9).filter fun i => T.any (·[i]! ≠ 0); let var := act.filter fun i => 1 < (pj T (2 ^ i)).length
    let bits := fun (l : List Nat) => (l.map (2 ^ ·)).sum; let v := bits var
    if act.length ≤ 1 then [(sumF (T.map fun t => if t.sum = 0 then 1 else val act[0]! (t.sum - 1)), 1)] else
    let m := if v = 0 then bits (act.take (act.length / 2)) else if act ≠ var then v else ((List.range' 1 (v - 1)).reverse.find? fun q => q &&& v = q && (pj T q).length * (pj T (v - q)).length = T.length).getD 0
    if m ≠ 0 then [(ev (pj T m), ev (pj T (bits act - m)))] else
    let g := var.map fun i => let c := (pj T (2 ^ i)).map fun u => (pj (T.filter (·[i]! = u[i]!)) (511 - 2 ^ i), u); (srt (c.map (·.1))).map fun k => ((c.filter (·.1 = k)).map (·.2), k)
    (g.foldl (fun b x => if x.length < b.length then x else b) g[0]!).map fun x => (ev x.1, ev x.2)
/-- statement: hr, nonce, a run (ka, lo, be), mask -/
def verify : M Unit := do
  let LR := S.LR; let LJ := lgc S.J; let o := LR + LJ; let sw := (ws 0 193 (7 + 6 * S.MR)).map kF; let (a, _) ← recw sw.length; zeros "absorb" (a.zipWith (fun a s => (a + s).a) sw); let _ ← band "range" sw.getLast!.a (nat (2 ^ 64 - 2 ^ (LR - 4))) (cs 0)
  let (top, p) ← tops S 0; let sqs := fun n => it n fun x : F => x * x; let r := sqs (o + 11) p; let ir := sqs o (← finv p); let q := sqs o (← finv (p + 1)); let th := 1 :: r.drop (o + 9); let nb := fun (b : Bool) => if b then (1 : F) else 0
  -- ties
  let (x, v) ← rnds 2 (r.take o ++ R 6 (fun b => let x := p2 (2 ^ b); kF (cs (kmul x (inv (x ^^^ 1))))) ++ sl r o 9) (prod (pw2 1 (R S.MR (sw[11 + 6 * ·]!))) (r.drop o) (R 9 fun b => nb (!Nat.testBit 47 b)))
  let xz := sl x o 6; let y := x.drop (o + 6); let (m, c1) ← recv 2; let c2 : F := c1 * c1; let hm : F := y[7]! * y[8]!; let h : F := hm + y[7]!; let h1 : F := h + y[8]! + 1; let sq := fun (l : List F) b k => mats (eqf (sl l b k)); let el := sq y 0 2; let et := sq y 2 2; let La := tens et el; let Q := sq y 4 3
  let TE := (fams S).flatten; let kv := fun (e : Nat × Nat) (x : F) => sk (.ofNat 64 e.2) ((e.1 % 3).repeat F.y x)
  let cn := fun k j => dt (R 16 fun a => sumF (TE.filterMap fun e => if e.w < (0 : Int) ∧ (e.q, e.lam, e.ka / 3) = (k, a, j) then some (kv (e.ka, e.co) (1 :: sw)[Int.toNat (-1 - e.w)]!) else none)) La
  let v := dt [m[0]!, c2] [m[1]! + c1, ml h1 (dt Q (R 8 fun k => dt th.tail [cn k 1, cn k 2] (cn k 0))) m[1]!] v
  let u := x.zipWith (· * ·) ir; let w := x.zipWith (fun (x q : F) => (x + 1) * q) q; let w0 := c2 * h1 * (y[6]! + Q[4]! + (1 : F)); let nx := dt ((w.zip x).scanl (fun (P : F) (w, x) => P * (w + x + 1)) 1) (u.zipWith (· + ·) x)
  let (rI, lf, v) ← layers (y.take 2 ++ x.take 4 ++ sl x (4 + LJ) (LR - 4) ++ sl y 2 2 ++ sl x 4 LJ) [w0, w0.y, w0.y.y, w0 * th[1]!] v
  -- lincheck: the table of weights at the point pt
  let (pt, v) ← (List.range 15).foldlM (fun (o, v) _ => do let (h, y) ← recv 2; pure (y :: o, ml y (ml y h[1]! (v + h[1]!)) h[0]!)) ([], v)
  let zl := sq pt 0 3; let z2 := sq pt 3 2; let zh := tens (sq pt 5 1) z2; let ll := sq pt 6 2; let lh := sq pt 8 2; let T := tens (sq pt 12 3) (sq pt 10 2); let xl := mat (pw2 1 zl); let u0 := xz[5]!; let p0 := pt[5]!
  let ks := ((TE.filter (0 ≤ ·.w)).map fun e => (e.ka, e.co)).eraseDups; let tb := [[c1, c2, 0, nx, prod 1 u w, u0 + 1, u0], Q, La ++ tens (eqf (sl rI (LR + 2) 2)) (eqf (rI.take 2)), ks.map fun e => kv e th[e.1 / 3]!, T, lh, ll, zl ++ [xl], zh ++ [p0 + 1, p0]]
  let pr := fun T => prts (fun s i => if i < 256 then tb[s]![i]! else pw2 8 (R 8 fun j => nb (i.testBit j) * zh[j]!)) 20 (srt T); let dp := fun n (p : List (F × F)) => dt p.unzip.1 p.unzip.2 0 n; let ev := fun T => fin (srt T) (pr T)
  let at' := fun (w : Nat) => [w / 16 + 1, w / 4 % 4 + 1, w % 4 + 1]; let lw := R 21 fun l => ev (R 15 fun a => [0, 0, 17 + a, 0] ++ at' (src a l) ++ [0, 0]); let cl := mats (R 5 fun x => sumF (R 5 fun y => lw.getD (x + 5 * y) 0))
  let fam := fun wd => (fams S).flatMap fun f => let T := f.filter fun e => 0 ≤ e.w ∧ (e.vw = 0 && e.j = 255) = wd; if T.isEmpty then [] else pr (T.map fun e =>
    [if e.t < 2 then e.t + 1 else if e.rf = 0 then 0 else 3 + e.rf, e.q + 1, e.lam + 1, ks.idxOf (e.ka, e.co) + 1] ++ at' e.w.toNat ++ if wd then [0, 0] else if e.vw = 1 then [e.j % 8 + 1, e.j / 8 + 1] else [9, 257 + e.j])
  let om := ml h1 (dp 0 (fam false ++ [(dp 0 (fam true), xl * pw2 8 zh)])) (lf.c * tab0 lf (R 25 fun l => lw.getD l 0 + cl[(l + 4) % 5]!) cl zl zh)
  -- bit rows: adders of the tag's call, borrows
  let a8 := sq xz 0 3; let a4 := sq xz 3 2; let k := y[1]!; let aq : F := c1 + 1; let aP : F := c2 + 1; let L0 := R 8 fun j => dt a8 (zl.drop j); let L1 := R 8 fun j => dt (a8.drop (8 - j)) zl; let H := R 4 fun j => dt a4 (z2.rotateLeft j)
  let e0 := a8[0]! * a4[0]!; let tp := e0 * zl[7]! * z2[3]!; let c0 := L0[0]! * H[0]!; let cS := dt [L0[7]!, L1[7]!] [H[3]!, H[0]!] tp
  let cq := R 32 fun j => let i := (j + 31) % 32; dt [L0[j % 8]!, L1[j % 8]!, aq * L0[i % 8]!, aq * L1[i % 8]!, aq * e0 * zl[i % 8]!] [H[j / 8]!, H[(j / 8 + 1) % 4]!, H[i / 8]!, H[(i / 8 + 1) % 4]!, z2[i / 8]!]
  let w0 := u0 * p0; let s1 := y[0]! + pt[6]!; let kk := k * pt[7]!; let eh : F := u0 + p0 + 1; let g0 : F := eh * (s1 + 1); let g1 := ml s1 (u0 + p0) (w0 + p0); let cg := [g0, g1, g0 + eh, g1 + u0 + p0]
  let T1 := R 8 fun j => dt (sl Q j (7 - j)) (T.drop 18); let T0 := R 8 fun j => ml Q[7]! T[25 - j]! T1[j]!
  let ch := R 2 fun d => dt et (R 4 fun t =>
    let y := R 5 fun s => dp t ((List.range (8 - min t 1)).filterMap fun D => if s = 4 ∨ D ≠ 0 ∨ s < t + d then let g := if d = 1 then [0, 16, 24, 40, 48] else [0, 12, 19, 31, 38]
      some ((if s = 4 then Q else if t = 0 then T0 else T1)[D]!, cq[(g[4]! * D + g[t + d]! + 64 - g[s % 4]!) % 32]!) else none)
    dt [cg[(1 + 2 * d) * (t / 2) % 4]!, cg[(1 + 2 * d) * (t / 2 + 3) % 4]!] [dt [y[0]!, y[1]!, y[4]!] [lh[0]!, lh[1]!, T[17]! * lh[2]!], dt (sl y 2 2) (lh.drop 2)])
  let ek : F := k + pt[7]! + 1; let q7 := Q[7]! * T[25]!; let hi := dt (et.drop 2) (lh.drop 2); let ss := g0 * ek * dt [T1[0]!, q7] [dt et lh, et[0]! * lh[0]!]; let em := sq y 1 2; let QM := sq y 3 3; let pm := sq pt 7 2; let eg := mats (eqf [u0, y[0]!])
  let SM := R 7 fun j => T[26 + j / 2]! * (pt[9]! + nb (j % 2 = 0)); let pa := (k + (1 : F)) * dt et pm * dt Q SM
  let pp := dt [g0, kk * (g0 + eh)] [ml (kk * T1[0]!) (dt [et[1]!, et[3]!] [lh[0]!, lh[2]!]) pa, dt [T1[0]! * et[2]!, dt (Q.take 7) (T.drop 17) * et[0]!] [lh[1]!, lh[3]!]]
  let sM := dt em pm * dt QM SM; let pM := (pt[7]! + (1 : F)) * dt [dt (QM.take 7) (T.drop 18), dt (QM.take 7) (T.drop 17)] [dt em.tail lh, em[0]! * lh[3]!]
  let mw := R 9 fun j => if j = 8 then T[16]! * lh[3]! * (ll[3]! * (p0 + (1 : F))) else let w := T[15]! * lh[0]! * ll[j / 2]!; if j % 2 = 1 then w * p0 else w + w * p0
  let ym := R 7 fun i => dp 0 ((msc i).map fun e => (em[e.2 / 8 * 2 + e.2 % 2]! * eg[e.2 / 2 % 4]!, mw[e.1]!)); let cu := ml (aq + c2) cS c0; let cp := ml aP cS c0
  let e2 : F := (s1 + 1) * ek; let ZE := c0 * eh * e2; let ZS := dt [e2 * eh, tp] [cS, dt [e2, dt el.tail ll] [u0 + w0, p0 + w0]]
  let om := dt [h, hm * (y[6]! + (1 : F))] [dt [pt[7]! + kk, k + kk, cu, cp] [ch[0]!, ch[1]!, ss, pp]
    (dt [q7 * hi, Q[7]! * T[15]! * ZE] [ml (c1 + c2) ZS ZE, dt [c1, aP] [dt (et.drop 2) [lh[1]!, lh[0]!], dt (et.drop 2) [lh[0]!, lh[2]!]]]), dt [g0, cq[0]!] [dt [cu, cp] [sM, pM], dt QM ym]] om
  for x in tb[2]![31]! :: cq do zero "unused" (x + x)  -- x + x = 0 in characteristic 2, so this checks nothing; it keeps in the text values that the circuit computes, though it uses only some
  let w ← hint "end"; zero "end" (ml om w v); opn S top (pt.take 10 ++ sl rI (LR + 4) LJ ++ pt.drop 10 ++ sl rI 2 LR) w sw.getLast!
/-- "J LR fb,t,d,g;..[/rho,A[,mm]]" -/
def Sh.read (s : String) (m : Nat) (chid : List Nat) : Option Sh := do
  let [j, l, s] := s.splitOn " " | none
  let h := s.splitOn "/"; let ns := fun (s : String) => (s.splitOn ",").mapM String.toNat?; let e ← ns (h.getD 1 "0")
  pure ⟨← j.toNat?, ← l.toNat?, e.getD 0 0, e.getD 1 0, e.getD 2 0, m, chid, ← (h[0]!.splitOn ";").mapM fun x => match ns x with | some [a, b, c, d] => some (a, b, c, d) | _ => none⟩
/-- the fixed format: 4 x 1,024 rows, 8 runs -/
def pinned (chid : List Nat) : Sh := ⟨4, 10, 0, 0, 0, 8, chid, rung([(0, 45, 15, 20), (4, 32, 14, 16), (4, 24, 13, 18)], [(0, 61, 15, 19), (4, 44, 14, 16), (4, 34, 13, 15)])⟩
def run (all : Bool) : St := ((verify S).run { all, cv := (fd S).map cs }).2
/-- ports: hr, then ka and (lo, be, 0, 0) a run -/
def view (all : Bool) : Stm := ⟨(run S all).z.toList.map (·.2), [], ws 0 193 4 ++ (R S.MR fun j => ws 0 (199 + 6 * j) 6 ++ [cs 0, cs 0]).flatten⟩
/-- THE CHILD'S VERIFIER -/
def stm : Stm := view S true
/-- the same cut in two: calls as events, and view S false -/
def text : IndexedVerifierText.Text := let n := 6 + 6 * S.MR; ⟨fd S, (run S false).sp.toList, fun l => (S.w l - 5) / 8, S.w, (S.lv[·]!.2.2.1), 1 + n / 8, n % 8, 193 + n, S.LR - 4, 2 ^ 20, []⟩
/-- THE CHECK of the cut form (the view may own no block); pc = port columns; m, p, L are advice -/
def checkCut (T : Array RowChecker.Row) (cap : Nat) (find : RowChecker.Row → Nat) (pc : List Nat) (m : HiddenVerifierText.Map) (p : Prog) (L : Lay) : Bool :=
  IndexedVerifierText.check (text S) T cap find m && p.port.map (·.2) == pc && CompiledCircuits.check T 0 (view S false) find p { L with var := fun i => vr (m.c i) }
end CompiledCircuits.ServiceTables
