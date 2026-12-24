import LedgerRules.SpanVerifier
/-! The capped recursive design: the text of a node (frame, the verifier of each child, fold), narrow shapes, tagged counters. A program that lists terms that vanish (z) and the calls made (c, by owner).
    ev is advice (columns, how an honest party fills the variables) and enters no theorem. Keys of transcript, leaf and root calls are free variables. -/
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf List
open CompiledCircuits.FrameRows (xr)
/-- aux word; value of a variable; word of the proof; call (first output, aux words freed, node, outputs, arguments); adder; unread block; copy -/
inductive Ev | w (v : Nat) | d (v : Nat) (t : Tm) | p (v : Nat) | c (v : Nat) (fr nd : Bool) (n : Nat) (a : List Tm) | a (v : Nat) | k | s (i : Nat)
abbrev Cu := K × K × Dg × Dg × Dg
def lfK (n f : Nat) : K := n64 (n + 2 ^ 32 * f)
/-- the call that an op makes on the values x -/
def cuo (o : Opc) (x : List K) : Cu := match o with
  | .call n f _ => (x.getD 0 0, lfK n f, dg x 1, dg x 5, dg x 9)
  | .node f => (x.getD 0 0, lfK 64 f, dg x 1, dg x (if x.getD 5 0 = 1 then 10 else 6), dg x (if x.getD 5 0 = 1 then 6 else 10))
  | _ => (0, 0, dg [] 0, dg [] 0, dg [] 0)
/-- a logged call: op and arguments (the log holds the term) -/
structure Cq where
  o : Opc
  a : List Tm
def Cq.v (c : Cq) (ρ : Env) : Cu := cuo c.o (c.a.map (·.v ρ))
instance : CoeFun Cq fun _ => Env → Cu := ⟨Cq.v⟩
structure S where
  nv : Nat := 9000
  z : List Tm := []
  c : List (Nat × Cq) := []
  ev : Array Ev := #[]
structure M (α : Type) where
  run : S → α × S
  mono : ∀ s, s.z ⊆ (run s).2.z ∧ s.c ⊆ (run s).2.c
instance : Monad M where
  pure a := ⟨fun s => (a, s), fun _ => ⟨Subset.refl _, Subset.refl _⟩⟩
  bind p f := ⟨fun s => let x := p.run s; (f x.1).run x.2, fun s => ⟨(p.mono s).1.trans ((f _).mono _).1, (p.mono s).2.trans ((f _).mono _).2⟩⟩
def zeros (l : List Tm) : M Unit := ⟨fun s => ((), { s with z := l ++ s.z }), fun _ => ⟨subset_append_right .., Subset.refl _⟩⟩
def log (o : Nat) (c : Cq) : M Unit := ⟨fun s => ((), { s with c := (o, c) :: s.c }), fun _ => ⟨Subset.refl _, subset_cons_self ..⟩⟩
/-- n fresh variables -/
def fresh (n : Nat) (e : Nat → List Ev) : M Nat := ⟨fun s => (s.nv, { s with nv := s.nv + n, ev := s.ev ++ e s.nv }), fun _ => ⟨Subset.refl _, Subset.refl _⟩⟩
def note (e : List Ev) : M Unit := do let _ ← fresh 0 fun _ => e; pure ()
/-- a test on sizes; if it fails no file passes -/
def need (b : Bool) : M Unit := zeros [cs (if b then 0 else 1)]
def mp {α β} (f : α → M β) : List α → M (List β)
  | [] => pure []
  | a :: l => do let b ← f a; let r ← mp f l; pure (b :: r)
def fl {α β} (f : β → α → M β) : β → List α → M β
  | b, [] => pure b
  | b, a :: l => do let c ← f b a; fl f c l
def R {α} (n : Nat) (f : Nat → α) : List α := (range n).map f
def c64 (n : Nat) : Tm := cs (.ofNat 64 n)
def sc (c : K) (a : Tm) : Tm := ap (.sc c) [a]
def gk (l : List Tm) (i : Nat) : Tm := l.getD i (cs 0)
def q4 (l : List Tm) (o : Nat) : D Tm := ⟨gk l o, gk l (o + 1), gk l (o + 2), gk l (o + 3)⟩
def lin (c : K) (l : List (K × Tm)) : Tm := ap .xor (cs c :: l.map fun x => sc x.1 x.2)
def eqs (a b : List Tm) : M Unit := zeros (zipWith xr a b)
/-- variables with the values h; in aux words (w) or in the next call that reads them -/
def vars (w : Bool) (h : List Tm) : M (List Tm) := do let v ← fresh h.length fun v => h.zipIdx.flatMap fun x => [.d (v + x.2) x.1, .w (v + x.2)].take (1 + w.toNat); pure (R h.length fun i => FrameRows.v (v + i))
def news (n : Nat) : M (List Tm) := do let v ← fresh n fun v => R n fun i => .p (v + i); pure (R n fun i => FrameRows.v (v + i))
def hint (k n : Nat) (a : List Tm) : List Tm := let t := ap (.ext k) a; R n (.out · t)
def copy (a : D Tm) : M (D Tm) := do let v ← vars false a.l; eqs v a.l; pure (q4 v 0)
structure E where (a b c : Tm)
def E.l (x : E) : List Tm := [x.a, x.b, x.c]
def Z : E := ⟨cs 0, cs 0, cs 0⟩
def k (a : Tm) : E := ⟨a, cs 0, cs 0⟩
def O : E := k (cs 1)
instance : Add E := ⟨fun x y => ⟨x2 x.a y.a, x2 x.b y.b, x2 x.c y.c⟩⟩
def E.sc (c : K) (x : E) : E := ⟨NodeText.sc c x.a, NodeText.sc c x.b, NodeText.sc c x.c⟩
def E.y (x : E) : E := ⟨x.c, xr x.a x.c, x.b⟩
def g (l : List E) (i : Nat) : E := l.getD i Z
def el (m : List Tm) (o : Nat) : E := ⟨gk m o, gk m (o + 1), gk m (o + 2)⟩
def els (m : List Tm) (n : Nat) : List E := R n fun i => el m (3 * i)
def fd (p : List (E × E)) (c : E) : List Tm := let t := ap .fdot (p.flatMap (fun x => x.1.l ++ x.2.l) ++ c.l); [.out 0 t, .out 1 t, .out 2 t]
def is (p : List (E × E)) (c : E) : M Unit := zeros (fd p c)
def elem (h : List Tm) : M E := do let v ← vars true h; pure (el v 0)
@[irreducible] def live (v : Nat) : Bool := v < 2 ^ 60
def row8 (p : List (E × E)) (c : E) : M E := fresh 0 (fun _ => []) >>= fun v => if live v then elem (fd p c) >>= fun y => is p (c + y) >>= fun _ => pure y else pure (el (fd p c) 0)
def dotN : Nat → List (E × E) → E → M E
  | 0, _, c => pure c
  | n + 1, p, c => do let y ← row8 (p.take 8) c; dotN n (p.drop 8) y
def dot (p : List (E × E)) (c : E := Z) : M E := dotN ((p.length + 7) / 8) p c
def mad (a b : E) (c : E := Z) : M E := dotN 1 [(a, b)] c
def setN (f : Nat → Nat) : M Unit := ⟨fun s => ((), { s with nv := f s.nv }), fun _ => ⟨Subset.refl _, Subset.refl _⟩⟩
/-- unless z, products are terms that no row holds (values that nothing reads) -/
def gho {α} (z : Bool) (p : M α) : M α := if z then p else do setN (· + 2 ^ 60); let a ← p; setN (· - 2 ^ 60); pure a
def isK (u : K) : E → Bool | ⟨.app (.cst a) .nil, .app (.cst b) .nil, .app (.cst c) .nil⟩ => a = u ∧ b = 0 ∧ c = 0 | _ => false
/-- mad; no row if a factor is the constant 0 or 1 -/
def mz (a b : E) (c : E := Z) : M E := if isK 0 a ∨ isK 0 b then pure c else if isK 1 a then pure (b + c) else if isK 1 b then pure (a + c) else mad a b c
def dz (p : List (E × E)) : M E := dot (p.filter (!isK 0 ·.2))
def mulk (a b : Tm) : M Tm := do let v ← vars true [ap .dot [a, b]]; is [(k a, k b)] (k (gk v 0)); pure (gk v 0)
def div (a b : E) : M E := do let q ← elem (hint 1 3 (a.l ++ b.l)); is [(q, b)] a; pure q
/-- bits lo..63 of w; the others are 0 -/
def bits (w : Tm) (lo : Nat) : M (List Tm) := do
  let v ← fresh (64 - lo) fun v => (R (64 - lo) fun i => [.d (v + i) (ap (.tst (lo + i)) [w]), .w (v + i)]).flatten
  let b := R (64 - lo) fun i => ap (.bit (v + i)) []; zeros [xr w (lin 0 (R (64 - lo) fun i => (.twoPow 64 (lo + i), gk b i)))]; pure b
def iter (f : E → M E) : Nat → E → M (List E)
  | 0, x => pure [x]
  | n + 1, x => do let y ← f x; let l ← iter f n y; pure (x :: l)
def pows (x : E) (n : Nat) : M (List E) := do let l ← iter (mad · x) (n - 1) x; pure (O :: l)
def prod : List E → M E
  | [] => pure O
  | x :: l => fl (mad · ·) x l
def cut {α} (n : Nat) (l : List α) : List (List α) := R ((l.length + n - 1) / n) fun i => (l.drop (n * i)).take n
def foM (v r : List E) : M E := do let u ← fl (fun v x => mp (fun p => mad x (g p 0 + g p 1) (g p 0)) (cut 2 v)) v r; pure (g u 0)
def eqAt (r : List E) (i : Nat) : M E := prod (r.zipIdx.map fun x => if i.testBit x.2 then x.1 else x.1 + O)
def eqPad (a r : List E) : List E := r.zipIdx.map fun x => x.1 + g a x.2 + O
def eqM : List E → Nat → M (List E)
  | [], _ => pure [O]
  | x :: r, n => do let t ← eqM r ((n + 1) / 2); let u ← mp (fun e => do let p ← (if r.isEmpty then pure x else mad e x); pure [e + p, p]) t; pure (u.flatten.take n)
def mlM (v r : List E) : M E := do
  let u ← fl (fun v x => if v.length ≤ 8 then do need (v.length ≤ 2 ^ x.length); let y ← foM v x; pure [y] else do let e ← eqM x (2 ^ x.length); mp (fun c => dot (c.zip e)) (cut (2 ^ x.length) v)) v (cut 3 r); pure (g u 0)
def horner (x : E) : List E → M E
  | a :: b :: l => do let y ← horner x (b :: l); mad y x a
  | l => pure (g l 0)
def tens (mul : E → E → M E) (s : List E) : M (List (List E)) := mp (fl (fun t x => do let u ← mp (mul · x) t.tail; pure (t ++ x :: u)) [O]) (cut 3 s)
def tfold (v : List E) (tb : List (List E)) : M E := do let u ← fl (fun v t => mp (fun c => dot (c.tail.zip t.tail) (g c 0)) (cut t.length v)) v tb; pure (g u 0)
def kap (r : List E) : M (List E) := mp (fun x => div (x + O) x) r
/-! calls -/
def V4 (ρ : Env) : D Tm → Dg := mapD (·.v ρ)
def outv (w : Nat) (o : Opc) (n : Nat) (fr nd : Bool) (a : List Tm) : M (List Tm) := do
  let u := fun v => ap o (a ++ [c64 v]); let v ← fresh n fun v => .c v fr nd n a :: R n fun i => .d (v + i) (.out i (u v)); log w ⟨o, a ++ [c64 v]⟩; let y := R n fun i => FrameRows.v (v + i); eqs y (R n (.out · (u v))); pure y
def call (o : Nat) (t : Tm) (n f : Nat) (hi : Bool) (x p q : D Tm) : M (List Tm) := do
  outv o (.call n f hi) (if hi then 8 else 4) (!hi) false (t :: (x.l ++ p.l ++ q.l))
def node (o : Nat) (t : Tm) (f : Nat) (x u : D Tm) (b : Tm) : M (D Tm) := do
  let s ← news 4; let s := q4 s 0
  let y ← outv o (.node f) 4 false true (t :: (x.l ++ b :: (u.l ++ s.l))); pure (q4 y 0)
def lfk (i n : Nat) : Nat × Nat := let l := (n - 1) / 8; (if i = l then 8 * (n - 8 * l) else 64, 16 + (i % 16 == 0).toNat + 2 * (i == l || i % 16 == 15).toNat + 8 * (i == l && l < 16).toNat)
/-- class, block, length, flags; ends a segment; that segment starts with a root -/
structure G where
  (cl bk ln fl : Nat)
  (en cm : Bool)
def stepC (n m : Nat) (e f : Bool) : List G := R ((m + 11) / 8) fun b => ⟨n, b, (lfk b (m + 4)).1, (lfk b (m + 4)).2, e && b == (m + 3) / 8, f⟩
def calls : Nat → List (Nat × Bool) → List G
  | _, [] => []
  | n, s :: l => (range ((s.1 + 123) / 124)).flatMap (fun j => stepC (n + j) (min 124 (s.1 - 124 * j)) (j == (s.1 - 1) / 124) s.2) ++ calls (n + (s.1 + 123) / 124) l
/-- who owns the calls; rank; domain -/
structure Ow where
  o : Nat
  rk : Tm
  dm : Nat
def Ow.ct (w : Ow) (ro cl bk : Nat) (x := 0) : Tm := xr (c64 (65536 * (bk + 65536 * (cl + 4096 * (ro + 8 * (w.dm + 65536)))) + x)) (sc (.twoPow 64 55) w.rk)
def key (q n : Nat) : M (D Tm) := do let v ← vars false (hint 9 4 [c64 q, c64 n]); pure (q4 v 0)
/-- calls left, state, the last call -/
structure Ts where
  L : List G
  (st x p q : D Tm)
  g : G
variable (w : Ow) (ro : Nat)
def abL (f : Bool) : List G → D Tm → List Tm → M Ts
  | [], v, _ => do need false; pure ⟨[], v, v, v, v, ⟨0, 0, 0, 0, f, f⟩⟩
  | a :: L, v, m => do
    let e := if a.bk = 0 then 4 else 0; let n := a.ln / 8 - e; need (n ≤ m.length ∧ a.cm = f ∧ (a.en → n = m.length)); let c ← copy v; let y ← key 0 a.cl; let z ← vars false (replicate (8 - e - n) (cs 0)); let u := m.take n ++ z
    let x := if a.bk = 0 then y else c; let p := if a.bk = 0 then c else q4 u 0; let q := q4 u (4 - e); let o ← call w.o (w.ct ro a.cl a.bk) a.ln a.fl false x p q
    if a.en then pure ⟨L, q4 o 0, x, p, q, a⟩ else abL f L (q4 o 0) (m.drop n)
def ab (t : Ts) (m : List Tm) (f := false) : M Ts := do need (!f || t.L.head?.all fun a => a.bk = 0 ∧ a.ln = 64); abL w ro f t.L t.st m
def rd (t : Ts) (n : Nat) (f := false) : M (List Tm × Ts) := do let m ← news n; let t ← ab w ro t m f; pure (m, t)
def Ts.ch (t : Ts) : E := ⟨t.st.a, t.st.b, t.st.c⟩
/-- the state, then n output blocks -/
def sq (t : Ts) (n : Nat) (hi := true) : M (List Tm) := do need (n < 255); let l ← mp (fun j => call w.o (w.ct ro t.g.cl t.g.bk (j + 1)) t.g.ln t.g.fl hi t.x t.p t.q) (range n); pure (t.st.l ++ l.flatten)
abbrev Pd := List (Bool × E)
/-- rounds S; pads p on the coins; with pd the weights of the mask -/
def sr (pd : Bool) : List E → Ts → E → M (List E × E × Pd × Ts)
  | [], t, c => pure ([], c, [], t)
  | p :: l, t, c => do
    let m ← rd w ro t 6; let r := p + m.2.ch; let u ← mad r (el m.1 3) (c + el m.1 3); let c ← mad r u (el m.1 0); let y ← (if pd then mad r r r else pure Z)
    let o ← sr pd l m.2 c; pure (r :: o.1, o.2.1, (true, r) :: (false, O) :: (false, y) :: o.2.2.1, o.2.2.2)
def er : List E → Ts → E → M (List E × E × Pd × Ts)
  | [], t, c => pure ([], c, [], t)
  | a :: l, t, c => do
    let m ← rd w 1 t 6; let x := m.2.ch; let u ← mad x x a; let c ← dot [(a + x, el m.1 0), (u, el m.1 3)] c
    let o ← er l m.2 c; pure (x :: o.1, o.2.1, (false, a + x) :: (false, u) :: o.2.2.1, o.2.2.2)
def clsw (i : Nat) : K := (LedgerRules.BackendDecider.cls .z i).a.toBitVec &&& ~~~1#64
/-- blocks b.. of a keyed hash of the words m from the chaining value v -/
def blks (cl : Nat) (m : List Tm) : Nat → Nat → D Tm → M (D Tm)
  | 0, _, v => pure v
  | c + 1, b, v => do let o ← call w.o (w.ct ro cl b) (lfk b m.length).1 (lfk b m.length).2 false v (q4 m (8 * b)) (q4 m (8 * b + 4)); blks cl m c (b + 1) (q4 o 0)
def par (cl : Nat) (ky : M (D Tm)) (v : Nat → D Tm) : Nat → Nat → Nat → Bool → M (D Tm)
  | 0, a, _, _ => pure (v a)
  | h + 1, a, n, f => if n ≤ 2 ^ h then par cl ky v h a n f else do
    let p ← par cl ky v h a (2 ^ h) false; let q ← par cl ky v h (a + 2 ^ h) (n - 2 ^ h) false; let x ← ky; let o ← call w.o (w.ct ro (cl + 2 ^ h) a) 64 (20 + 8 * f.toNat) false x p q; pure (q4 o 0)
def nds (l : Nat) (b : List Tm) : Nat → D Tm → M (D Tm)
  | 0, u => pure u
  | h + 1, u => do let u ← nds l b h u; let x ← key 1 (h + 1); node w.o (w.ct 3 (32 * l + (h + 1)) 0) 27 { x with a := xr (cs (clsw (h + 1))) (gk b (h + 1)) } u (gk b h)
def cbK (i : Nat) : K := (LedgerRules.BackendDecider.cb.getD i 0).toBitVec
def omK (x : Nat) : K := (range 24).foldr (fun i s => if x.testBit i then cbK i ^^^ s else s) 0
/-- queries j.. of tree l: f runs on the words and the points of each; gives the results and the chaining values -/
def qs {α} (l d t W m : Nat) (b : List Tm) (f : List Tm → List Tm → M α) : Nat → Nat → D Tm → M (List (α × D Tm))
  | 0, _, _ => pure []
  | n + 1, j, c => do
    let y := R d fun i => gk b (j * d + i); let x ← news W; let a ← key 1 0; let u ← blks w 2 (32 * l) (x ++ [lin (.ofNat 64 (l * 2 ^ 40 + j * 2 ^ d)) (R d fun i => (.twoPow 64 i, gk y i))]) (W / 8 + 1) 0 a
    let u ← nds w l y (d - 1) u; let e ← key 1 31; let u ← node w.o (w.ct 4 (32 * l) j) (lfk j (8 * t)).2 (if j % 16 = 0 then e else c) u (gk y (d - 1))
    let a ← f x (R m fun s => lin (omK (j * 2 ^ d / 2 ^ s)) (R (d - s) fun i => (cbK i, gk y (s + i)))); let r ← qs l d t W m b f n (j + 1) u; pure ((a, u) :: r)
def opn {α} (s : Ts) (l d t gr W m : Nat) (root : D Tm) (f : List Tm → List Tm → M α) : M (List α × E) := do
  let n := (gr + t * d + 63) / 64; need (0 < d ∧ gr < 64 ∧ t * 2 ^ d ≤ 2 ^ 24); let u ← sq w 1 s ((n + 6) / 8); let b ← mp (fun i => bits (gk u i) (if i = 0 then gr else 0)) (range n)
  let r ← qs w l d t W m b.flatten f t 0 root; let y ← par w 5 (32 * l) (key 1 31) (fun a => (r.map (·.2)).getD (min (16 * a + 15) (t - 1)) root) 4 0 ((t + 15) / 16) true; eqs y.l root.l; pure (r.map (·.1), el u n)
/-- the shape, as Shp; dm = its domain -/
structure Sp where
  zk : Bool
  (dm nb R ns H k0 d0 t0 g0 kk d1 t1 g1 r mm mh mq li : Nat)
def Sp.k1 (s : Sp) : Nat := 2 ^ s.mm * s.H + s.r
def Sp.k2 (s : Sp) : Nat := 2 ^ s.mm * (s.H + 3) - 1
def Sp.nk (s : Sp) : Nat := if s.zk then s.R + 2 + s.ns else 0
def Sp.w0 (s : Sp) : Nat := s.ns + s.R + if s.zk then 3 else 0
def Sp.sg (s : Sp) : List (Nat × Bool) := let S := fun n => replicate n (6, false); let Z := fun n => if s.zk then [(n, false)] else []
  [(8, false), (4 + s.nk, true), (189, false)] ++ S (s.nb + 8) ++ Z 6 ++ [(18, false)] ++ S 8 ++ Z 3 ++ [(192, false)] ++ S s.k0 ++ Z 6 ++ [(4, true), (s.k1 + 1, false)] ++ S (s.kk + s.mm) ++ [(3 * s.H, false), (s.k2 + 1, false)] ++ S (s.li + s.mq)
def kp (a : K) : Nat → K | 0 => a | n + 1 => kp (kmul a a) n
def kinv (a : K) : K := (range 63).foldl (fun s i => kmul s (kp a (i + 1))) 1
def frK (b : Nat) : K := let x := BitVec.twoPow 64 (2 ^ b); kmul x (kinv (x ^^^ 1))
def dwK (i : Nat) : K := kinv ((range 3).foldl (fun s b => kmul s (frK (3 + b) ^^^ if i.testBit b then 0 else 1)) 1)
def dual : Array (Array K) := (Array.range 64).map fun j => (Array.range 64).map fun b => kp (.twoPow 64 b) ((64 - j) % 64)
def ZS (n : Nat) : List E := replicate n Z
variable (s : Sp)
/-- a round of the hiding shape alone -/
def zr (n : Nat) (t : Ts) : M (List Tm × Ts) := if s.zk then rd w 1 t n else pure ([], t)
structure Fo where
  (mu z s6 al a8 s0 l2 v1 g0 g1 c : E)
  (xz cf rl s sel : List E)
  P : Pd
  t : Ts
def front (xs : List Tm) (t : Ts) : M Fo := do
  let ps ← iter (fun p => mad p p) (s.nb + 2) t.ch; let mu ← pows (g ps (s.nb + 2)) 2
  let m ← rd w 1 t 189; let z := m.2.ch; let zp ← iter (fun p => mad p p) 6 z; let s6 := g zp 6 + g zp 4 + (g zp 2 + z); let _ ← div O s6; let c ← horner z (els m.1 63); let c ← mad c s6
  let x ← er w (R 6 (fun b => k (cs (frK b))) ++ ps.take (s.nb + 2)) m.2 c
  let q ← zr w s 6 x.2.2.2; let l1 := if s.zk then q.2.ch else Z; let c ← mad l1 (el q.1 3) (el q.1 0); let c ← mad l1 c x.2.1; let l11 ← mad l1 l1
  let v ← rd w 1 q.2 18; let ap ← pows v.2.ch 8; let e := fun i => el v.1 (3 * i)
  let c ← dot [(e 0, e 1 + g ap 1), (e 1, g ap 2)] c; let p1 ← mad l1 (g ap 1); let p2 ← mad l1 (g ap 2)
  let u ← mad (g mu 1) (e 3) (g ap 3); let c ← dot [(e 2, u), (e 3, g ap 4)] c; let p3 ← mad l1 (g ap 3); let p4 ← mad l1 (g ap 4)
  let u ← mad (g mu 2) (e 5) (g ap 6); let c ← dot [(e 4, u), (e 5, g ap 7)] c; let p5 ← mad l1 (g ap 6); let p6 ← mad l1 (g ap 7)
  let u ← foM (xs.map k) (x.1.take 3); let c ← mad u (g ap 8) c
  let e ← eqM ((x.1.drop 3).take 3) 8; let dc ← mad (g mu 2) (g e 0); let d ← mp (fun i => do let a ← mad (g ap 6) (g e i); let b ← mad (g ap 7) (g e i); pure (a.sc (dwK i), b)) (range 8)
  let r ← sr w 1 true (ZS 8) v.2 c; let s0 ← prod r.1; let q ← zr w s 3 r.2.2.2; let l2 := if s.zk then q.2.ch else Z; let c ← mad l2 (el q.1 0) r.2.1
  let m ← rd w 1 q.2 192; let y := els m.1 64; let u ← sq w 1 m.2 1 false; let sel := [g ap 1, g ap 2, O]; let v1 ← elem (hint 4 3 ((z :: sel ++ x.1.take 8 ++ r.1 ++ y).flatMap E.l))
  let a ← fl (fun a j => let f := fun (h : E → Tm) => lin 0 (R 64 fun i => ((dual.getD j #[]).getD i 0, h (g y i))); dot [(el u (4 * (j / 32)), ⟨f E.a, f E.b, f E.c⟩), (a, a)]) Z (range 64).reverse
  pure ⟨g mu 1, z, s6, g ap 1, g ap 8, s0, l2, v1, el u 0, el u 4, c + v1 + a, x.1, [g ap 3, g ap 4, g mu 1, g ap 5, Z, Z, Z, Z, dc.sc (dwK 0)] ++ ZS 7 ++ d.map (·.1) ++ d.map (·.2), r.1, y, sel,
    x.2.2.1 ++ [l1, l11, p1, p2, p3, p4, p5, p6].map (false, ·) ++ r.2.2.1 ++ [(false, l2)], m.2⟩
structure Op where
  (l3 c : E)
  (rr c0 r1 fin ri ra g0 g1 : List E)
  (sd gg g2 : List Tm)
  A : List (E × List Tm)
  D : List (E × List Tm × List Tm)
  P : Pd
/-- the rounds from the opening to the last; m = root and the words sent with it -/
def opening (m : List Tm) (t : Ts) (c : E) : M Op := do
  let r ← sr w 1 true (ZS s.k0) t c; let c0 ← eqM r.1 s.R; let q ← zr w s 6 r.2.2.2; let l3 := if s.zk then q.2.ch else O; let c ← mad l3 (el q.1 3) r.2.1; let c ← mad l3 c (el q.1 0)
  let us ← mp (fun i => dot ((c0 ++ [l3, l3.y, l3.y.y]).zip ((m.drop (4 + i)).map k))) (range s.ns)
  let rt ← rd w 1 q.2 4 true; let sd ← sq w 1 rt.2 ((2 * s.r + 5) / 8); let gg ← rd w 1 rt.2 (s.k1 + 1)
  let A ← opn w gg.2 0 s.d0 s.t0 s.g0 s.w0 (8 - s.k0 + s.nb) (q4 m 0) fun x p => do let y ← dot ((us ++ c0 ++ [l3]).zip (R (s.ns + s.R) (fun i => k (gk x i)) ++ [el x (s.ns + s.R)])); pure (y, p)
  let g0 ← pows A.2 s.t0; let c ← dot ((A.1.map (·.1)).zip g0.tail) c; let r1 ← sr w 1 false (ZS s.kk) gg.2 c; let c1 ← eqM r1.1 (2 ^ s.kk)
  let rb ← sr w 1 false (ZS s.mm) r1.2.2.2 r1.2.1; let h ← rd w 1 rb.2.2.2 (3 * s.H); let z0 := h.2.ch; let u ← vars true (hint 1 1 (O.l ++ (k z0.c).l)); is [(k z0.c, k (gk u 0))] O
  let ze ← iter (fun p => mad p p p) (s.mq - 1) z0; let g2 ← rd w 1 h.2 (s.k2 + 1); let fin := els h.1 s.H; need (2 ≤ s.mq ∧ s.H + 2 ≤ 2 ^ s.mq)
  let tb ← tens (mad · ·) ze; let a ← tfold (R (s.H + 2) fun a => k (gk g2.1 (2 ^ s.mm * a + 2 ^ s.mm - 1))) tb; let b ← tfold fin tb; let u ← prod (rb.1.map (· + O)); is [(a, u)] b
  let io ← mp (fun x => div O (x + O)) rb.1; let z1 := g ze 1 + z0
  let D ← opn w g2.2 1 s.d1 s.t1 s.g1 (3 * 2 ^ s.kk) (s.mm + s.mq) (q4 rt.1 0) fun x p => do
    let v ← dot (c1.zip (els x (2 ^ s.kk))); let u ← prod (zipWith (· + k ·) io p); let e ← elem (hint 3 3 ([u, v, z0, z1].flatMap E.l)); is [(u, v), (k e.b, z0), (k e.c, z1)] (k e.a)
    let y ← mulk (gk p s.mm) e.c; let y ← mulk (gk p s.mm) (xr y e.b); pure ((⟨cs 0, xr y e.a, cs 0⟩ : E), x, p)
  let g1 ← pows D.2 s.t1; let c ← dot ((D.1.map (·.1)).zip g1.tail) rb.2.1; let ri ← sr w 1 false (ZS s.li) g2.2 c; let ra ← sr w 1 false (ZS s.mq) ri.2.2.2 ri.2.1
  pure ⟨l3, ra.2.1, r.1, c0, r1.1 ++ rb.1, fin, ri.1, ra.1, g0.tail, g1.tail, sd, gg.1.take s.k1, g2.1.take s.k2, A.1, D.1, r.2.2.1⟩
def pos (i : Nat) : Nat := if i < 63 then 128 + i else if i < 94 then i + 34 else i + 97
def pads (et : List E) : Pd → List (E × E) → Nat → M E
  | [], q, _ => dot q
  | (true, x) :: P, q, i => do let y ← dot q; pads et P [(y, x)] i
  | (false, x) :: P, q, i => pads et P (q ++ [(x, g et (pos i))]) (i + 1)
/-- a factor of a term of the ring weight: prod (f.take n) · (l·ih + prod (f[n..n+3]) · (y·zh + prod (f.drop (n + 3)))), or the product of f if y and l are both 0; ring passes the zone factor as y and l2 as l -/
def rgM (n : Nat) (f : List E) (y zh l ih : E) : M E := if isK 0 y ∧ isK 0 l then prod f else do
  let u ← prod (f.drop (n + 3)); let u ← mad y zh u; let u ← prod (u :: (f.drop n).take 3); let u ← mad l ih u; prod (u :: f.take n)
def ring (rw : List E) (zh ih : E) : Nat → Nat → List E → E → M E
  | 0, _, _, a => pure a
  | n + 1, j, cv, a => do
    let nv := s.nb + 8; let cv ← (if j = 0 then pure cv else mp (fun x => mz x x) (cv.take (if j < 32 then nv + 4 else nv + 3))); let f := eqPad cv rw
    let u ← rgM (s.k0 + 5) f (g cv nv) zh (g cv (nv + 1)) ih
    let a ← mad u (g cv (if j < 32 then nv + 3 else nv + 2)) a; ring rw zh ih n (j + 1) cv a
/-- the weight of the front at the end point rw (rp without the row bits) -/
def weight (f : Fo) (o : Op) (rp rw : List E) (v2 : E) : M E := do
  let u ← prod (eqPad (rw.take 3) (f.xz.take 3)); let y ← eqAt (rw.drop 3) (32 * (if s.zk then 2 ^ s.k0 else 0) + 21); let u ← mad u y; let u ← mad u f.a8 v2; let a ← mad u f.s0
  let cv := f.rl ++ f.xz.drop 8; let y ← gho s.zk (eqAt (cv.drop (s.k0 + 8)) 0); let zh ← gho s.zk (eqAt (rw.drop (s.k0 + 8)) 0); let u ← gho s.zk (eqAt ((rw.drop (s.k0 + 5)).take 3) 2); let ih ← gho s.zk (mad u zh)
  let a ← ring s rw zh ih 64 0 (cv ++ [if s.zk then y else Z, f.l2, f.g1, f.g0]) a
  let et ← gho s.zk (eqM (rp.take 8) 256); let u ← mz f.l2 (g o.c0 (166 / 2 ^ (8 - s.k0) + 1)); let u ← mz u (g et 96); let a ← mz u zh a
  let u ← gho s.zk (horner f.z (R 63 fun j => g et (128 + j))); let u ← gho s.zk (pads et (f.P ++ o.P) [(u, f.s6)] 63); let u ← gho s.zk (mad u zh); mz a o.l3 (if s.zk then u else Z)
def closing (o : Op) (rp : List E) (a : E) : M Unit := do
  let kp ← kap rp; let e ← mp (fun x => prod (zipWith (k · + ·) x.2 kp)) o.A; let u ← dot (e.zip o.g0); let u ← prod (u :: rp); let fe ← mlM o.fin o.ra; let a ← fl (fun a x => mad a x a) (a + u) (o.ra.drop s.mh)
  let ki ← kap o.ri; let ka ← kap o.ra; let n := max s.k1 s.k2; let μ := 2 ^ s.mm; let ei ← eqM o.ri (3 * 2 ^ s.kk); let ea ← eqM o.ra ((n + μ - 1) / μ)
  let cj ← mp (fun i => fl (fun (u : E × Tm) (y : E × Nat) => do let a ← (if y.2 = 0 then pure u.2 else mulk u.2 u.2); let v ← mad u.1 (y.1 + k a); pure (v, a)) (k (gk o.sd (2 * i)), gk o.sd (2 * i + 1)) ki.zipIdx) (range (s.r + 1))
  let h := fun (n : Nat) (v : Nat → E) => mp (fun i => dot (R ((n - i + μ - 1) / μ) fun a => (v (i + μ * a), g ea a))) (range μ)
  let cj ← h (s.r + 1) (g (cj.map (·.1))); let gp ← h n fun i => ⟨gk o.gg i, gk o.g2 i, cs 0⟩
  let e ← mp (fun (x : (E × List Tm × List Tm) × E) => do
    let tb ← tens (fun a b => do let y ← mulk a.a b.a; pure (k y)) ((x.1.2.2.take s.mm).map k); let u ← dot ((x.1.2.1.map k).zip ei); let a ← tfold cj tb; let b ← tfold gp tb
    let y ← mad u a b; let z ← prod (zipWith (k · + ·) (x.1.2.2.drop s.mm) ka ++ [x.2]); pure (y, z)) (o.D.zip o.g1)
  let e ← dot e; let pa ← prod o.ra; let pi ← prod o.ri; let u ← dot [(e, pa), (fe, a)]; is [(u, pi)] o.c
def start (L : List G) (v : D Tm) : Ts := ⟨L, v, v, v, v, ⟨0, 0, 0, 0, false, false⟩⟩
/-- the verifier; leaves the front's data, the end point and v2 -/
def ver (ky : D Tm) (xs : List Tm) : M (Fo × List E × E) := do
  note [.k]; need (xs.length = 8); let t ← ab w 1 (start (calls 1 s.sg) ky) xs; let m ← rd w 1 t (4 + s.nk) true; let f ← front w s xs m.2; let o ← opening w s m.1 f.t f.c
  let rp := o.r1 ++ o.ra.take s.mh; let rw := rp.take (8 - s.k0) ++ o.rr ++ rp.drop (8 - s.k0); let v2 ← elem (hint 5 3 ((f.xz.drop 6 ++ rw ++ f.cf).flatMap E.l))
  let a ← weight s f o rp rw v2; closing s o rp a; pure (f, rw, v2)
end RecursiveVerifier.NodeText
