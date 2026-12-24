import Validator.Advice
import Validator.AcceptedShows
import RecursiveGate.WideRootExec
/-! Outer proofs and folds. x = the file of constants. An item holds values of a text's variables; a root's are filled from its words. -/
namespace ReadStatement.NodeTexts
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider RecursiveGate RecursiveGate.RootCheck GenericNodeText Cn
open Leaf (D Dg)
open CompiledCircuits.FrameRows (xr v4)
open LedgerRules.BackendDecider (F Fs)
variable (x : ByteArray)
@[reducible] def hp (o : Nat) (tw : Tm) : Hp where
  Hd := Hd
  Tp := List (D Tm)
  h0 := (q4 [] 0, q4 [] 0, q4 [] 0, 0, 0)
  t0 := []
  keys ky := do
    let y ← call o (cs 0) 40 75 true (mapD cs (lit x 0)) (q4 (tw :: ky.l) 0) (q4 (tw :: ky.l) 4); pure (fun i => zip xr (q4 y 0) (mapD cs (lit x (3 + i))), fun i => zip xr (q4 y 4) (mapD cs (lit x (3 + i))))
  kh := khS o
  xo h j hi := call o (c64 j) h.2.2.2.1 h.2.2.2.2 hi h.1 h.2.1 h.2.2.1
  lf := khP o
  nd := NodeText.node o (cs 0) 27
  tp k j t s u b := do let y ← NodeText.node o (c64 (j / 16)) (NodeText.lfk j (8 * t)).2 (if j % 16 = 0 then k else s.getD (j - 1) k) u b; pure (s ++ [y])
  te k t s := parP o k (fun a => s.getD (min (16 * a + 15) (t - 1)) k) 4 0 ((t + 15) / 16) true
abbrev Vt := (Vo × List (List Tm × D Tm × Hd)) × S
/-- Key and statement of slot j, whose verifier's variables start at n. -/
def xs (j n : Nat) : List Tm := cs 1 :: (v4 (n - 4)).l ++ [FrameRows.v (1000 * j + 1000), FrameRows.v (1000 * j + 1000 + 1), cs 0]
def ver (w : Shw) (d j n : Nat) : Vt := let s := NodeText.sp w.s d; let L := lq w.l0; let l := w.ls.map lq
  (verUL (qU w) w.s.gf s L l (hp x j (twP s (FrameRows.v (1000 * j + 1000 + 1)))) (stp (sgU (qU w) w.s.gf s L l)) (v4 2) (xs j n)).run { nv := n }
def put (r : Vt) : M Vo := ⟨fun s => (r.1.1, ⟨r.2.nv, r.2.z ++ s.z, r.2.c ++ s.c, s.ev ++ r.2.ev⟩), fun _ => ⟨subset_append_right .., subset_append_right ..⟩⟩
def nvOf : Tm → Nat | .app (.var i) _ => i + 4 | _ => 0
def tv : Tv := ⟨hp x, fun s d j _ ky a => do let n := nvOf (gk a 1); need (@decide _ (deq (tup (ky.l ++ a)) (tup ((v4 2).l ++ xs j n)))); put (ver x ((Sx.un s).getD (shU #[])) d j n),
  fun s => Sz s ∧ (Sx.un s).isSome⟩
def dom (i : Nat) : Nat := (shapeE i)[6]! / 2 ^ 32
variable (Y : Fl)
def fx : Fx := fxR x Y Leaf.Z Leaf.Z Leaf.Z
/-- The node's text (GenericNodeText.node) without the branch for the simulation trapdoor. -/
def pre (kh : D Tm → List Tm → M (D Tm)) (H : Tm → Hl) (N : GenericNodeText.Nd) : M (D Tm × List GenericNodeText.Kd) := do
  note ([2, 3, 4, 5, 1, 0].map .w); zeros [xr (FrameRows.v 0) (c64 N.id)]; ge N (FrameRows.v 1) (c64 N.lo); ge N (c64 N.hi) (FrameRows.v 1)
  let ks ← mp (kid kh N) N.kids.zipIdx; (if N.kids.isEmpty then zeros (((GenericNodeText.hdr N.dm 0).drop 10).take (3 * N.dm.pt)) else GenericNodeText.fold kh H N ks); let h ← kh (mapD cs N.ka) (GenericNodeText.hdr N.dm 0); pure (h, ks)
def txt (i : Nat) := let G := Y.rg 0; (pre (GenericNodeText.kh (tv x)) (hl (tv x) G i) (nd (tv x) G (fx x Y) i)).run { nv := 99000 }
/-- Sizes and ranges. -/
def ok : Bool := let S := DerivationTables.reg (S := shpR) Y.b
  (kOk Y.k && kwOk Y.k) && S.all fun s => idOk (toW 0) Y.k S (DerivationTables.kids (S := shpR)) shOf shB s && cOkF s.b (zbE s.e) s.e[0]! && (szOk (tv .empty) (Y.rg 0) (fx .empty Y) s.id && (Y.rg 0).np s.id = if s.id < 5 then 44 else 54)
/-- What the fold reads of slot j: header, claims, points; 8 parts of 192 words. -/
def blk (j : Nat) (y : Vo) : List Tm := R 1536 fun c => if c < 192 then FrameRows.v (1000 * j + 1000 + c) else gk (g ([[], [y.v1, y.v2, y.al], y.gp, y.xz, y.rl, y.rw, y.s, y.cf].getD (c / 192) []) (c % 192 / 3)).l (c % 3)
def el3 (b : Nat → U) (o n : Nat) : Fs := (Array.range n).map fun i => ⟨b (o + 3 * i), b (o + 3 * i + 1), b (o + 3 * i + 2)⟩
/-- Claim t of circuit a less its true value: 0 accumulator, 1 block rows, 2 glue. -/
def resG (G : RecursiveGate.Rg) (a : Nat) (b : Nat → U) (t : Nat) : F := let n := (G.s a).nb; let e := fun s => el3 b (192 * s); let u := e 1 3
  if t = 0 then let A := el3 b 10 (G.np a + 1); A[G.np a]! + valA G.k G.C (G.nb a + 2) (G.nb a) (G.ib a) A
  else if t = 1 then u[0]! + if (G.sh a).isRight then v1W G.k u[2]! (e 2 (n + 4)) (e 4 8) (e 6 64) else v1F G.k (e 2 1)[0]! u[2]! (e 3 (n + 8)) (e 4 8) (e 6 64)
  else u[1]! + v2F (G.C a) (e 7 32) (e 3 (n + 8)) (e 5 (n + 8))
def res := resG (Y.rg 0)
def stm (y : Nat → U) : List K := [1, y 3, y 4, y 5, y 6, y 1, y 2, 0].map (·.toBitVec)
def en (c : CompiledCircuits.Cf) (σ : Nat → K) (X : Nat → List K → List K := fun _ _ => []) : Env := ⟨σ, c, X⟩
def logged (e : Tm → K) (s : S) : List Call := s.c.map fun c => ofCu (cuo c.2.o (c.2.a.map e))
def us (a : Array K) (i : Nat) : U := ⟨a.getD i 0⟩
/-- The calls inside a term. -/
def cs' (ρ : Env) : Tm → List NodeText.Cu
  | .nil => []
  | .cons h t => cs' ρ h ++ cs' ρ t
  | .app o a => (match o with | .call .. | .node _ => [cuo o (a.ev ρ)] | .tri f => [cuo (.call 64 f false) (a.ev ρ)] | _ => []) ++ cs' ρ a
  | .out _ t => cs' ρ t
structure Fi where (σ : Array K) (pf : List U) (l : List K) (c : List NodeText.Cu)
def step (c : CompiledCircuits.Cf) (X : Nat → List K → List K) : Fi → Ev → Fi
  | ⟨σ, pf, l, u⟩, .p v => ⟨σ.set! v (pf.headD 0).toBitVec, pf.tail, l, u⟩
  | ⟨σ, pf, l, u⟩, .d v (.out (j + 1) _) => ⟨σ.set! v (l.getD (j + 1) 0), pf, l, u⟩
  | ⟨σ, pf, _, u⟩, .d v t => let t := match t with | .out _ t => t | t => t
    let ρ := en c (σ.getD · 0) X; let l := t.ev ρ; let u := cs' ρ t ++ u; ⟨σ.set! v (l.getD 0 0), pf, l, u⟩
  | z, _ => z
variable (f : ReadStatement.Cf) (κ : W) (y : Item)
def num (i : Nat) : Nat := (y.getD i 0).toNat
def text : Vt := let i := num y 1; ver x (shw i) (dom i) (num y 8) (num y 7)
/-- A root: slot 0, variables from 2000; its words follow the accumulator. -/
def fill (t : Vt) : Fi := let i := num y 1; t.2.ev.foldl (step (cf f) (hintsW (fun k _ _ => (k, k)) Y.k (Y.b i)))
  ⟨(Array.range t.2.nv).map fun j => (if j < 6 then κ.l.getD (j - 2) 0 else if j < 1002 then y.getD (j - 999) 0 else if j < 2000 then y.getD (j - 1993) 0 else 0).toBitVec, y.drop (19 + 3 * (Y.rg 0).np i), [], []⟩
def vals (a : Array U) (o i : Nat) : K := (a.getD (o + i) 0).toBitVec
def proof (t : Vt) (e : Tm → K) : Option Shown := let i := num y 1; let b := us ((blk (num y 8) t.1.1).map e).toArray
  if ((v4 2).l ++ xs (num y 8) (num y 7)).map e = (toD κ).l ++ stm (y.getD · 0) ∧ t.2.z.all (e · = 0) ∧ (res Y i b 1 = 0 ∧ res Y i b 2 = 0) ∧ lenOk i (t.1.2.map (·.1.length)) ∧ 1000 * num y 8 + 1005 < num y 7
  then some (shown i (t.1.2.map fun u => (u.1.map e, ofD (mapD e u.2.1))) (said f (logged e t.2))) else none
def fold (t : (D Tm × List GenericNodeText.Kd) × S) (e : Tm → K) : Option Shown := let i := num y 1; let b := t.1.2.flatMap fun k => blk k.j k.y
  if t.1.2 ≠ [] ∧ (v4 2).l.map e = (toD κ).l ∧ b.map e = ((y.drop 16).take b.length).map (·.toBitVec) ∧ t.2.z.all (e · = 0) ∧ res Y i (fun j => ⟨e (FrameRows.v j)⟩) 0 = 0
  then some ⟨kd (66 + i), [], said f (logged e t.2)⟩ else none
def root (t : Vt) : Env := let σ := (fill Y f κ y t).σ; en (cf f) (σ.getD · 0)
/-- acc past the tests on files -/
def acc : Option Shown := if num y 1 ∉ DerivationTables.ids then none else if num y 0 = 2 then let t := txt x Y (num y 1); let ρ := en (cf f) (vals y.toArray (16 + 1536 * t.1.2.length)); fold Y f κ y t (·.v ρ)
  else let t := text x y; let ρ := if num y 0 = 0 then root Y f κ y t else en (cf f) (vals y.toArray 16); proof Y f κ y t (·.v ρ)
/-- Terms read beside the zeros. -/
def outs (j n : Nat) (t : Vt) : List Tm := (v4 2).l ++ xs j n ++ blk j t.1.1 ++ t.1.2.flatMap (fun u => u.1 ++ u.2.1.l) ++ t.2.c.flatMap (·.2.a)
def limb (t : T) (l : Nat) : U := ⟨if l = 0 then t.c0 else if l = 1 then t.c1 else t.c2⟩
/-- Rows of circuit i on item a and blocks v: statement, block rows, glue. -/
def rowsP (i : Nat) : List ((Nat → U) → (Nat → K) → U) := let G := Y.rg 0; let s := G.s i; let g := Gm (G.C i)
  (R 8 fun j a v => ⟨v (168 + j) ^^^ (stm a).getD j 0⟩) ++ (range (2 ^ s.nb - s.zb)).flatMap (fun j => R 16384 fun r _ v => let e := fun q => Bits.ev (RowChecker.blk v j) (G.kl i q r); (e 0 && e 1 ^^ e 2).toUInt64) ++
  (range (2 ^ (s.nb + 2))).flatMap fun r => (range 3).flatMap fun l => [fun _ v => limb (fadd (fmul (lcv v (g 0 r)) (lcv v (g 1 r))) (lcv v (g 2 r))) l, fun _ v => limb (lcv v (g 3 r)) l,
    fun _ v => limb (fadd (dotv v (R 8 fun j => (g (16 + j) r, g (24 + j) r))) (lcv v (g 8 r))) l]
/-- Rows of the fold of circuit i: the three claims of each slot are true. -/
def rowsF (i : Nat) : List ((Nat → U) → U) := (DerivationTables.kids (S := shpR) i).zipIdx.flatMap fun p => p.1.flatMap fun a => R 9 fun q z =>
  let b := fun c => z (16 + 1536 * p.2 + c); if (b 0).toNat % 32 = a then limb (res Y a b (q / 3)).t (q % 3) else 0
variable (A : Adv) (i : Nat)
def nar (v : Asg) : Asg := if DerivationTables.wide i then LedgerRules.BackendDecider.CarryBlocks.rdW (A.d.xb i) (A.ct i) v else v
def ad (s : S) : GenericNodeText.AdC := let a := A.a i s; { a with var := fun j => if j < s.nv then a.var j else [] }
def pu (l : List Tm) : Bool := l.all fun t => (cs' (en noC fun _ => 0) t).isEmpty
/-- The file of circuit i holds its text; what is read beside zeros makes no call. -/
def one : Bool := let t := txt lits Y i; let w := DerivationTables.wide i
  chkC (Y.b i) (if w then A.d.xb i else fun _ => false) (capR i) t.2 (t.1.1.l ++ [FrameRows.v 0, FrameRows.v 1, cs 0]) ((ports t.1.2).drop 4) ((DerivationTables.pc (A.d.f i)).drop 4) (ad A i t.2) &&
  (!w || LedgerRules.BackendDecider.CarryBlocks.wideOk (A.d.xb i) (A.ct i) (Y.b i) (capR i)) && (t.2.nv < 2 ^ 24 && pu (t.2.c.flatMap (·.2.a) ++ t.1.2.flatMap fun k => blk k.j k.y)) && ((DerivationTables.kids (S := shpR) i).zip t.1.2).all fun p =>
    let h := p.1.headD 0; let n := nvOf p.2.h.a; let u := ver lits (shw h) (dom h) p.2.j n; (1000 * p.2.j + 1005 < n ∧ n < 2 ^ 24) && (2 < u.1.2.length && lenOk h (u.1.2.map (·.1.length))) && pu (outs p.2.j n u)
def head : List K := (y.getD 1 0 :: y.getD 2 0 :: κ.l ++ (y.drop 9).take 4 ++ (y.drop 16).take 165).map (·.toBitVec)
end NodeTexts
open NodeTexts RecursiveGate RecursiveVerifier.NodeText
def okA := NodeTexts.ok
def accN (x : ByteArray) (F : Fl) (f : Cf) (κ : W) (y : Item) : Option Shown := if okA F then NodeTexts.acc x F f κ y else none
def rowsN (F : Fl) (i : Fin 512) : List ((Nat → U) → U) := if okA F then if i.1 < 66 then if i.1 ∈ CompiledCircuits.DerivationTables.ids then (rowsP F i).map fun r z => r (fun j => z (3 * j)) (tabA i fun j => z (3 * j + 1)) else []
  else (rowsF F (i - 66)).map fun r z => r fun j => z (3 * j) else []
/-- The fold, then the slots' proofs; all share the values of the text's variables. -/
def kidsN (F : Fl) (A : Adv) (i : Nat) (v : Nat → U) : List Item := let t := txt lits F i; let w := nar A i (tabA i v); let a := ad A i t.2
  if t.1.2 = [] ∨ 32 < t.1.2.length ∨ 2 ^ 24 ≤ t.2.nv then [] else let l : List U := R t.2.nv fun j => ⟨CompiledCircuits.ev w (a.var j)⟩; let ρ := en RootCheck.noC (vals l.toArray 0)
  (Item.head 2 i 0 0 0 0 0 ++ ((t.1.2.flatMap fun k => (blk k.j k.y).map fun u => ⟨u.v ρ⟩) ++ l)) :: t.1.2.map fun k => let o := 1000 * k.j + 1000
    Item.head 1 (ρ.v o).toNat (ρ.v (o + 1)).toNat (ofD (V4 ρ k.h)) (nvOf k.h.a) k.j 0 ++ l
/-- The files hold the texts. -/
def okN (F : Fl) (A : Adv) : Bool := okA F && (LedgerRules.BackendDecider.blkEq F.k && LedgerRules.BackendDecider.CarryBlocks.wideEq F.k) && (LedgerRules.BackendDecider.par (one F A) CompiledCircuits.DerivationTables.ids.toArray).all id
/-- All that the check of a root reads, header included. The head is Item.head 0 65 3 d 2000 0 root. -/
def callsN (F : Fl) (κ : W) (y : Item) : List Call := let t := text lits y; let ρ := root F real κ y t; let h := top (cf real) (toD F.ka) (head κ y)
  logged (·.v ρ) t.2 ++ (h.1 :: h.2 ++ (fill F real κ y t).c ++ (t.2.z ++ outs 0 2000 t).flatMap (cs' ρ)).map ofCu
def rootOk (F : Fl) (κ : W) (y : Item) : Bool := let m := head κ y; let C := callsN F κ y
  ([0, 1, 7, 8].map (NodeTexts.num y) = [0, 65, 2000, 0] ∧ m.length = 175 ∧ (xof (cf real) (toD F.ka) m 0).1 = toD (w4 y 3) ∧ res F 65 (us m.toArray) 0 = 0) &&
  (NodeTexts.acc lits F real κ y).any fun z => z.ds.head?.all fun d => C.any fun u => d ∈ [u.k, u.p, u.q]
end ReadStatement
