import SlhCircuit.RegionBitRows
/-! The glue text of sl, compared with the rows of the circuit; it returns how to read pk, message and signature off a table. -/
namespace SlhRows
open TowerField
abbrev Lk := List (Nat × K)
def ev (w : Nat → K) : Lk → K | [] => 0#64 | e :: l => kmul e.2 (w e.1) ^^^ ev w l
def insK (e : Nat × K) : Lk → Lk
  | [] => [e]
  | b :: l => if e.1 < b.1 then e :: b :: l else if e.1 = b.1 then (b.1, e.2 ^^^ b.2) :: l else b :: insK e l
def nilK (l : Lk) : Bool := (l.foldr insK []).all (·.2 == 0#64)
def cmp (j : Nat) (l : Lc) : Lk := l.map fun e => (e.1, if j = 0 then e.2.c0 else if j = 1 then e.2.c1 else e.2.c2)
abbrev L3 := Lk × Lk × Lk
def is3 (r : Lc) (a : L3) : Bool := nilK (cmp 0 r ++ a.1) && nilK (cmp 1 r ++ a.2.1) && nilK (cmp 2 r ++ a.2.2)
/-- rows, mul, lin, one: the circuit. All else is advice. -/
structure Env where
  rows : List Row
  mul : Array (Lc × Lc × Lc)
  lin : Array Lc
  one : Nat
  lay : Lay
  find : Lk → Nat
  aux : Nat → Nat
  m0 : Nat
  sw : List (Nat × Nat)
  ord : Nat → Nat
  inv : Nat → Nat
  plan : List (List (Nat × Nat × Nat))
  blk : Nat
  /-- copies of the region that the glue may read -/
  nc : Nat
inductive Bt | c (n : Nat) | k (b : Bool)
def bv (w : Nat → K) : Bt → Bool | .c n => w n == 1#64 | .k b => b
def kb (l : B) : List Bt := l.map .k
def pd (n : Nat) (l : List Bt) : List Bt := kb (zs (n - l.length)) ++ l
def var (c : Nat) : Lk := [(c, 1#64)]
def b64 (x : K) : B := nb 64 x.toNat
def bitsL (v : List K) : B := v.flatMap b64
abbrev In := Option Lk
inductive Pc | bits (l : List Bt) | two (a b : Lk) | side (t : Bt) (a b c d : Lk) | lane (i : L3)
def Pc.len : Pc → Nat | .bits l => l.length | _ => 128
structure Lane where (i : L3) (a b : Nat)
def b2 (w : Nat → K) (a b : Lk) : B := b64 (ev w a) ++ b64 (ev w b)
def ev3 (w : Nat → K) (a : L3) : T := ⟨ev w a.1, ev w a.2.1, ev w a.2.2⟩
def rd (w : Nat → K) (R : L3 → B) : Pc → B | .bits l => l.map (bv w) | .two a b => b2 w a b | .side t a b c d => if bv w t then b2 w a b else b2 w c d | .lane i => R i
/-- the start of the first lane that holds the item's value -/
def start (w : Nat → K) (ls : List (T × B)) (i : L3) : B := let v := ev3 w i; match ls.find? (·.1 = v) with | some l => l.2 | none => zs 128
def capK (s : Nat) : K := ((0x10001#64 <<< s) >>> 1) &&& 0x7fff7fff
def leB {α} (l : List α) : List α := ((List.range 8).map fun i => (l.drop (56 - 8 * i)).take 8).flatten
abbrev G := StateT (Nat × Nat) Option
section
variable (E : Env)
def col (q i : Nat) : Nat := 131072 * q + E.lay.ps i
def ck (c : K) : Lk := [(E.one, c)]
def tm (c : K) : Bt → Lk | .c n => [(n, c)] | .k b => if b then [(E.one, c)] else []
def msb : List Bt → Lk | [] => [] | b :: t => tm E (BitVec.twoPow 64 t.length) b ++ msb t
def eqk (a b : Lk) : G Unit := let i := E.find (a ++ b); need (nilK (a ++ b ++ cmp (i % 3) (E.lin.getD (i / 3) [])))
def mulR (a b c : L3) : G Unit := fun s => let r := E.mul.getD s.2 ([], [], []); if is3 r.1 a && is3 r.2.1 b && is3 r.2.2 c then some ((), (s.1, s.2 + 1)) else none
def bit3 (a b c : Lk) : G Unit := mulR E (a, b, c) (a, b, c) (a, c, b ++ c)
def bitR : List Nat → G Unit
  | a :: b :: c :: t => do bit3 E (var a) (var b) (var c); bitR t
  | [a, b] => bit3 E (var a) (var b) []
  | [a] => bit3 E (var a) [] []
  | [] => pure ()
def bits (o n : Nat) : G (List Bt) := do let l := (List.range n).map fun i => E.aux (o + i); bitR E l; pure (l.map .c)
def tie (c : Nat) : In → G Unit | some a => eqk E (var c) a | none => pure ()
def nextG : G (Nat → Nat) := fun s => if s.1 < 22 * E.nc then some (fun i => col E (s.1 / 22) (43 + 17 * (s.1 % 22) + i), (s.1 + 1, s.2)) else none
def hash : Nat → (Nat → Lk) → List In → G (List Lk × (Nat → Lk))
  | 0, s, [some a] => pure ([a], s)
  | n+1, s, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: t => do
    let p ← nextG E; eqk E (var (p 0)) (s 0); eqk E (var (p 1)) (s 1); eqk E (var (p 2)) (s 2); eqk E (var (p 3)) (s 3)
    tie E (p 4) a0; tie E (p 5) a1; tie E (p 6) a2; tie E (p 7) a3; tie E (p 8) a4; tie E (p 9) a5; tie E (p 10) a6; tie E (p 11) a7; tie E (p 12) a8
    let r ← hash n (fun i => var (p (13 + i))) (some (var (p 12)) :: t)
    pure (var (p 4) :: var (p 5) :: var (p 6) :: var (p 7) :: var (p 8) :: var (p 9) :: var (p 10) :: var (p 11) :: r.1, r.2)
  | _, _, _ => fun _ => none
def wordsOf : Nat → List Bt → List Lk | 0, _ => [] | n+1, l => msb E (l.take 64) :: wordsOf n (l.drop 64)
def sha (n : Nat) (s : Nat → Lk) (b : List Bt) : G (Nat → Lk) := do
  need (b.length = 512 * n); let r ← hash E n s ((wordsOf E (8 * n + 1) (kb (zs 16) ++ (b ++ kb (zs 48)))).map some); pure r.2
def eqs : List Lk → List Lk → G Unit | a :: s, b :: t => do eqk E a b; eqs s t | [], [] => pure () | _, _ => fun _ => none
def split (o : Nat) (v : List Lk) : G (List Bt) := do let b ← bits E o (64 * v.length); eqs E v (wordsOf E v.length b); pure b
variable (h : Nat → Lk)
def thG (v0 v1 v2 : Lk) (x : List In) : G (List Lk × Lk × Lk) := do
  let k := x.length; let c : List K := BitVec.twoPow 64 63 :: (List.replicate ((8 - (k + 4) % 8) % 8) 0#64 ++ [BitVec.ofNat 64 (688 + 64 * k) <<< 48])
  need (bitsL c = pad (688 + 64 * k) ++ zs 48 && 176 + 64 * k + (pad (688 + 64 * k)).length = 512 * ((k + 11) / 8))
  let r ← hash E ((k + 11) / 8) h (some v0 :: some v1 :: some v2 :: (x ++ (c.map (ck E)).map some)); pure ((r.1.drop 3).take k, r.2 0, r.2 1)
def w2 (z : Nat) (i : List Bt) : Lk := msb E (kb (nb 32 z) ++ pd 32 i)
def ad (j k : Nat) : Nat := E.aux (1217 + 3 * j + k)
/-- second address word of layer j, type ty -/
def addr (j ty : Nat) (tb lb : List Bt) : G Lk := do
  let t := pd 64 tb; let c := ck E (BitVec.ofNat 64 ty <<< 32); need (tb.length ≤ 64 && lb.length ≤ 3)
  eqk E (var (ad E j 0)) (msb E (kb (zs 16) ++ (kb (nb 8 j) ++ t.take 40))); eqk E (var (ad E j 1)) (msb E (t.drop 40 ++ kb (zs 40))); eqk E (var (ad E j 2)) (msb E lb)
  eqk E (msb E (t.drop 40 ++ kb (zs 40)) ++ (c ++ if ty = 2 then [] else msb E lb)) (msb E (t.drop 40 ++ (kb (nb 8 ty) ++ pd 32 (if ty = 2 then [] else lb))))
  pure (var (ad E j 1) ++ (c ++ if ty = 2 then [] else var (ad E j 2)))
/-- index bits, lowest first -/
def climbG (v0 v1 : Lk) : Nat → Nat → List Bt → Lk × Lk → G (List Pc × Lk × Lk)
  | 0, _, _, x => pure ([], x)
  | n+1, z, t :: r, x => do
    need (r.length ≤ 32); let y ← thG E h v0 v1 (w2 E (z + 1) r.reverse) [none, none, none, none]
    match y.1 with
    | [a, b, c, d] => do mulR E (tm E 1#64 t, [], []) (a ++ c, b ++ d, []) (x.1 ++ a, x.2 ++ b, []); let o ← climbG v0 v1 n (z + 1) r y.2; pure (.side t a b c d :: o.1, o.2)
    | _ => fun _ => none
  | _, _, [], _ => fun _ => none
def forsG (v0 v1 : Lk) : Nat → Nat → List Bt → G (List Pc × List Lk)
  | 0, _, _ => pure ([], [])
  | n+1, i, md => do
    let b := kb (nb 6 i) ++ md.take 6; need (i < 64 && b.length = 12); let y ← thG E h v0 v1 (w2 E 0 b) [none, none]
    match y.1 with
    | [a, c] => do let o ← climbG E h v0 v1 6 0 b.reverse y.2; let r ← forsG v0 v1 n (i + 1) (md.drop 6); pure (.two a c :: (o.1 ++ r.1), o.2.1 :: o.2.2 :: r.2)
    | _ => fun _ => none
def items (j : Nat) : Nat → Nat → List Lk → List L3
  | n+1, i, a :: b :: t => (a, b, var (col E j (6 + (2 + i))) ++ (ck E (BitVec.ofNat 64 (16 * i + 1024 * j)) ++ [(ad E j 2, 32768#64)])) :: items j n (i + 1) t
  | _, _, _ => []
def layers : Nat → Nat → List Bt → List Bt → Lk × Lk → G (List Pc × List L3 × Lk × Lk)
  | 0, _, _, _, x => pure ([], [], x)
  | n+1, j, tb, lb, x => do
    need (j < 22 && j < E.nc); eqk E (var (col E j (6 + 0))) x.1; eqk E (var (col E j (6 + 1))) x.2
    let e ← addr E j 1 tb lb; let y ← thG E h (var (ad E j 0)) e (w2 E 0 []) (List.replicate 70 none); let it := items E j 35 0 y.1
    let e ← addr E j 2 tb lb; let o ← climbG E h (var (ad E j 0)) e 3 0 lb.reverse y.2
    let r ← layers n (j + 1) (tb.take (tb.length - 3)) (tb.drop (tb.length - 3)) o.2; pure (it.map .lane ++ (o.1 ++ r.1), it ++ r.2.1, r.2.2)
def a3 (a b : L3) : L3 := (a.1 ++ b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2)
def z3 : L3 := ([], [], [])
def route : List (Nat × Nat) → Nat → Array L3 → G (Array L3)
  | [], _, x => pure x
  | s :: t, o, x => do
    let a := x.getD s.1 z3; let b := x.getD s.2 z3; let p : L3 := (var (E.aux o), var (E.aux (o + 1)), var (E.aux (o + 2))); let q : L3 := (var (E.aux (o + 3)), var (E.aux (o + 4)), var (E.aux (o + 5)))
    need (s.1 ≠ s.2 && s.1 < x.size && s.2 < x.size); mulR E (a3 a p) (a3 b p) z3; eqk E (a3 a b).1 (a3 p q).1; eqk E (a3 a b).2.1 (a3 p q).2.1; eqk E (a3 a b).2.2 (a3 p q).2.2
    route t (o + 6) ((x.setIfInBounds s.1 p).setIfInBounds s.2 q)
def runs (pb : Nat → Nat) : List (Nat × Nat × Nat) → Nat → (Nat → Nat) → G (Nat → Nat)
  | [], s, x => do need (s = 15); pure x
  | (q, a, n) :: t, s, x => do
    need (q < E.nc && (a, n) ∈ E.lay.runs && s + n ≤ 15)
    each (fun i => eqk E (var (col E q (a + i))) (var (pb (3 + i)))) (List.range 17); each (fun i => eqk E (var (col E q (a + 17 + i))) (var (x i))) (List.range 4)
    each (fun j => eqk E (var (col E q (a + 17 + 5 * j + 4))) ((pb 20, BitVec.twoPow 64 (24 - (s + j))) :: ck E (BitVec.ofNat 64 (s + j)))) (List.range n)
    runs pb t (s + n) fun i => col E q (a + 17 + 5 * n + i)
def pairs (x : Array L3) : List (List (Nat × Nat × Nat)) → Nat → G (List Lane)
  | [], _ => pure []
  | r :: t, p => do
    let pb := fun i => col E (p / 16) (417 + 21 * (p % 16) + i); let a := x.getD (E.ord (2 * p)) z3; let b := x.getD (E.ord (2 * p + 1)) z3; let s := 15 - (r.map (·.2.2)).sum
    let f := r.headD (0, 0, 0); let st := fun i => col E f.1 (f.2.1 + 17 + i)
    need (p < 16 * E.nc && s < 15); eqk E (var (pb 0)) a.2.2; eqk E (var (pb 1)) b.2.2; eqk E (var (pb 2)) (ck E (capK s)); let y ← runs E pb r s st
    eqk E (var (y 0)) a.1; eqk E (var (y 1)) a.2.1; eqk E (var (y 2)) b.1; eqk E (var (y 3)) b.2.1
    let o ← pairs x t (p + 1); pure (⟨a, st 0, st 1⟩ :: ⟨b, st 2, st 3⟩ :: o)
end
structure Out where (pk y : List Bt) (pc : List Pc) (ln : List Lane)
def ivK : Nat → K | 0 => 0x6a09e667bb67ae85 | 1 => 0x3c6ef372a54ff53a | 2 => 0x510e527f9b05688c | _ => 0x1f83d9ab5be0cd19
def f4 {α} (f : Nat → α) : List α := [f 0, f 1, f 2, f 3]
def front (E : Env) (ctx : B) : G (List Bt × List Bt × List Bt × (Nat → Lk) × List Bt) := do
  let iv := fun i => ck E (ivK i)
  let r ← bits E 0 128; let pk ← bits E 128 256; let y ← bits E 384 256; let h ← sha E 1 iv (pk.take 128 ++ kb (zs 384))
  let m := r ++ pk ++ (kb (nb 8 0 ++ nb 8 (ctx.length / 8) ++ ctx) ++ y); let t ← sha E 2 iv (m ++ kb (pad m.length)); let t ← split E 640 (f4 t)
  let t ← sha E 1 iv (r ++ pk.take 128 ++ t); let a ← sha E 1 t (kb (nb 32 0 ++ pad 544)); let b ← sha E 1 t (kb (nb 32 1 ++ pad 544)); let md ← split E 896 (f4 a ++ [b 0])
  pure (r, pk, y, h, md.take 272)
def body (E : Env) (ctx : B) (cv : List K) : G Out := do
  let (r, pk, y, h, dg) ← front E ctx
  let tb := ((dg.drop 200).take 64).drop 1; let lb := ((dg.drop 264).take 8).drop 5; let tree := var (E.aux 1216); eqk E tree (msb E tb)
  each (fun q => eqs E (f4 (fun i => var (col E q (1 + i))) ++ [var (col E q 5)]) (f4 h ++ [tree])) (List.range E.nc)
  let e ← addr E 0 3 tb lb; let f ← forsG E h (var (ad E 0 0)) e 33 0 (dg.take 200); let e ← addr E 0 4 tb lb; let x ← thG E h (var (ad E 0 0)) e (w2 E 0 []) (f.2.map some)
  let l ← layers E h 22 0 tb lb x.2; eqs E [l.2.2.1, l.2.2.2] (wordsOf E 2 (pk.drop 128))
  let z ← route E E.sw 1283 l.2.1.toArray; let ln ← pairs E z E.plan 0; let la := (ln.map (·.i)).toArray
  need ((List.range z.size).all (fun k => la[E.inv k]? = some (z.getD k z3)) && f.1.length = 231 && l.1.length = 836 && (ctx.length ≤ 8 * 255 && ctx.length % 8 = 0) && dg.length = 272 && (Pc.bits r :: (f.1 ++ l.1)).all (·.len = 128))
  eqs E ((List.range 14).map fun i => var (256 * E.blk + 166 + i)) ([] :: ck E 0x100000a00000040 :: (((List.range 8).map fun i => msb E (leB (((pk ++ y).drop (64 * i)).take 64))) ++ cv.map (ck E)))
  pure ⟨pk, y, .bits r :: (f.1 ++ l.1), ln⟩
def check (E : Env) (ctx : B) (cv : List K) : Option Out :=
  match region E.lay E.rows, (do each (fun q => eqk E (var (col E q 0)) (ck E (-1#64))) (List.range E.nc); body E ctx cv : G Out) (0, E.m0) with
  | some _, some o => some o.1
  | _, _ => none
/-- the table satisfies the circuit: nc copies of the bit rows, products, linear rows, the constant -/
def Sat (E : Env) (w : Nat → K) : Prop :=
  (∀ q < E.nc, ∀ r ∈ E.rows, r.Holds fun c => w (131072 * q + c)) ∧ (∀ r ∈ E.mul, fmul (lcv w r.1) (lcv w r.2.1) = lcv w r.2.2) ∧ (∀ r ∈ E.lin, lcv w r = T.zero) ∧ w E.one = 1#64
def Out.sig (o : Out) (w : Nat → K) : B := let ls := o.ln.map fun l => (ev3 w l.i, b64 (w l.a) ++ b64 (w l.b)); (o.pc.map (rd w (start w ls))).flatten
end SlhRows
