import Spec.SymbolText
import Spec.Symbol

/-!
# The model, run on symbolic words

Each function below builds, in the builder of note 000002's symbolic executor, the words that the function of
Spec/Symbol.lean of the same name computes. `agree` compares them with what the executor finds in the text.
-/
namespace Symbol.Twin
open NistP.Edge NistP.Edge.Sym Isa.Sym

/-- Expressions in the words of a list. -/
inductive E where
  | v (i : Nat)
  | k (w : Word)
  | op (o : Isa.Op) (a b c : E)
  | fold (a b : E)
open E

instance : Add E := ⟨(op .add · · (k 0))⟩
instance : Sub E := ⟨(op .sub · · (k 0))⟩
instance : Mul E := ⟨(op .mul · · (k 0))⟩
instance : AndOp E := ⟨(op .and · · (k 0))⟩
instance : OrOp E := ⟨(op .or · · (k 0))⟩
instance : XorOp E := ⟨(op .xor · · (k 0))⟩
def E.shl (a : E) (n : Nat) : E := op .shl a (k (.ofNat 64 n)) (k 0)
def E.shr (a : E) (n : Nat) : E := op .shr a (k (.ofNat 64 n)) (k 0)
def E.sar (a : E) (n : Nat) : E := op .sar a (k (.ofNat 64 n)) (k 0)
def E.get (a : E) : E := fold (k VEIL) a
def E.put (a : E) : E := a ^^^ k VEIL

def E.build (x : List SV) : E → BM SV
  | v i => pure (x.getD i (.c 0))
  | k w => pure (.c w)
  | op o a b c => do Sym.op o (← a.build x) (← b.build x) (← c.build x)
  | fold a b => do pure ((← app 1 [← a.build x, ← b.build x] 1).getD 0 (.c 0))

def block (x : List SV) : List E → BM (List SV)
  | [] => pure []
  | e :: l => do pure ((← e.build x) :: (← block x l))

def times (f : List SV → BM (List SV)) : Nat → List SV → BM (List SV)
  | 0, x => pure x
  | n + 1, x => do f (← times f n x)

/-! ## The functions that stay calls -/

def stepE : List E :=
  let z := (v 2).sar 63
  let keep := z ||| ((v 1 &&& k 1) - k 1)
  let h := (v 1).sar 1
  let a := h ^^^ ((v 0 ^^^ h) &&& keep)
  [a, h - ((v 0 ^^^ z) &&& (k 0 - (v 1 &&& k 1))), k 0 - (v 2 ^^^ keep), v 3 ^^^ (v 0 ||| a), v 4 ^^^ v 0]

def beginE : List E :=
  let f := v 5 &&& k LOW31
  let g := v 6 &&& k LOW31
  let inv := Nat.repeat (fun inv => inv * (k 2 - f * inv)) 3 ((k 3 * f) ^^^ k 2)
  [inv, g * inv, f.shr 1, g + k (1 <<< 62), v 2, v 3, v 4]

def endE : List E :=
  let v' := (v 0 + k (1 <<< 30)).sar 31
  let r := (v 1 + k (1 <<< 31)).sar 32
  [(((k 2 * v 0 + k 1) * (v 5).shl 30 - v' * v 6).shl 32).sar 32, v',
   ((v 1 * (v 5).shl 30 - r * v 6).shl 32).sar 32, r]

/-- Double words, as pairs. -/
def add (a b : E × E) : E × E := (a.1 + b.1, op .adc a.2 b.2 (op (.carry 64) a.1 b.1 (k 0)))
def smul (a b : E) : E × E := (a * b, op .smulh a b (k 0))
def umul (a b : E) : E × E := (a * b, op .umulh a b (k 0))
def down (a : E × E) : E := a.1.shr 60 ||| a.2.shl 4
def addIf (c : Bool) (a b : E × E) : E × E := if c then add a b else a

/-- On u, v, q, r, j, k, x, y (two words each), a limb of a, of b and of p. -/
def limbE (c : Bool) : List E :=
  let x := addIf c (add (add (down (v 6, v 7), (v 7).sar 60) (smul (v 0) (v 10).get)) (smul (v 1) (v 11).get)) (umul (v 4) (v 12))
  let y := addIf c (add (add (down (v 8, v 9), (v 9).sar 60) (smul (v 2) (v 10).get)) (smul (v 3) (v 11).get)) (umul (v 5) (v 12))
  [v 0, v 1, v 2, v 3, v 4, v 5, x.1, x.2, y.1, y.2, (x.1 &&& k LOW60).put, (y.1 &&& k LOW60).put]

def updateLoop (c : Bool) (s : List SV) : List SV → List SV → List SV → BM (List SV × List SV)
  | ai :: a, bi :: b, p => do
    let r ← block (s ++ [ai, bi, p.headD (.c 0)]) (limbE c)
    let rest ← updateLoop c (r.take 10) a b p.tail
    pure (r.getD 10 (.c 0) :: rest.1, r.getD 11 (.c 0) :: rest.2)
  | _, _, _ => do pure (← block s [(down (v 6, v 7)).put], ← block s [(down (v 8, v 9)).put])

/-- On u, v, q, r, the first limbs of a, b and p, and inv. -/
def firstE (c : Bool) : List E :=
  let x := add (smul (v 0) (v 4).get) (smul (v 1) (v 5).get)
  let y := add (smul (v 2) (v 4).get) (smul (v 3) (v 5).get)
  let j := if c then x.1 * v 7 &&& k LOW60 else k 0
  let i := if c then y.1 * v 7 &&& k LOW60 else k 0
  let x := addIf c x (umul j (v 6))
  let y := addIf c y (umul i (v 6))
  [v 0, v 1, v 2, v 3, j, i, x.1, x.2, y.1, y.2]

/-- The arguments of `update` for `n` limbs: a, b, the matrix, and the words of the field. -/
def update (c : Bool) (n : Nat) (x : List SV) : BM (List SV) := do
  let a := x.take n
  let b := (x.drop n).take n
  let p := x.drop (2 * n + 9)
  let s ← block (((x.drop (2 * n)).take 4) ++ [a.headD (.c 0), b.headD (.c 0), p.headD (.c 0), x.getD (2 * n + 8) (.c 0)]) (firstE c)
  let r ← updateLoop c s a.tail b.tail p.tail
  pure (r.1 ++ r.2)

/-- The number of limbs follows from the number of arguments. -/
def updateAll (c : Bool) (k : Nat) (x : List SV) : BM (List SV) := do
  check (Nat.ble k x.length)
  update c ((x.length - k) / 2) x

/-! ## The runs -/

structure Run where
  w : List SV
  turns : SV
  f : List SV
  g : List SV
  d : List SV
  e : List SV

def consts (l : List Word) : List SV := l.map .c

/-- The field as it lies in memory. -/
def layout (F : Field) : List Word :=
  [.ofNat 64 F.words, .ofNat 64 F.bits, .ofNat 64 F.limbs, .ofNat 64 F.passes, F.inv] ++ F.p ++ List.replicate (9 - F.limbs) 0

def startE (F : Field) : List E :=
  (List.range F.limbs).map fun i =>
    let j := 60 * i / 64
    let n := 60 * i % 64
    let high := if j + 1 < F.words then ((fold (k 0) (v (j + 1))).shl 1).shl (63 - n) else k 0
    (((fold (k 0) (v j)).shr n ||| high) &&& k LOW60).put

def start (x : List SV) (F : Field) (d e : List Word) : BM Run := do
  pure ⟨consts [0, 0, 0, 0, 0], .c 0, consts (F.p.map PUT), ← block x (startE F), consts d, consts e⟩

def shorten : List SV → BM (List SV)
  | [x, y] => block [x, y] [((v 0).get + (v 1).get.shl 60).put]
  | x :: l => do pure (x :: (← shorten l))
  | [] => pure []

def turnE (a b c : E) : E := (b ^^^ c) &&& (b ^^^ a)

/-- A group: the registers after it and its matrix. -/
def group (w fg : List SV) : BM (List SV × List SV) := do
  let b ← app 2 (w ++ fg) 7
  let w ← times (app 0 · 5) 30 (b.drop 2)
  pure (w, ← app 3 (w ++ b.take 2) 4)

def halves (n : Nat) (l : List SV) : List SV × List SV := (l.take n, l.drop n)

def pass (invert : Bool) (F : Field) (z : Run) (i : Nat) : BM Run := do
  let n := z.f.length
  let fg ← block (z.f.take 2 ++ z.g.take 2) [(v 0).get + (v 1).get.shl 60, (v 2).get + (v 3).get.shl 60]
  let A ← group z.w fg
  let B ← group A.1 (← block (A.2 ++ fg) [(v 0 * v 4 + v 1 * v 5).shr 30, (v 2 * v 4 + v 3 * v 5).shr 30])
  let c ← block (A.2 ++ B.2) [v 4 * v 0 + v 5 * v 2, v 4 * v 1 + v 5 * v 3, v 6 * v 0 + v 7 * v 2, v 6 * v 1 + v 7 * v 3]
  let fg := halves n (← app 4 (z.f ++ z.g ++ c) (2 * n))
  let de ← (if invert then do pure (halves F.limbs (← app 5 (z.d ++ z.e ++ c ++ consts (layout F)) (2 * F.limbs)))
    else pure (z.d, z.e))
  let turns ← (v 0 ^^^ (turnE (v 1) (v 2) (v 3) ^^^ turnE (v 4).get (v 5).get (v 2))).build
    [z.turns, A.2.getD 1 (.c 0), c.getD 1 (.c 0), B.2.getD 1 (.c 0), z.f.getLastD (.c 0), fg.1.getLastD (.c 0)]
  if n > 2 ∧ 129 * F.bits + 19 ≤ 56 * 60 * i + 73 * 60 * (n - 1) then
    pure ⟨B.1, turns, ← shorten fg.1, ← shorten fg.2, de.1, de.2⟩
  else pure ⟨B.1, turns, fg.1, fg.2, de.1, de.2⟩

def passes (invert : Bool) (F : Field) : List Nat → Run → BM Run
  | [], z => pure z
  | i :: l, z => do passes invert F l (← pass invert F z i)

def symbol (z : Run) : BM SV :=
  (((v 3 ^^^ (v 4).shr 1 ^^^ (v 3 ^^^ v 4 ^^^ v 5).shr 63) &&& k 1) - k 1).build (z.w ++ [z.turns])

def isSquare (F : Field) (x : List SV) : BM SV := do
  symbol (← passes false F (List.range' 1 F.passes) (← start x F [] []))

def subtract (borrow : SV) : List SV → List Word → BM (List SV × SV)
  | di :: d, pi :: p => do
    let t := (v 0).get - k pi + v 1
    let r ← block [di, borrow] [(t &&& k LOW60).put, t.sar 63]
    let rest ← subtract (r.getD 1 (.c 0)) d p
    pure (r.getD 0 (.c 0) :: rest.1, rest.2)
  | _, _ => pure ([], borrow)

def select (borrow : SV) : List SV → List SV → BM (List SV)
  | di :: d, ei :: e => do
    pure ((← (fold (fold (fold (k 0) (v 0)) (v 1) &&& v 2) (v 1)).build [di, ei, borrow]) :: (← select borrow d e))
  | _, _ => pure []

def wordsE (F : Field) : List E :=
  (List.range F.words).map fun i =>
    let j := 64 * i / 60
    let n := 64 * i % 60
    let high := if j + 1 < F.limbs then (v (j + 1)).get.shl (60 - n) else k 0
    (v j).get.shr n ||| high

def finish (z : Run) (F : Field) : BM (List SV) := do
  let last ← block z.f [(k 1 - ((v 0).get &&& k 2)).shl 54, k (1 <<< 59), k 0, k 0]
  let d := (← app 5 (z.d ++ consts (F.p.map PUT) ++ last ++ consts (layout F)) (2 * F.limbs)).take F.limbs
  let r ← subtract (.c 0) d F.p
  block (← select r.2 d r.1) (wordsE F)

def invertIsSquare (F : Field) (x : List SV) : BM (List SV) := do
  let z ← passes true F (List.range' 1 F.passes) (← start x F ((List.range F.limbs).map fun _ => PUT 0)
    ((List.range F.limbs).map fun i => PUT (if i = 0 then 64 else 0)))
  pure ((← finish z F) ++ [← symbol z])

/-! ## The checks -/

def uFold : Sum := ⟨"fold", [.word, .arr 0 true false], [array 1 false], false, true, 1, none⟩
def uBegin : Sum := ⟨"begin", [.arr 0 false true, .arr 1 true true, .word, .word], [array 2 true, array 5 true], false, false, 2, none⟩
def uEnd : Sum := ⟨"end", [.arr 0 false true, .arr 1 true false, .arr 2 true false],
  [array 4 true, array 5 false, array 2 false], false, false, 3, none⟩
def uExact (n : Nat) : Sum := ⟨"update", [.arr 0 true true, .arr 1 true true, .arr 2 true false, .num n, .num 0],
  [array n true, array n true, array 4 false], false, false, 4, none⟩
def uModulo (n : Nat) : Sum := ⟨"update", [.arr 0 true true, .arr 1 true true, .arr 2 true false, .num n, .arr 3 true false],
  [array n true, array n true, array 4 false, array 14 false], false, false, 5, none⟩

def parts : List Sum := [once, uFold, uBegin, uEnd, uModulo 7, uModulo 9] ++ (List.range' 2 8).map uExact

/-- The results of the executor are the words that `twin` builds. -/
def same (twin : List SV → BM (List SV)) (ins outs : List SV) (s : S) : Bool :=
  ((do check (← sameAll outs (← twin ins)); check (isZero s.fault); check (← peek NistP.Word.finish) : BM Unit) s.b).isSome

/-- The text of `u`, with the calls of `sums` kept, computes the words that `twin` builds. -/
def Agrees (P : Program) (sums : List Sum) (u : Sum) (twin : List SV → BM (List SV)) : Prop :=
  ∃ n ins outs s, whole (pathEnv P [] sums u []) u n = some (ins, outs, s) ∧ same twin ins outs s = true

/-- The same in one evaluation, for short functions. -/
def agree (P : Program) (sums : List Sum) (u : Sum) (twin : List SV → BM (List SV)) : Bool :=
  (whole (pathEnv P [] sums u []) u 1000).any fun r => same twin r.1 r.2.1 r.2.2

theorem Agrees.of {P sums u twin} (h : agree P sums u twin = true) : Agrees P sums u twin :=
  let ⟨_, a, b⟩ := (Option.any_eq_true _ _).1 h; ⟨_, _, _, _, a, b⟩

end Symbol.Twin
