import Spec.Baselines
import Spec.FourthRoot

/-! Runs the definitions of Spec on lines of standard input: a curve, an operation and numbers in hexadecimal.
A curve is `P-384`, `P-521` or `p,b`. The answer is a line of numbers in hexadecimal, or `none`.

    derive BYTES        s t good sq other X Y Z
    forms s t           X Y Z of form A, x y of C, x y of C′, X Z of D, x y of AC
    try x y c z         s t              (c is 0, 1 or 2)
    write h0 h1 a b     BYTES            (a and b are the top bits)
    root s q            sq z r
    map BYTES           X Y Z            (the fourth-root map)
    unmap x y s bit     u v              (one try of its inverse; without x y, of the identity)
    constants           ETA X0 X1 B BINV K SQRT2
    total t u           x y              (the total branch twice)
    symbols m s         x y
    almost Z u0 u1      x y              (two simplified SWU maps)
    swift u t sign C    x y              (C is the 13 constants) -/
open Standards HashToGroup

def parse (s : String) : Option Nat :=
  s.toList.foldlM (init := 0) fun n c =>
    let d := "0123456789abcdef".toList.idxOf c.toLower
    if d < 16 then some (16 * n + d) else none

def answer {p : Nat} [NeZero p] (E : Weierstrass (GF p)) (op : String) (args : List Nat) : Option (List Nat) :=
  let L := Sec1.mlen (.prime p)
  let F := GF.ofNat p
  let pair (x : GF p × GF p) := [x.1.val, x.2.val]
  let triple (T : Triple p) := T.1.val :: pair T.2
  let pad (a : Nat) : Pad p L := Fin.ofNat _ a
  match op, args with
  | "derive", [X] =>
    let st := mix (halves L (bytesBE (.ofNat _ X)))
    let (good, sq, other) := (lines E st).1
    pair st ++ [good.toNat, sq.toNat, other.toNat] ++ triple (DERIVE E L (bytesBE (.ofNat _ X)))
  | "forms", [s, t] =>
    let st := (F s, F t)
    triple (formA E st) ++ pair (formC E st) ++ pair (formC' E st) ++ pair (formD E st) ++ pair (formAC E st)
  | "try", [x, y, c, z] => pair <$> TRY3 E (F x, F y) (Fin.ofNat 3 c, F z)
  | "write", [h0, h1, a, b] => (write L (F h0, F h1) (pad a, pad b)).map fun X => [Rfc8017.OS2IP X.toList]
  | "root", [s, q] => let (sq, zr) := FourthRoot.ROOT (F s) (F q); sq.toNat :: pair zr
  | "map", [X] => triple (FourthRoot.DERIVE E L (bytesBE (.ofNat _ X)))
  | "unmap", [x, y, s, bit] => pair <$> FourthRoot.TRY E (some (F x, F y)) (F s, bit = 1)
  | "unmap", [s, bit] => pair <$> FourthRoot.TRY E none (F s, bit = 1)
  | "constants", [] =>
    open FourthRoot in [ETA E, X0 E, X1 E, FourthRoot.B E, BINV E, K E, SQRT2].map GF.val
  | "total", [t, u] => pair <$> Baseline.totalTwice E (F t) (F u)
  | "symbols", [m, s] => pair <$> Baseline.twoSymbols E (F m) (F s)
  | "almost", [Z, u0, u1] => pair <$> Baseline.sswuTwiceAlmost E (SQRT · |>.2) (F Z) (F u0) (F u1)
  | "swift", [u, t, sign, a, b, X0, X1, X2, Y0, Y1, K0, K1, M0, M1, N0, N1] => pair <$>
    Baseline.swiftec ⟨F a, F b, F X0, F X1, F X2, F Y0, F Y1, F K0, F K1, F M0, F M1, F N0, F N1⟩ (F u) (F t) (sign = 1)
  | _, _ => panic! s!"no operation {op} with {args.length} numbers"

def line (text : String) : Option String := do
  let curve :: op :: args := text.splitOn " " | none
  let args ← args.mapM parse
  let out ← match curve, (curve.splitOn ",").mapM parse with
    | "P-384", _ => some (answer Sp800186.P384.weierstrass op args)
    | "P-521", _ => some (answer Sp800186.P521.weierstrass op args)
    | _, some [p + 1, b] => some (answer ⟨-3, .ofNat (p + 1) b⟩ op args)
    | _, _ => none
  return out.elim "none" fun xs => " ".intercalate (xs.map fun x => String.ofList (Nat.toDigits 16 x))

partial def main : IO UInt32 := do
  let text := (← (← IO.getStdin).getLine).trimAscii.toString
  if text.isEmpty then return 0
  let some out := line text | IO.eprintln s!"unreadable: {text}"; return 1
  IO.println out
  (← IO.getStdout).flush
  main
