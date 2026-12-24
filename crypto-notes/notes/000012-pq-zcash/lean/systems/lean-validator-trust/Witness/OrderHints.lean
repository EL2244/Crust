import Acceptance.WalletRows.Full
import Lean
/-! Heights for the bits that the payer defines, as runs along each row. Compiled code prints them (runs%). They are not trusted: OrderFacts.lean checks them in the kernel. -/
namespace ByteValidator.Order
open Src Row
/-- On the bits a .. e - 1 of a row, the height is b + s (x - a), and the bits belong to part p. -/
structure Run where (a e b s p : Nat)
/-- Bits that share a height: their ranges, the ranges that they read, their part. -/
abbrev Piece := List (Nat × Nat) × List (Nat × Nat) × Nat
def span (r : Row) (s e : Nat) : Nat × Nat := (aix (r, s), if isCell r then e - s else 0)
def srcSpan (j n : Nat) : Src → Nat × Nat
  | cp r s | cut r s _ | nm r s => span r (s + j) (s + n)
  | bc r s => span r s (s + 1)
  | pre r s => span r s (s + (n - 1))
  | k _ => (0, 0)
def cutAt (n : Nat) : Src → Nat
  | cut _ _ m => min n m
  | _ => n
def pieces (_ : Unit) : List Piece :=
  defF.zipIdx.flatMap (fun (f, p) => let g := fun j n => ((f.2.take 1).map (srcSpan j n), f.2.tail.map (fun x => srcSpan j (cutAt n x) x), p)
    match f.2 with
    | cp r _ :: _ => if r = an 14 ∨ r = an 15 then (List.range f.1).map fun j => g j (j + 1) else [g 0 f.1]
    | _ => []) ++
  (List.range 13).flatMap (fun r => let q := fun o => (List.range 8).map fun u => span (ar 28) (o + 64 * u + 4 * r) (o + 64 * u + 4 * r + 4)
    let w := fun r => if r < 2 then span (ar 59) 0 256 else span (ar (2 * r - 2)) 1024 1152
    [(q 0, [w (r + 1)], 1000), (q 512, q 0, 1005), ([w (r + 2)], w r :: q 512, 1000)]) ++
  (List.range 28).flatMap (fun n => [([span (ar n) 0 512],
      span (ar 59) 0 256 :: if n < 2 then [] else [span (ar (n - 2)) 512 1024, span (ar (n / 2 * 2 - 2)) 1024 1152], 1000), ([span (ar n) 512 1024], [span (ar n) 0 512], 1005)]) ++
  [([span (ar 59) 256 1152], [span (ar 26) 512 1152, span (ar 27) 512 1024], 1000), ([span (ar 29) 512 1024], [], 1005),
    ((List.range 8).map fun u => span (ar 28) (564 + 64 * u) (576 + 64 * u), [], 1005), ([span (bx 2 3) 528 533], [span (bx 2 3) 512 528], 1001)] ++
  (List.range 118).map (fun b => ([span (bx b 0) 1088 1600], [span (bx b 0) 0 1088], 1002)) ++
  (List.range 10).map (fun q => ([span (bx (118 + q) 3) 0 1600], [span (bx (118 + q) 0) 0 1600], 1003)) ++
  rng2 29 512 fun r n => ([span (an r) (1024 + n) (1025 + n)], [span (an r) n (n + 1), span (an r) (512 + n) (513 + n)], 1004)
def height (D : Array (List Nat)) : Nat → Array Nat → Nat → Array Nat
  | 0, m, _ => m
  | f + 1, m, i => if m[i]! ≠ 0 then m else let m := D[i]!.foldl (height D f) m; m.set! i (D[i]!.foldl (fun v b => max v m[b]!) 0 + 1)
def runs (_ : Unit) : List (List Run) := Id.run do
  let P := (pieces ()).toArray
  let mut o := Array.replicate 819200 P.size
  for i in [0:P.size] do for (s, n) in P[i]!.1 do for x in [s:s + n] do o := o.set! x i
  let D := P.map fun q => q.2.1.flatMap fun (s, n) => (((List.range' s n).map (o[·]!)).eraseReps).filter (· < P.size)
  let m := (List.range P.size).foldl (height D 2000) (.replicate P.size 0)
  return (List.range 512).map fun r => ((List.range 1600).foldl (fun (l : List Run) x => let i := o[1600 * r + x]!; if i = P.size then l else
    let v := m[i]!; let p := P[i]!.2.2
    match l with
    | t :: u => if t.e = x ∧ t.p = p ∧ t.e = t.a + 1 ∧ t.b ≤ v then {t with e := x + 1, s := v - t.b} :: u
      else if t.e = x ∧ t.p = p ∧ t.b + t.s * (x - t.a) = v then {t with e := x + 1} :: u else ⟨x, x + 1, v, 0, p⟩ :: l
    | [] => [⟨x, x + 1, v, 0, p⟩]) []).reverse
open Lean Meta in
/-- The runs of the 512 rows, 32 rows to a list. -/
elab "runs%" : term => do
  let R := mkConst ``Run
  let l ← (runs ()).mapM fun r => mkListLit R (r.map fun t => mkAppN (mkConst ``Run.mk) (#[t.a, t.e, t.b, t.s, t.p].map mkRawNatLit))
  let T := mkApp (mkConst ``List [0]) R
  mkListLit (mkApp (mkConst ``List [0]) T) (← (List.range 16).mapM fun i => mkListLit T ((l.drop (32 * i)).take 32))
end ByteValidator.Order
