import Validator.ValidatorParts.LagrangeHelpers
import Validator.ValidatorParts.File
/-! The approval's words. -/
namespace ByteValidator
/-- n input forms, then 16 forms a group, as (variable, coefficient); cl, mu by group (NOL: none); the nine words of hm. -/
structure ApTab where
  (n nw : Nat)
  forms : Array (List (Nat × Nat))
  (cl mu : Array Nat)
  hm : Str
  deriving Inhabited
/-- The words of an approval; row weights 151 q + r; words on symbols 4 r + e; X_i at the points, 128 q + i. -/
structure ApW where
  (a2 wr gw N : V)
  deriving Inhabited
/-- The words a5; nu j weighs the approval's row j. -/
def ApW.a5 (w : ApW) (nu : Nat → F) : V := tab 11520 fun k => let q := k / 256; let r := k % 256
  if q < 37 ∧ r < 151 then nu (5 * q + 4) * w.wr[151 * q + r]! + sum 4 fun e => nu (5 * q + e) * w.gw[4 * r + e]!
  else if 40 ≤ q ∧ r < 101 then sum 37 fun p => nu (5 * p + (q - 40)) * w.N[128 * p + r]! else 0
namespace ApprovalWords
def FI : Array (Array V) := tab 16 fun j => frobT ((128 - j) % 128)
def fi (j : Nat) (x : F) : F := appLin FI[j]! x
def CC : F := (sy 0x21)⁻¹
def Y1 : F := ZE[8]!
def Y41 : F := ZE[64]! * Y1⁻¹
def la : V := let r := fun (v k : Nat) => (v <<< k ||| v >>> (8 - k)) % 256
  tab 8 fun j => sum 256 fun v => sy (r v 1 ^^^ r v 3 ^^^ r v 6) * (sy v)⁻¹.frob j
def AL : V := tab 16 fun j => fi j (CC.frob (j % 8) * (la[(j + 1) % 8]!.frob 7 + Y1 * la[(j + 7) % 8]!.frob 1))
def GA : V := tab 16 fun j => fi j (CC.frob (j % 8) * Y1 * la[j % 8]!)
def IF : Array V := tab 16 fun j => tab 128 fun i => fi j (F.xb i)
def D67 : V := lagDen 67
def S8 : V := tab 256 sy
def jq (q : Nat) : Nat := if q < 2 then 8 * q else (q - 2) % 16
def lagx (x : F) : Nat → V → V
  | 0, v => v
  | k + 1, v => let s := sb x k; let c := tab v.size fun j => v[j]! * (s + WT[2 * j]!)
    lagx x k (tab (2 * v.size) fun i => if i % 2 = 1 then c[i / 2]! else v[i / 2]! + c[i / 2]!)
def addForm (g : V) (f : List (Nat × Nat)) (y : F) : V := f.foldl (fun g t => g.modify t.1 (· + if t.2 = 1 then y else y * S8[t.2]!)) g
end ApprovalWords
open ApprovalWords in
/-- From the three digests as (180 B), m, g and the coins ac (1,454 B). -/
def ApTab.words (T : ApTab) (as m : Str) (g : Nat) (ac : Str) : ApW :=
  let b := ac.toArray
  let num := fun (o n : Nat) => val (b.extract o (o + n)).toList
  let Ga := tab 184 fun i => if i < 176 then sy (num (2 * i) 2) else 0
  let th := (ByteValidator.words (ac.drop 416) 51).map (appLin PHI)
  let ep := fun (q : Nat) => th[4 + q]!
  let J := ((List.range 37).foldl (fun (u : Array Nat × List Nat) i =>
    let a := u.1.swapIfInBounds i (i + num (1232 + 6 * i) 4 * (64 - i) / 2 ^ 32); (a, (16 * a[i]! + num (1236 + 6 * i) 1 % 16) :: u.2))
    (Array.range 64, [])).2.mergeSort.toArray
  let r := tab 4 fun s => let x := phi (F.word (ac.drop 352) s); let t := trB x
    x + sy (((phiInv (t + t.frob 16)).lo.toNat ^^^ (s + 1)) % 8) * Y41
  let y := r.map (sb · 5)
  let Z := y.map fun y => prod 67 fun b => y + WT[b]!
  let ls := tab 4 fun s => lagx r[s]! 5 ((lagWith D67 y[s]! 67).map (· * th[s]!))
  let La := tab 2144 fun i => sum 4 fun s => ls[s]![i]!
  let rho := tab 28 fun i => Z[i / 7]! * Z[i / 7]! * r[i / 7]!.pow (i % 7)
  let de := tab 136 fun i => ep (i % 34) * fi (jq (i % 34)) th[i / 34]!
  let us := y.map fun y => lagWith D67 (y + WT[128]!) 67
  let qw := tab 268 fun i => us[i % 4]![i / 4]! * Z[i % 4]! * de[34 * (i % 4) + 18]!
  let Nr := r.map (Xt · 1 5)
  let k := tab 16 fun j => ep (2 + j) * AL[j]! + ep (18 + j) * GA[j]!
  let m1 := mkLin (tab 128 fun i => sum 16 fun j => k[j]! * IF[j]![i]!)
  let m2 := mkLin (tab 128 fun i => CC * (ep 0 * IF[0]![i]! + ep 1 * IF[8]![i]! + ep 25 * IF[7]![i]! + ep 33 * IF[15]![i]!))
  let g0 := T.n.fold (fun u _ g => addForm (g.modify u (· + appLin m1 La[u]!)) T.forms[u]! (appLin m2 La[u]!)) (.replicate (T.nw + 1) 0)
  let gv := T.cl.size.fold (fun i _ g =>
    let y := CC * sum 4 fun s => th[s]! * rho[7 * s + T.cl[i]!]!
    let y := if T.mu[i]! = NOL then y else y * phi (F.word T.hm T.mu[i]!)
    (16).fold (fun p _ g => let v := y * ZE[8 * p]!; addForm g T.forms[T.n + 16 * i + p]! (ep 18 * v + ep 26 * fi 8 v)) g) g0
  let y2 := Y1 + sy 0x21
  let w := tab 2176 fun i => if i < 1088 then y2 * gv[2 * i]! + gv[2 * i + 1]! else
    ep ((i - 1088) / 32) * fi (jq ((i - 1088) / 32)) La[2112 + i % 32]!
  let Zg := J.map fun j => lagx WT[j + 32]! 5 #[1]
  let qn := tab 148 fun i => dot Zg[i / 4]! Nr[i % 4]! 32
  let s8 := tab 176 fun i => dotAt Ga i KA 0 8
  let d := ByteValidator.words ((List.range 3).flatMap (fun i => (as.drop (60 * i)).take 60 ++ zero 4) ++ m ++ le 16 (g * 2 ^ 36)) 15
  { a2 := d.push (Y1 * gv[T.nw]!) ++ tab 148 (fun i => F.ofBool (J[i / 4]!.testBit (i % 4))) ++
      tab 1036 (fun i => F.ofBool (J[i / 28]! / 16 = i / 28 + i % 28)) ++ rho ++ de ++ J.map (fun j => WT[(j + 32) / 32]!) ++ #[0, 0, 0]
    wr := tab 5587 fun i => let q := i / 151; let r := i % 151
      if r < 68 then dotAt w (32 * r) Zg[q]! 0 32 else if r < 135 then dotAt qw (4 * (r - 68)) qn (4 * q) 4 else 0
    gw := tab 604 fun i => if i % 4 < 3 then s8[8 * (i % 4) + i / 4]! else dotAt Ga (24 + i / 4) KA 0 2
    N := J.flatMap fun j => Xt WT[j + 32]! 1 7 }
end ByteValidator
