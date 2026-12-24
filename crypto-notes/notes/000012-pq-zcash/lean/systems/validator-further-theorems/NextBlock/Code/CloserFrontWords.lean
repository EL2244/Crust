import NextBlock.Code.CloserProvers
import Validator.ValidatorParts.Validator
/-! The closer's words in the steps before the switch, and the calls of a list by site. -/
namespace ByteValidator
instance {α : Type} [Inhabited α] : Inhabited (PP α) := ⟨.pure default⟩
namespace SealFront
open PP
def rowsAt (m h : Nat) (x : F) (A : Array V) : Array V := tab h fun i => let a := A[2 * i]!; let b := A[2 * i + 1]!; tab m fun k => a[k]! + x * (a[k]! + b[k]!)
/-- Eq rounds on the products of rows A_i, B_i of length m. -/
def eqP (m : Nat) : List F → Array V → Array V → PP Unit
  | [], _, _ => .pure ()
  | _ :: r, A, B => let e := eqL r; let h := 2 ^ r.length
    say #[sum h fun i => e[i]! * sum m fun k => A[2 * i]![k]! * B[2 * i + 1]![k]! + A[2 * i + 1]![k]! * B[2 * i]![k]!,
      sum h fun i => e[i]! * sum m fun k => (A[2 * i]![k]! + A[2 * i + 1]![k]!) * (B[2 * i]![k]! + B[2 * i + 1]![k]!)] fun _ =>
    .round fun c => eqP m r (rowsAt m h c[0]! A) (rowsAt m h c[0]! B)
def hiAt (n : Nat) (A : V) (j : Nat) : F := if (n + 1) / 2 + j < n then A[(n + 1) / 2 + j]! else 0
def crossP : Nat → Nat → V → V → PP Unit
  | 0, _, A, _ => say A fun _ => .round fun _ => .pure ()
  | k + 1, n, A, B => let h := (n + 1) / 2
    say #[sum h fun j => A[j]! * hiAt n B j, sum h fun j => hiAt n A j * B[j]!] fun _ => .round fun x => let y : F := if x[0]! = 0 then 1 else x[0]!
    crossP k h (tab h fun j => A[j]! + y * hiAt n A j) (tab h fun j => y * B[j]! + hiAt n B j)
variable {ι : Type} (wd : ι → V → Array V) (Y : Nat → Nat → Nat → F)
/-- The values of wires, the wire 1, fixed rows, products. -/
def Prog.XV (G : Prog) (x : Nat → Nat → F) (w : Nat → F) : V := let a := G.P.vals G.fw x w
  tab G.size fun i => if i < G.n then a[i]! else if i = G.n then 1 else if i < G.b then (G.vw i).elim 0 fun z => let im := G.P.img z.1; viewOf (im[·]!) x z.2.1 z.2.2
    else G.pr[i - G.b]?.elim 0 fun u => a[u.1]! * a[u.2]!
def Un.XV (u : Un ι) (i : Nat) : V := u.its[i]?.elim #[] fun t => let a := wd t u.nu; u.G.XV (fun l z => Y (u.c + i * u.s + l / 50) (l % 50) z) (word a)
def bv (t : List (Nat × F)) (X : V) : F := lsum t fun z => z.2 * X.getD z.1 0
def down1P (d : Nat) (x : Dy ι) : PP Unit := if x.r = [] then .pure () else
  let u := x.u; let o := u.md.sums[d]!.foldl (u.G.expand u.al) x.o; let t := u.G.take u.al u.md.ents[d]! (acc o u.G.n o[u.G.n]!) #[]; let n := t.2.size
  if n = 0 then .pure () else let R := tab (2 ^ x.r.length) fun i => let X := u.XV wd Y i
      (tab (n + 1) fun k => if k < n then X.getD t.2[k]!.1 0 else sum t.1.size fun w => t.1[w]! * X.getD w 0, tab (n + 1) fun k => if k < n then bv t.2[k]!.2 X else 1)
    eqP (n + 1) x.r (R.map (·.1)) (R.map (·.2))
def downsP (d : Nat) : List (Dy ι) → PP Unit
  | [] => .pure ()
  | x :: l => (down1P wd Y d x).bind fun _ => downsP d l
/-- The first place, and both factors at the unit's point. -/
def Dy.ab (x : Dy ι) : Nat × V × V := let e := eqL x.r
  let X := x.u.its.size.fold (fun i _ (s : V) => let v := x.u.XV wd Y i; tab x.u.G.size fun w => s.getD w 0 + e[i]! * v[w]!) #[]
  (x.off, tab x.T.size fun j => X.getD x.T[j]!.1 0, tab x.T.size fun j => bv x.T[j]!.2 X)
def segV (o : Nat) (a : V) (q : Nat) : F := if o ≤ q ∧ q < o + a.size then a[q - o]! else 0
def levelP (d : Nat) (l : List (Dy ι)) (v : F) : PP Unit := along (fun s _ =>
  let p := places (s.1.map fun x => (d == 1 && x.u.md.fold, x.T.size)); if p.2.1 = 0 then .pure () else
  let u := (s.1.zipIdx.map fun z => ({z.1 with off := p.1[z.2]!} : Dy ι)).map (·.ab wd Y)
  crossP p.2.2 p.2.1 (tab p.2.1 fun q => lsum u fun z => segV z.1 z.2.1 q) (tab p.2.1 fun q => lsum u fun z => segV z.1 z.2.2 q)) (downs d l v) (downsP wd Y d l)
def levelsP : Nat → List (Dy ι) → F → PP Unit
  | 0, _, _ => .pure ()
  | d + 1, l, v => along (fun s _ => levelsP d s.1 s.2) (level d l v) (levelP wd Y d l v)
/-- The weight of bit z of lane q at site c lies at N (64 q + z) + c. -/
def spread (N c : Nat) (k : F) (im : V) (o : Nat) (ls : List Nat) (U : V) : V := ls.foldl (fun U l => if l = NOL then U else
  (List.range 64).foldl (fun U z => acc U (N * (64 * (l % 50) + z) + (c + l / 50)) (k * im[o + z]!)) U) U
def Dy.wts (N : Nat) (U : V) (x : Dy ι) : V := let e := eqL x.r
  (List.range x.u.its.size).foldl (fun U i => (List.range x.o.size).foldl (fun U w => match x.u.G.vw w with
    | none => U
    | some z => let im := x.u.G.P.img z.1; let k := e[i]! * x.o[w]!; let c := x.u.c + i * x.u.s; spread N c k im 64 z.2.2 (spread N c k im 0 z.2.1 U)) U) U
def lastP (L : Nat) (l : List (Dy ι)) : PP Unit := let N := 2 ^ L
  (ips id id L (l.foldl (Dy.wts N) (.replicate (N * 3200) 0)) (tab (N * 3200) fun n => Y (n % N) (n / N / 64) (n / N % 64))).bind fun _ => .pure ()
def frontY (gs : List (Grp ι)) (L : Nat) : PP Unit := let RB := maxL (gs.map fun g => lg g.G.P.nr); let GB := lg gs.length
  .round fun co => let th := pwt (co[·]!) 1 RB; let et := pwt (co[RB + ·]!) 1 GB
  let us := gs.zipIdx.flatMap fun z => z.1.units wd th et[z.2]! ((List.range (lg z.1.its.size)).map (co[RB + GB + ·]!))
  along (fun s _ => lastP Y L s.1) (levels 5 us 0) (levelsP wd Y 5 us 0)
def frontP (gs : List (Grp ι)) (In : Nat → St) (L : Nat) : PP Unit := let t := tab (2 ^ L) fun c => let a := In c; (a, perm a)
  frontY wd (fun c q z => .ofBool (ubit (if q % 2 = 1 then if c < 2 ^ L then t[c]!.2 else perm (In c) else if c < 2 ^ L then t[c]!.1 else In c)[q / 2]! z)) gs L
/-- The permutation call at unused sites: the input whose state after chi of round 3 is zero (proved in padX_eq). -/
def padX : St := #v[0x96000c9d13b6aa74, 0xe7c4a1666f8fa544, 0xaa608fef64b54b78, 0x37698edc61f066b2, 0x4a506754e66cc15d, 0xa1f4170d40961ba7, 0x1503f86c5ec7d7e5,
  0xcecbbfe33fec521c, 0xb7d76fd6f3aa0904, 0x3992d9c0e69029cb, 0x6adac18e8a5581db, 0x5d98c6db065ba967, 0xf68289215e3a7ed0, 0x40f2c38f67f8f793,
  0x246105a9b4041648, 0xe256038bc0053bec, 0x728dcae74ea11c8c, 0x17ffaa63bc48a7b1, 0x4baa10be3c7f3854, 0xfd57fa7e02b10c44, 0x447c45ef0cbc6b96,
  0x1a2281bcac834de7, 0x3c0b70fd7c40a221, 0x3b26edaae6f473d0, 0xe1051f623b2f7abc]
def inAt : List (Grp ι × Array (Array St)) → Nat → St
  | [], _ => padX
  | z :: l, m => let g := z.1; if g.c ≤ m ∧ m < g.c + g.len then z.2[(m - g.c) / g.s]!.getD ((m - g.c) % g.s) padX else inAt l m
def layAll (lay : ι → List St) (gs : List (Grp ι)) : List (Grp ι × Array (Array St)) := gs.map fun g => (g, g.its.map fun t => (lay t).toArray)
end SealFront
def Files.words (fl : Files Lib) (P Q : Pre) (i : Item) : V → Array V := (fl.on i.st.step).wd (if i.st.step = 0 then P else Q) i
end ByteValidator
