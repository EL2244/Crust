import Validator.ValidatorParts.Appr
import Validator.ValidatorParts.Words
/-! The pieces of ApTab.words, by name; gates, parts and the relation on cells. -/
namespace ByteValidator.ApprovalWords
def Gam (ac : Str) : V := let b := ac.toArray; tab 184 fun i => if i < 176 then sy (val (b.extract (2 * i) (2 * i + 2)).toList) else 0
def ths (s : Str) : V := (ByteValidator.words s 51).map (appLin PHI)
def rs (ac : Str) : V := tab 4 fun s => let x := phi (F.word (ac.drop 352) s); let t := trB x
  x + sy (((phiInv (t + t.frob 16)).lo.toNat ^^^ (s + 1)) % 8) * Y41
def Zy (y : F) : F := prod 67 fun b => y + WT[b]!
section
variable (T : ApTab) (r th : V)
def Zs : V := (r.map (sb · 5)).map Zy
def Las : V := let y := r.map (sb · 5); let ls := tab 4 fun s => lagx r[s]! 5 ((lagWith D67 y[s]! 67).map (· * th[s]!))
  tab 2144 fun i => sum 4 fun s => ls[s]![i]!
def rhos : V := let Z := Zs r; tab 28 fun i => Z[i / 7]! * Z[i / 7]! * r[i / 7]!.pow (i % 7)
def des : V := tab 136 fun i => th[4 + i % 34]! * fi (jq (i % 34)) th[i / 34]!
def qws : V := let Z := Zs r; let de := des th; let us := (r.map (sb · 5)).map fun y => lagWith D67 (y + WT[128]!) 67
  tab 268 fun i => us[i % 4]![i / 4]! * Z[i % 4]! * de[34 * (i % 4) + 18]!
def gvs : V := let La := Las r th; let rho := rhos r; let ep := fun q => th[4 + q]!
  let k := tab 16 fun j => ep (2 + j) * AL[j]! + ep (18 + j) * GA[j]!
  let m1 := mkLin (tab 128 fun i => sum 16 fun j => k[j]! * IF[j]![i]!)
  let m2 := mkLin (tab 128 fun i => CC * (ep 0 * IF[0]![i]! + ep 1 * IF[8]![i]! + ep 25 * IF[7]![i]! + ep 33 * IF[15]![i]!))
  let g0 := T.n.fold (fun u _ g => addForm (g.modify u (· + appLin m1 La[u]!)) T.forms[u]! (appLin m2 La[u]!)) (.replicate (T.nw + 1) 0)
  T.cl.size.fold (fun i _ g =>
    let y := CC * sum 4 fun s => th[s]! * rho[7 * s + T.cl[i]!]!
    let y := if T.mu[i]! = NOL then y else y * phi (F.word T.hm T.mu[i]!)
    (16).fold (fun p _ g => let v := y * ZE[8 * p]!; addForm g T.forms[T.n + 16 * i + p]! (ep 18 * v + ep 26 * fi 8 v)) g) g0
def y2 : F := Y1 + sy 0x21
def cws (gv : V) : V := let La := Las r th; tab 2176 fun i => if i < 1088 then y2 * gv[2 * i]! + gv[2 * i + 1]! else
  th[4 + (i - 1088) / 32]! * fi (jq ((i - 1088) / 32)) La[2112 + i % 32]!
/-- The weights of all 4,320 cells (32 row + column), and the constant. -/
def wts : V × F := let gv := gvs T r th; let w := cws r th gv; let q := qws r th; let N := r.map (Xt · 1 5)
  (tab 4320 fun g => if g < 2176 then w[g]! else sum 4 fun s => q[4 * (g / 32 - 68) + s]! * N[s]![g % 32]!, Y1 * gv[T.nw]!)
end
/-- A form on values v; the byte of a lift; the inverse of the box's linear map. -/
def lift (v : V) (f : List (Nat × Nat)) : F := lsum f fun z => S8[z.2]! * v[z.1]!
def hi (t : F) : F := CC * (t + t.frob 8)
def linv (b : F) : F := sum 8 fun j => la[j]! * b.frob j
def mu (T : ApTab) (i : Nat) : F := if T.mu[i]! = NOL then 1 else phi (F.word T.hm T.mu[i]!)
def al (j : Nat) : F := CC.frob (j % 8) * (la[(j + 1) % 8]!.frob 7 + Y1 * la[(j + 7) % 8]!.frob 1)
def ga (j : Nat) : F := CC.frob (j % 8) * Y1 * la[j % 8]!
def lagv (r : F) : V := lagx r 5 (lagWith D67 (sb r 5) 67)
variable (T : ApTab) (t : V)
def Ok : Prop := T.n = 2112 ∧ T.nw = 2176 ∧ ∀ i < T.cl.size, T.cl[i]! < 7
/-- Gates and claims on the bytes b (b 2176 = 1), with ports c. -/
def Holds (b : V) (c : Nat → F) : Prop := (∀ u < 2112, linv b[u]! = (lift b T.forms[u]!)⁻¹) ∧ ∀ i < 7,
  c i = sum T.cl.size fun q => if T.cl[q]! = i then mu T q * sum 16 fun p => ZE[8 * p]! * lift b T.forms[2112 + 16 * q + p]! else 0
def bytesV (v : Str) : V := let b := v.toArray; tab 2177 fun i => if i < 2176 then S8[b[i]!.1]! else 1
/-- Lifts of the wires, and of all forms. -/
def vts : V := tab 2177 fun i => if i < 2176 then if i % 2 = 1 then t[i / 2]! else y2 * t[i / 2]! else Y1
def xts : V := let v := vts t; T.forms.map (lift v)
def pad (q a : Nat) : F := t[1088 + 32 * q + a]!.frob (jq q)
def pads (o n a : Nat) : F := sum n fun j => pad t (o + j) a
def gX : V := let x := xts T t; tab 2144 fun u => if u < 2112 then hi x[u]! else pads t 0 2 (u - 2112)
def gB : V := let v := vts t; tab 2144 fun u => if u < 2112 then let y := linv (hi v[u]!); y.frob 7 + Y1 * y.frob 1 else pads t 2 16 (u - 2112)
def gC : V := let v := vts t; let x := xts T t
  tab 2144 fun u => if u < 2112 then (hi x[u]!).frob 7 + Y1 * linv (hi v[u]!) else pads t 18 16 (u - 2112)
def Qv (r : F) : F := let U := lagWith D67 (sb r 5 + WT[128]!) 67; let N := Xt r 1 5; sum 67 fun b => U[b]! * dotAt t (2176 + 32 * b) N 0 32
def rho (r : F) (i : Nat) : F := let Z := Zy (sb r 5); Z * Z * r.pow i
/-- phi^j of part q at the point r with weights L, on the lifts v, x. -/
def raw (v x : V) (r : F) (L : V) (q : Nat) : F := let j := jq q; let S := fun (a : V) => sum 2112 fun u => L[u]! * a[u]!.frob j
  sum 32 (fun a => L[2112 + a]! * pad t q a) + if q < 2 then CC * S x else if q < 18 then al j * S v else ga j * S v +
    (if j % 8 = 7 then CC.frob 7 * S x else 0) + (if j % 8 = 0 then sum T.cl.size fun i => rho r T.cl[i]! * mu T i * CC *
      sum 16 fun p => ZE[8 * p]! * x[2112 + 16 * i + p]!.frob j else 0) + if j = 0 then Zy (sb r 5) * Qv t r else 0
/-- The true parts, at 34 s + q. -/
def parts (r : V) : V := let v := vts t; let x := xts T t; let L := r.map lagv
  tab 136 fun i => fi (jq (i % 34)) (raw T t v x r[i / 34]! L[i / 34]! (i % 34))
/-- The sum of phi^j over the parts o .. o + n - 1 of point s. -/
def up (p : V) (s o n : Nat) : F := sum n fun j => p[34 * s + (o + j)]!.frob (jq (o + j))
end ByteValidator.ApprovalWords
