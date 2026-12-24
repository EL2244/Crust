import TowerBytes.TwoLaneImageTest
import TowerProofs.AnchorTableSeal
import TowerProofs.MaskedSealProgram
/-! The image with masked small seals, anchors by a table; no batch, no top. The check. -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL
variable (I : Im)
def la : ℕ := min (hw I.m 14) 15
/-- the shape with the units of the mask -/
def vX (i : ℕ) : Vs := let s := I.vC i; let f := s.k.f; let kb := (max 1 (I.su i 3 / 128) * s.NU + s.MU) * 2 ^ (s.hb - 2 - s.jj); let LN := max 8 (lg kb - 1); let d := 2 ^ ((GSeal.ImagePinning.q0 s).lk - (f.lv.getLastD (GSeal.ImagePinning.q0 s)).lk)
  { s with k := { s.k with f := { f with LN, ns := 3 * 2 ^ (f.gg + 4), NE := max 1 (I.su i 3 / 128), mf := (kb * 256 + d - 1) / d, lv := f.lv.map fun x => { x with lk := x.lk + LN - f.LN } } } }
/-- levels: masked, first upper, other upper, seeded -/
def lX (i : ℕ) (s : Vs) : VO.Lu × VO.Lu × List VO.Lu × VO.Lu := let l := I.lu i s; ({ l.1 with R := 8 }, l.2.1.headD l.1, l.2.1.tail, l.2.2)
def gdX (i : ℕ) : GD 1 := let s := I.vX i; let l := I.lX i s
  tabD (I.hd i (2 * I.su i 6) (.inl c0, [])) s.k I.la (s.tvX l.1 l.2.1 l.2.2.2 l.2.2.1 (s.sx I.la)) fun _ => s.refX l.1 l.2.1 l.2.2.2 l.2.2.1 (s.k.f.ns + 2 * 2 ^ I.la)
def preX (ptr : Tm → ℕ) (pa : Array Q → ℕ) (i : ℕ) : GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool) := let d := I.gdX i; let r := d.ref (); let s := cps ptr pa r {} []; let e := I.su i 19 / 4 % 2 = 1
  (d, wr (if e then (· / 8 + 1) else nbA) e (I.vX i).k.f.lv, r, (test (lift d.tv) · s))
/-- V without its four rows 'lane = word of the anchor', S -/
def kx (j : ℕ) : KeccakPrograms.ByteWires.Raw := if j = 0 then let P := I.V.P.hide; { I.V with P, wU := KeccakPrograms.ByteWires.wus P, hw := rfl } else I.S
def ancB (b : ByteArray) : Dg := itemB (b.extract 32 64)
/-- The leaf check; k = kx. A record of lane V is D | anchor | proof, and the anchor stands in its lanes -/
def leafSeal (k : ℕ → KeccakPrograms.ByteWires.Raw) (b : ℕ × ByteArray) : OP (List TowerField.K) (List TowerField.K) Bool := let R := k b.1; let A := pq (ancB b.2)
  KeccakPrograms.ByteWires.check (if b.1 = 0 then { R with P := { R.P with fx := ([16], [18], A.1) :: ([20], [22], A.2) :: R.P.fx }, hw := R.hw } else R) b.2
/-- the first format with room for n cells -/
def fit (n : ℕ) : ℕ := ((List.range I.nf).find? (n ≤ I.su · 3)).getD 99
section
variable (k : ℕ → KeccakPrograms.ByteWires.Raw) (p : ℕ → GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool))
/-- The check of a seal, over G; p = preX -/
def chkSeal (e : Ob) : P := let q := p e.1; let d := q.1; let nt := e.2.1; let L := e.2.2.1; let b := e.2.2.2; let n := (L.length - nt) / d.k
  GSeal.ImagePinning.gd (e.1 < I.nf ∧ (L.length = d.k * n + nt ∧ n < 2 ^ 32 ∧ nt < 2 ^ 24) ∧ d.adm n L ∧ 32 ≤ b.size ∧ 0 < n ∧ ⟨0, 0, 0, 0⟩ ∉ L.take (d.k * n) ∧ e.1 = I.fit n ∧ b.size < 2 ^ 18 + 32) <| checkRef (lyLanes d (GSeal.ImagePinning.d32 b 0) n nt L) d.tv q.2.1 q.2.2.2 q.2.2.1 (b.extract 32 b.size)
def chksSeal : List Ob → P
  | [] => .ret true
  | e :: l => (I.chkSeal p e).bind fun r => GSeal.ImagePinning.gd r (chksSeal l)
/-- bare leaves and seals -/
def blockX (lf : List (ℕ × ByteArray)) (ev : List Ob) : P := GSeal.ImagePinning.gd (lf.all fun b => b.1 < 2 && (leafSeal k b).run KeccakPerm.kL) (I.chksSeal p ev)
/-- words in the largest format -/
def big : ℕ := 2 * I.su (I.nf - 1) 3
/-- the partition rule: runs of the largest format in block order, one seal a run, one table -/
def runs (C A : List Dg) (b : List ByteArray) : List Ob := b.zipIdx.map fun x => let r := (C.drop (I.big * x.2)).take I.big; (I.fit (r.length / 2), A.length, r ++ A, x.1)
/-- The block check: C = the words of the cells in block order, A = the tail, b = the seals; a marked tail serves one run -/
def blockP (C A : List Dg) (b : List ByteArray) : P := GSeal.ImagePinning.gd (C.length ≤ I.big * b.length ∧ (A.getLast? = some TL.mark → C.length ≤ I.big)) (I.chksSeal p (I.runs C A b))
/-- the evidence on the wire: each seal but the last after its length -/
def cutB (b : ByteArray) : ℕ → ℕ → List ByteArray
  | 0, o => [b.extract o b.size]
  | n + 1, o => let e := o + 4 + r32 b o; b.extract (o + 4) e :: cutB b n e
def blockB (C A : List Dg) (b : ByteArray) : P := I.blockP p C A (cutB b ((C.length - 1) / I.big) 0)
end
/-- the certificates -/
def crt (i : ℕ) : (LvC ⊕ UdC) × List LvC := let s := I.vX i; let c := (lus (sec I.m 0) i s).zipIdx.map fun (L, j) => let a := fun e => hw (sec I.m 9) (30 * i + 5 * j + e)
    (⟨s.k.f.X, if j = 0 then 8 else L.R, L.nv, L.N + 1, L.k, L.t, L.gq, L.gf, 2 ^ 64 + (L.N + 1), (L.N + 1) * 2 ^ 64, a 0, a 1, a 2, a 3, a 4 :: .replicate (if j = 0 then 7 else L.R - 1) 1⟩ : LvC)
  (.inl (c.headD c0), c.tail)
/-- the least margin of the seals -/
def mX : ℕ := ((List.range I.nf).map (I.su · 2)).foldr min 12
/-- What a block claims -/
def claimP (v : Dg → Dg → Prop) (s : Dg → Prop) (C A : List Dg) : Prop := ∀ (J : ℕ) y, C[J]? = some y → if J % 2 = 0 then ∃ a ∈ A, v y a else s y
/-- What a seal claims: an even word D has evidence with a listed anchor within its bound, an odd word is an item of S -/
def claimX (v : Dg → Dg → Prop) (s : Dg → Prop) (o : Ob) : Prop := let L := o.2.2.1; let n := L.length - o.2.1
  ∀ J < n, ∀ y, L[J]? = some y → if J % 2 = 0 then ∃ A ∈ tabU n L J, v y A else s y
def shpX (j : ℕ) : List ℕ := let h := fun i => hw I.m (64 * j + i); (List.range' 16 8).map h ++ [15, hw I.m 8, hw I.m 9, h 55, 4 - 4 * j, h 50]
variable (f : ℕ → AdF)
/-- all blocks of the circuit, in place -/
def lfX (j : ℕ) : Lf := let x := sec I.m (7 + 11 * j); lfOf (I.kx j) (sec I.m (6 + 11 * j)) { f j with sh := I.shpX j, ex := x, pm := id, inst := id, zb := 0, cap := (nlOf (I.shpX j) x).NB }
def tX : TL := let l := I.lfX f 0; let l' := I.lfX f 1; let B := I.K.P.cut (I.K.P.n0 I.la); let e := KeccakPrograms.Emb.pm B l.KP ⟨0, #[], #[], [], []⟩ 0; let e' := KeccakPrograms.Emb.pm B l'.KP l.KP (r32 (sec I.m 16) 4)
  TL.norm ⟨⟨⟨l, 0, fun _ => (0, 0), fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => 1, fun _ _ => [], fun _ _ => .inl 0, #[], fun _ => false, fun _ => [], fun _ => I.v, fun _ => (.inl c0, [])⟩, 0, fun _ => I.R.P, fun _ => 0⟩,
    2, fun j => if j = 0 then l else l', fun _ => id, fun _ r => if r = 0 then e else e'⟩
def tSeal : TLanes := ⟨I.tX f, I.nf, fun i => I.gdX i, fun i j _ (e : i.1 % 256 = j.1 % 256) => Fin.ext (by have := i.2; have := j.2; unfold FOneLane.Im.nf FOneLane.Im.ns at *; omega)⟩
/-- the leaf rows, with the wires that they name -/
def lfB : Bool := let U := I.K.P; let n := U.n0 I.la; let g := fun i : ℕ => match U.w[i]? with | some (KeccakPrograms.Wire.sum _ l p) => (List.map Prod.snd l ++ List.map Prod.fst p).toArray | _ => #[]
  let u := g (n + 2 ^ (I.la - I.la / 2) + 1); let v := g (n + 1); let h := r32 (sec I.m 4) 4 - 1; let x := 50 * (U.ncall + h / 12) + h % 12 * 4
  U.lfOk I.la x (fun i => u.getD (i + 1) 0) (v.getD · 0) && (U.cut n).bdOk I.la x
end TowerProofs.ByteImages.FTwoLanes.Im
