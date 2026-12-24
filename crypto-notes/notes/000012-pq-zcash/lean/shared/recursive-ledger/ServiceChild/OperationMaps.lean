import ServiceChild.ChildArithmetic
/-! omT over any type with the operations that omG uses; maps that keep the operations keep omG. -/
set_option linter.unusedSectionVars false
namespace CompiledCircuits.ServiceOmTransport
open TowerField SignatureRow
open ServiceTables (sl p2 RHO pj srt fams src msc Sh)
class Ops (α : Type) where
  ad : α → α → α
  dot : List α → List α → α → Nat → α
  (mat y : α → α)
  mats : List α → List α
  sk : K → α → α
  (o i d : α)
export Ops (mat mats sk)
variable {α β : Type} [Ops α] [Ops β]
scoped instance : Add α := ⟨Ops.ad⟩
scoped instance : OfNat α 0 := ⟨Ops.o⟩
scoped instance : OfNat α 1 := ⟨Ops.i⟩
scoped instance : Inhabited α := ⟨Ops.d⟩
def dt (a b : List α) (c : α := 0) (n : Nat := 0) : α := Ops.dot a b c n
def ml (a b : α) (c : α := 0) : α := dt [a] [b] c
scoped instance : Mul α := ⟨(ml · ·)⟩
def sumF (l : List α) : α := l.foldl (· + ·) 0
def tens (h l : List α) : List α := h.flatMap fun a => l.map (a * ·)
def pw2 (k : Nat) (l : List α) : α := sumF (l.zipIdx.map fun (a, i) => sk (p2 (k * i)) a)
def nb (b : Bool) : α := if b then 1 else 0
def kv (e : Nat × Nat) (x : α) : α := sk (.ofNat 64 e.2) ((e.1 % 3).repeat Ops.y x)
def tab0 (c : α) (ey fl fh : List α) (al col ql qh : List α) : α :=
  let L := R 8 fun o => [dt ql (fl.drop o), dt (ql.drop (8 - o)) fl]; let H := R 8 fun o => dt qh (fh.rotateLeft o); let cr := (R 64 fun o => dt L[o % 8]! [H[o / 8]!, H[(o / 8 + 1) % 8]!]).toArray
  (List.range 5).foldr (fun y g => dt (c :: R 5 fun x => ey[(2 * x + 3 * y) % 5]!) (g :: R 5 fun x => let o := RHO[x + 5 * y]!; dt [al[x + 5 * y]!, col[(x + 1) % 5]!] [cr[o]!, cr[(o + 1) % 64]!])) 0
def fin (T : List (List Nat)) (p : List (α × α)) : α := ((if T.length = 1 then id else mats) [dt p.unzip.1 p.unzip.2 0 (T.flatten.foldl (fun h x => (521 * h + x) % (2 ^ 61 - 1)) 1)])[0]!
def prts (val : Nat → Nat → α) : Nat → List (List Nat) → List (α × α)
  | 0, _ => []
  | f + 1, T => let ev := fun T => fin T (prts val f T); let act := (List.range 9).filter fun i => T.any (·[i]! ≠ 0); let var := act.filter fun i => 1 < (pj T (2 ^ i)).length
    let bits := fun (l : List Nat) => (l.map (2 ^ ·)).sum; let v := bits var
    if act.length ≤ 1 then [(sumF (T.map fun t => if t.sum = 0 then 1 else val act[0]! (t.sum - 1)), 1)] else
    let m := if v = 0 then bits (act.take (act.length / 2)) else if act ≠ var then v else ((List.range' 1 (v - 1)).reverse.find? fun q => q &&& v = q && (pj T q).length * (pj T (v - q)).length = T.length).getD 0
    if m ≠ 0 then [(ev (pj T m), ev (pj T (bits act - m)))] else
    let g := var.map fun i => let c := (pj T (2 ^ i)).map fun u => (pj (T.filter (·[i]! = u[i]!)) (511 - 2 ^ i), u); (srt (c.map (·.1))).map fun k => ((c.filter (·.1 = k)).map (·.2), k)
    (g.foldl (fun b x => if x.length < b.length then x else b) g[0]!).map fun x => (ev x.1, ev x.2)
def omG (S : Sh) (c1 nx iv y7 y0 k u0 p0 p6 p7 c y8 y6 p9 : α) (th el et Q El zl z2 e5 ll lh T a8 a4 ey fl fh em QM pm eg : List α) : α :=
  let c2 : α := c1 * c1; let hm := y7 * y8; let h := hm + y7; let h1 : α := h + y8 + 1; let La := tens et el; let TE := (fams S).flatten; let zh := tens e5 z2; let xl := mat (pw2 1 zl)
  let ks := ((TE.filter (0 ≤ ·.w)).map fun e => (e.ka, e.co)).eraseDups; let tb := [[c1, c2, 0, nx, iv, u0 + 1, u0], Q, La ++ El, ks.map fun e => kv e th[e.1 / 3]!, T, lh, ll, zl ++ [xl], zh ++ [p0 + 1, p0]]
  let pr := fun T => prts (fun s i => if i < 256 then tb[s]![i]! else pw2 8 (R 8 fun j => nb (i.testBit j) * zh[j]!)) 20 (srt T); let dp := fun n (p : List (α × α)) => dt p.unzip.1 p.unzip.2 0 n; let ev := fun T => fin (srt T) (pr T)
  let at' := fun (w : Nat) => [w / 16 + 1, w / 4 % 4 + 1, w % 4 + 1]; let lw := R 21 fun l => ev (R 15 fun a => [0, 0, 17 + a, 0] ++ at' (src a l) ++ [0, 0]); let cl := mats (R 5 fun x => sumF (R 5 fun y => lw.getD (x + 5 * y) 0))
  let fam := fun wd => (fams S).flatMap fun f => let T := f.filter fun e => 0 ≤ e.w ∧ (e.vw = 0 && e.j = 255) = wd; if T.isEmpty then [] else pr (T.map fun e =>
    [if e.t < 2 then e.t + 1 else if e.rf = 0 then 0 else 3 + e.rf, e.q + 1, e.lam + 1, ks.idxOf (e.ka, e.co) + 1] ++ at' e.w.toNat ++ if wd then [0, 0] else if e.vw = 1 then [e.j % 8 + 1, e.j / 8 + 1] else [9, 257 + e.j])
  let om := ml h1 (dp 0 (fam false ++ [(dp 0 (fam true), xl * pw2 8 zh)])) (c * tab0 c ey fl fh (R 25 fun l => lw.getD l 0 + cl[(l + 4) % 5]!) cl zl zh)
  -- bit rows: adders of the tag's call, borrows
  let aq : α := c1 + 1; let aP : α := c2 + 1; let L0 := R 8 fun j => dt a8 (zl.drop j); let L1 := R 8 fun j => dt (a8.drop (8 - j)) zl; let H := R 4 fun j => dt a4 (z2.rotateLeft j)
  let e0 := a8[0]! * a4[0]!; let tp := e0 * zl[7]! * z2[3]!; let c0 := L0[0]! * H[0]!; let cS := dt [L0[7]!, L1[7]!] [H[3]!, H[0]!] tp
  let cq := R 32 fun j => let i := (j + 31) % 32; dt [L0[j % 8]!, L1[j % 8]!, aq * L0[i % 8]!, aq * L1[i % 8]!, aq * e0 * zl[i % 8]!] [H[j / 8]!, H[(j / 8 + 1) % 4]!, H[i / 8]!, H[(i / 8 + 1) % 4]!, z2[i / 8]!]
  let w0 := u0 * p0; let s1 := y0 + p6; let kk := k * p7; let eh : α := u0 + p0 + 1; let g0 : α := eh * (s1 + 1); let g1 := ml s1 (u0 + p0) (w0 + p0); let cg := [g0, g1, g0 + eh, g1 + u0 + p0]
  let T1 := R 8 fun j => dt (sl Q j (7 - j)) (T.drop 18); let T0 := R 8 fun j => ml Q[7]! T[25 - j]! T1[j]!
  let ch := R 2 fun d => dt et (R 4 fun e =>
    let y := R 5 fun s => dp e ((List.range (8 - min e 1)).filterMap fun D => if s = 4 ∨ D ≠ 0 ∨ s < e + d then let g := if d = 1 then [0, 16, 24, 40, 48] else [0, 12, 19, 31, 38]
      some ((if s = 4 then Q else if e = 0 then T0 else T1)[D]!, cq[(g[4]! * D + g[e + d]! + 64 - g[s % 4]!) % 32]!) else none)
    dt [cg[(1 + 2 * d) * (e / 2) % 4]!, cg[(1 + 2 * d) * (e / 2 + 3) % 4]!] [dt [y[0]!, y[1]!, y[4]!] [lh[0]!, lh[1]!, T[17]! * lh[2]!], dt (sl y 2 2) (lh.drop 2)])
  let ek : α := k + p7 + 1; let q7 := Q[7]! * T[25]!; let hi := dt (et.drop 2) (lh.drop 2); let ss := g0 * ek * dt [T1[0]!, q7] [dt et lh, et[0]! * lh[0]!]
  let SM := R 7 fun j => T[26 + j / 2]! * (p9 + nb (j % 2 = 0)); let pa := (k + (1 : α)) * dt et pm * dt Q SM
  let pp := dt [g0, kk * (g0 + eh)] [ml (kk * T1[0]!) (dt [et[1]!, et[3]!] [lh[0]!, lh[2]!]) pa, dt [T1[0]! * et[2]!, dt (Q.take 7) (T.drop 17) * et[0]!] [lh[1]!, lh[3]!]]
  let sM := dt em pm * dt QM SM; let pM := (p7 + (1 : α)) * dt [dt (QM.take 7) (T.drop 18), dt (QM.take 7) (T.drop 17)] [dt em.tail lh, em[0]! * lh[3]!]
  let mw := R 9 fun j => if j = 8 then T[16]! * lh[3]! * (ll[3]! * (p0 + (1 : α))) else let w := T[15]! * lh[0]! * ll[j / 2]!; if j % 2 = 1 then w * p0 else w + w * p0
  let ym := R 7 fun i => dp 0 ((msc i).map fun e => (em[e.2 / 8 * 2 + e.2 % 2]! * eg[e.2 / 2 % 4]!, mw[e.1]!)); let cu := ml (aq + c2) cS c0; let cp := ml aP cS c0
  let e2 : α := (s1 + 1) * ek; let ZE := c0 * eh * e2; let ZS := dt [e2 * eh, tp] [cS, dt [e2, dt el.tail ll] [u0 + w0, p0 + w0]]
  dt [h, hm * (y6 + (1 : α))] [dt [p7 + kk, k + kk, cu, cp] [ch[0]!, ch[1]!, ss, pp]
    (dt [q7 * hi, Q[7]! * T[15]! * ZE] [ml (c1 + c2) ZS ZE, dt [c1, aP] [dt (et.drop 2) [lh[1]!, lh[0]!], dt (et.drop 2) [lh[0]!, lh[2]!]]]), dt [g0, cq[0]!] [dt [cu, cp] [sM, pM], dt QM ym]] om
structure Hom (φ : α → β) : Prop where
  ad : ∀ a b, φ (a + b) = φ a + φ b
  dt : ∀ a b c n, φ (dt a b c n) = dt (a.map φ) (b.map φ) (φ c) n
  mat : ∀ a, φ (mat a) = mat (φ a)
  y : ∀ a, φ (Ops.y a) = Ops.y (φ a)
  mats : ∀ l, (mats l).map φ = mats (l.map φ)
  sk : ∀ c a, φ (sk c a) = sk c (φ a)
  o : φ 0 = 0
  i : φ 1 = 1
  d : φ default = default
theorem mR {γ δ} (f : γ → δ) (n g) : (R n g).map f = R n fun i => f (g i) := List.map_map
theorem gt {γ δ} [Inhabited γ] [Inhabited δ] {f : γ → δ} (e : f default = default) (l : List γ) (i : Nat) : f l[i]! = (l.map f)[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> simp [e]
theorem mrot {γ δ} (f : γ → δ) (l : List γ) (i) : (l.rotateLeft i).map f = (l.map f).rotateLeft i := by simp only [List.rotateLeft, List.length_map]; split <;> simp
namespace Hom
variable {φ : α → β} (h : Hom φ)
theorem u1 (p : List (α × α)) : p.unzip.1.map φ = (p.map (Prod.map φ φ)).unzip.1 := by simp
theorem u2 (p : List (α × α)) : p.unzip.2.map φ = (p.map (Prod.map φ φ)).unzip.2 := by simp
theorem g2 (l : List (List α)) (i : Nat) : l[i]!.map φ = (l.map (List.map φ))[i]! := gt (f := List.map φ) rfl l i
include h
theorem ml (a b c) : φ (ml a b c) = ml (φ a) (φ b) (φ c) := h.dt ..
theorem mul (a b) : φ (a * b) = φ a * φ b := (h.ml ..).trans (congrArg _ h.o)
theorem g1 (l : List α) (i : Nat) : φ l[i]! = (l.map φ)[i]! := gt h.d l i
theorem gD (l : List α) (i) : φ (l.getD i 0) = (l.map φ).getD i 0 := by simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> simp [h.o]
theorem sumF (l) : φ (sumF l) = sumF (l.map φ) := by rw [ServiceOmTransport.sumF, ServiceOmTransport.sumF, ← h.o, List.foldl_map]; exact (List.foldl_hom φ fun _ _ => (h.ad ..).symm).symm
theorem tens (a b) : (tens a b).map φ = tens (a.map φ) (b.map φ) := by simp only [ServiceOmTransport.tens, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, h.mul]
theorem pw2 (k l) : φ (pw2 k l) = pw2 k (l.map φ) := by simp only [ServiceOmTransport.pw2, h.sumF, List.zipIdx_map, List.map_map, Function.comp_def, h.sk, Prod.map, id]
theorem nb (b) : φ (nb b) = nb b := by cases b; exact h.o; exact h.i
theorem kv (e x) : φ (kv e x) = kv e (φ x) := by
  rw [ServiceOmTransport.kv, ServiceOmTransport.kv, h.sk]; congr 1; induction e.1 % 3 with | zero => rfl | succ n ih => rw [Nat.repeat, Nat.repeat, h.y, ih]
theorem fin (T p) : φ (fin T p) = fin T (p.map (Prod.map φ φ)) := by unfold ServiceOmTransport.fin; split <;> simp only [h.g1, id, h.mats, List.map_cons, List.map_nil, h.dt, u1, u2, h.o]
theorem prts (v) : ∀ f T, (prts v f T).map (Prod.map φ φ) = prts (fun s i => φ (v s i)) f T
  | 0, _ => rfl
  | f + 1, T => by simp only [ServiceOmTransport.prts, apply_ite (List.map (Prod.map φ φ)), List.map_cons, List.map_nil, Prod.map_apply, h.fin, prts v f, h.sumF, h.i, List.map_map, Function.comp_def, apply_ite φ]
theorem tab0 (c ey fl fh al col ql qh) : φ (tab0 c ey fl fh al col ql qh) = tab0 (φ c) (ey.map φ) (fl.map φ) (fh.map φ) (al.map φ) (col.map φ) (ql.map φ) (qh.map φ) := by
  unfold ServiceOmTransport.tab0; rw [← h.o]
  exact (List.foldr_hom φ fun _ _ => by simp only [List.getElem!_toArray, h.dt, h.g1, g2, mR, List.map_cons, List.map_nil, List.map_drop, mrot, h.o]).symm
theorem omG (S c1 nx iv x y0 k u0 p0 p6 p7 c y8 y6 p9 th el et Q El zl z2 e5 ll lh T a8 a4 ey fl fh em QM pm eg) : φ (omG S c1 nx iv x y0 k u0 p0 p6 p7 c y8 y6 p9 th el et Q El zl z2 e5 ll lh T a8 a4 ey fl fh em QM pm eg) =
    omG S (φ c1) (φ nx) (φ iv) (φ x) (φ y0) (φ k) (φ u0) (φ p0) (φ p6) (φ p7) (φ c) (φ y8) (φ y6) (φ p9) (th.map φ) (el.map φ) (et.map φ) (Q.map φ) (El.map φ) (zl.map φ) (z2.map φ) (e5.map φ) (ll.map φ) (lh.map φ) (T.map φ) (a8.map φ) (a4.map φ) (ey.map φ) (fl.map φ) (fh.map φ) (em.map φ) (QM.map φ) (pm.map φ) (eg.map φ) := by
  simp (config := { maxSteps := 4000000 }) only [ServiceOmTransport.omG, h.ml, h.mul, h.dt, h.ad, h.o, h.i, h.g1, g2, h.gD, h.sumF, h.tens, h.pw2, h.nb, h.kv, h.fin, h.prts, h.tab0, h.mat, h.mats, u1, u2, mR, mrot, sl, List.map_cons, List.map_nil, List.map_append, List.map_drop, List.map_take,
    List.map_tail, List.map_flatMap, List.map_flatten, List.map_filterMap, List.map_map, Function.comp_def, Prod.map_apply, apply_ite φ, apply_ite (List.map φ), apply_ite (List.map (Prod.map φ φ)), apply_ite (Option.map (Prod.map φ φ)), Option.map_some, Option.map_none]
end Hom
end CompiledCircuits.ServiceOmTransport
namespace CompiledCircuits.ServiceTables
open SignatureRow
instance : ServiceOmTransport.Ops F := ⟨(· + ·), (dt · · · ·), mat, F.y, mats, sk, 0, 1, default⟩
attribute [local irreducible] dt mats mat sk pj srt fams R src msc sq eqf
theorem prts_eq (v) : ∀ f, prts v f = ServiceOmTransport.prts v f
  | 0 => rfl
  | f + 1 => funext fun T => by rw [prts, ServiceOmTransport.prts, prts_eq v f]; rfl
open ServiceOmTransport.Hom in
theorem omT_hom {β} [ServiceOmTransport.Ops β] {φ : F → β} (h : ServiceOmTransport.Hom φ) (S t rI lf pt) : let o := S.LR + lgc S.J; let xz := sl t.x o 6; let y := t.x.drop (o + 6); let m := List.map φ; φ (omT S t rI lf pt).1 =
    ServiceOmTransport.omG S (φ t.c1) (φ t.nx) (φ t.iv) (φ y[7]!) (φ y[0]!) (φ y[1]!) (φ xz[5]!) (φ pt[5]!) (φ pt[6]!) (φ pt[7]!) (φ lf.c) (φ y[8]!) (φ y[6]!) (φ pt[9]!) (m t.th) (m (sq y 0 2)) (m (sq y 2 2)) (m (sq y 4 3)) (m (tens (eqf (sl rI (S.LR + 2) 2)) (eqf (rI.take 2))))
      (m (sq pt 0 3)) (m (sq pt 3 2)) (m (sq pt 5 1)) (m (sq pt 6 2)) (m (sq pt 8 2)) (m (tens (sq pt 12 3) (sq pt 10 2))) (m (sq xz 0 3)) (m (sq xz 3 2)) (m lf.ey) (m lf.zl) (m lf.zh) (m (sq y 1 2)) (m (sq y 3 3)) (m (sq pt 7 2)) (m (mats (eqf [xz[5]!, y[0]!]))) := by
  have a1 : ∀ a b c, φ (ml a b c) = _ := h.ml; have a2 : ∀ a b, φ (a * b) = _ := h.mul; have a3 : ∀ a b c n, φ (dt a b c n) = _ := h.dt; have a4 : ∀ a b, φ (a + b) = _ := h.ad; have a5 : φ 0 = _ := h.o; have a6 : φ 1 = _ := h.i
  have a7 : ∀ (l : List F) (i : Nat), φ l[i]! = _ := h.g1; have a8 : ∀ (l : List F) i, φ (l.getD i 0) = _ := h.gD; have a9 : ∀ l, φ (sumF l) = _ := h.sumF; have b1 : ∀ a b, (tens a b).map φ = _ := h.tens; have b2 : ∀ k l, φ (pw2 k l) = _ := h.pw2
  have b3 : ∀ b, φ (nb b) = _ := h.nb; have b4 : ∀ e x, φ (kv e x) = _ := h.kv; have b5 : ∀ T p, φ (fin T p) = _ := h.fin; have b6 : ∀ a b c d, φ (tab0 lf a b c d) = _ := h.tab0 lf.c lf.ey lf.zl lf.zh; have b7 : ∀ a, φ (mat a) = _ := h.mat
  have b8 : ∀ l, (mats l).map φ = _ := h.mats
  simp (config := { maxSteps := 4000000 }) only [omT, ServiceOmTransport.omG, prts_eq, a1, a2, a3, a4, a5, a6, a7, g2, a8, a9, b1, b2, b3, b4, b5, h.prts, b6, b7, b8, u1, u2, ServiceOmTransport.mR, ServiceOmTransport.mrot, sl, List.map_cons, List.map_nil, List.map_append, List.map_drop, List.map_take,
    List.map_tail, List.map_flatMap, List.map_flatten, List.map_filterMap, List.map_map, Function.comp_def, Prod.map_apply, apply_ite φ, apply_ite (List.map φ), apply_ite (List.map (Prod.map φ φ)), apply_ite (Option.map (Prod.map φ φ)), Option.map_some, Option.map_none]
#print axioms omT_hom
#print axioms ServiceOmTransport.Hom.omG
end CompiledCircuits.ServiceTables
