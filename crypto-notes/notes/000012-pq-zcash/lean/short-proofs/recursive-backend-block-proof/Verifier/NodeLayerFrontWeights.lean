import Verifier.NodeProgramLoader
import Verifier.LayerQueryBackend
/-! A layer: front (three-operand adders, clients, pads), weights of the committed symbols, the Johnson level. E = GF(2^128). -/
namespace TerminalVerifier
/-- operands x y z s u v w of the 112 pairs, as (word, left rotation) -/
def adders (TR NU : Nat) : Array (List (List (Nat × Nat))) := (Array.range 56).flatMap fun n => let h := n / 4; let g := h % 2 * 4 + n % 4
  let st := fun h k => let i := GI[g]![k]!; [(if h = 0 then (if i < 8 then i else NU + i - 8) else if h = 14 then 24 + i else TR + 16 * (h - 1) + i, 0)]
  let rl := fun (a : List (Nat × Nat)) r => a.map fun t => (t.1, (t.2 + r) % 32); let m := fun e => [(8 + SCH[h / 2]![2 * g + e]!, 0)]
  let d1 := rl (st (h + 1) 3) 8 ++ st (h + 1) 0; let b1 := rl (st (h + 1) 1) 7 ++ st (h + 1) 2; let a1 := rl d1 16 ++ st h 3; let c1 := rl b1 12 ++ st h 1
  #[[st h 0, st h 1, m 0, a1, st h 2, d1, c1], [a1, b1, m 1, st (h + 1) 0, c1, st (h + 1) 3, st (h + 1) 2]]
/-- GF(2^8) in E: the first root of y^8 + y^4 + y^3 + y + 1 among the powers of the norms of 2, 3, .. -/
def em (E : GF) : Array F := let c := (Array.range 8).flatMap fun b => E.pows ((16).fold (fun i _ g => E.mul g (E.frob (.ofNat (b + 2)) (8 * i))) 1) 255
  let y := (c.find? fun y => let p := E.pows y 9; (p[8]! + p[4]! + p[3]! + y + 1).isZero).getD 0
  (Array.range 94).map fun i => Map.build (E.pows y 8) (.ofNat i)
def ten (E : GF) (o l : Array F) : Array F := l.flatMap (E.tabm · o)
@[inline] def acc (a : Array F) (i : Nat) (x : F) : Array F := a.modify i (· + x)
def gather (a : Array (Array (Nat × F))) (o : Array F) : Array F := a.foldl (fun o l => l.foldl (fun o x => acc o x.1 x.2) o) o
/-- bit p of block i of client y weighs ka y (al i gam p + Σ c view(bit)), over the (place, c) listed under each view and, for view 0, in xw y -/
structure Fr where
  (nb nw : Nat) (v : F) (terms : Array T3) (T ka al gam view : Array F) (vw xw : Array (Array (Nat × F)))
def front (q : Prog) (pub : Array F) (E K : GF) : M Fr := do
  let g := (← get).par.g; let ai := g.v "ai"; let ab := g.v "ab"; let NB := ab.foldl (· * ·) 1; let sl := ai.foldl (· * ·) 1 - 448; let np := q.A.size
  let dg := 3 * NB + q.rc.size; let nl := if q.kind = 3 then q.nl else 0; let NU := 4 * q.nw; let m := E.mul
  need ((ai ++ ab).all (fun a => 2 ≤ a ∧ a ≤ 60) ∧ 0 < sl ∧ sl ≤ 500 ∧ q.nb ≤ NB ∧ np ≤ sl * NB ∧ q.kc * dg + nl ≤ g.i "deg" ∧ g.i "nb" = q.nb ∧ g.i "nw" = 2 * q.nw) "grid"
  let r := (← coins "tau" E (g.i "deg") 1)[0]!; need (!r.isZero) "zero challenge"
  let rp := E.pows r (dg + 1); let ro := E.pows rp[dg]! (q.kc + 1); let pt := em E
  let j ← hide (128 * 62); let z := (← coins "alg" E 93 1)[0]!; let Lz := (Lg.init E (pt.extract 0 32)).ev E z
  let mut ts := (((Lg.init E pt).ev E z).extract 32).mapIdx fun u c => T3.mk j (128 * u) c
  let mut w : Array (Array F) := #[#[1], #[1], #[1]]; let mut ex := 3
  for (a, k) in ai.map (·, 0) ++ ab.map (·, 1) ++ if q.kc > 1 then [(q.kc, 2)] else [] do
    let j ← hide (128 * (3 * a - 3)); let z := (← coins "alg" E (3 * a - 3) 1)[0]!; let l := (Lg.pts E (3 * a - 2)).ev E z
    ts := ts.map (fun t => { t with co := m t.co l[0]! }) ++ (l.extract 1).mapIdx fun u c =>
      T3.mk j (128 * u) (if u + 1 < a then c + m l[0]! (if k = 0 then 1 else if k = 1 then rp[ex * (u + 1)]! else ro[u + 1]!) else c)
    w := w.modify k (ten E · ((Lg.pts E a).ev E z))
    if k = 1 then ex := ex * a
  let lin := w[0]!; let lam := w[1]!; let ka := w[2]!; let b ← send 256
  let (u, x) := X.many 2 X.f (← chalF "merge" K.s 2); let mu := u[0]!; need (!mu.isZero ∧ !ka.any (·.isZero)) "zero challenge"
  let T := if (← lp).i "jc" = 0 then (X.many 128 K.rnd x).1 else E.tpow (X.f x).1 128; let ya := m (u128 b 0) (u128 b 16 + 1)
  let l0 := Lz.set! 31 0; let l1 := (l0.extract 1).push 0; let lM := l0.mapIdx fun i y => y + Lz[(i + 31) % 32]!
  let gam := (adders (40 + 4 * q.hw) NU).zipIdx.foldl (fun o ((ad, g) : List (List (Nat × Nat)) × Nat) => let a := fun e => m mu lin[112 * e + g]!
    let w := fun e => m lin[112 * e + g]! (m rp[e / 3]! (.pow2 g)); let y := fun e => m ya (w e)
    [(a 0, l1, 5), (y 0, l1, 6), (m u[1]! lin[g]! + y 1, Lz, 15), (a 1 + w 1, l1, 4), (a 1, l0, 8), (w 1, l0, 4), (w 1, lM, 15), (a 2, l0, 5), (y 2, l0, 6),
      (a 3, l0, 96), (y 3, l0, 80), (w 3, lM, 112)].foldl (fun o (x, l, to) => let t := E.tabm x l
      ((List.range 7).flatMap fun e => if Nat.testBit to e then ad.getD e [] else []).foldl (fun o (s : Nat × Nat) => (32).fold (fun i _ o => acc o (32 * s.1 + (i + 32 - s.2) % 32) t[i]!) o) o) o)
    (.replicate (32 * NU + 256) 0)
  let c0 := Map.build (gam.extract (32 * NU) (32 * NU + 128)) (u128 iv3 0); let c := Map.build (gam.extract (32 * NU + 128))
  let y0 := m lam[0]! lin[0]!; let sw := pmap np fun u => m lam[u / sl]! lin[448 + u % sl]!
  let fa := [(q.A, pmap np fun u => m mu sw[u]!), (q.B, pmap np fun u => m (m ya sw[u]!) rp[3 * NB + q.pg[u]! - 3 * (u / sl)]!),
    (q.rc, pmap q.rc.size fun g => m y0 rp[3 * NB + g]!)].foldl (fun a (f, x) => f.size.fold (fun u _ a => acc a f[u] x[u]!) a) (.replicate q.eo.size 0)
  let par := (rp.extract 0 nl).map (m (m (m ka[0]! y0) ro[q.kc]!))
  let mut v := m mu (u128 b 0) + m u[1]! (u128 b 16) + E.dot (q.ct.map fun t => c0 + c (u128 (t.foldl p32 .empty) 0)) 0 lam 0 q.nb + E.dot par 0 pub 1 nl
  let mut vw : Array (Array (Nat × F)) := .replicate (q.view.size / 128) #[]
  for f in [1:q.eo.size - 1] do for e in [q.eo[f]!:q.eo[f + 1]!] do
    let x := if q.ec[e]! = 0 then fa[f]! else m fa[f]! q.coef[q.ec[e]!]!
    if q.ew[e]! < q.npub then v := v + m x pub[q.ew[e]!]! else vw := vw.modify q.ev[e]! (·.push (q.pos[q.ew[e]!]!, x))
  if q.npad ≠ 0 then need (ts.size + 2 = q.npad) "pads"; vw := vw.modify 0 (·.push (q.pos.back!, m u[1]! sw.back!))
  let xw := ka.mapIdx fun y k => let i := E.inv k; (par.mapIdx fun j c => (q.pos[j + 1]!, m i c)) ++
    if y = 0 ∧ q.npad ≠ 0 then ts.mapIdx fun j t => (q.pos[q.padTable + j + 1]!, m i t.co) else #[]
  return ⟨q.nb, q.nw, v, ts, T, ka, lam.extract 0 q.nb, gam.extract 0 (32 * NU), q.view, vw, xw⟩
/-- G_a = Σ_b (bit a of g b) b*_b -/
def dualG (K : GF) (g : Nat → F) : Array F := K.s.fold (fun b _ o => let x := g b
  if x.isZero then o else (128).fold (fun a _ o => if x.bit a then acc o a K.bs[b]! else o) o) (.replicate 128 0)
/-- α ↦ Σ_b μ(α g_b) b*_b, from e_i = μ(X^i) -/
def hank (K : GF) (e G : Array F) : Map := let n := (G.popWhile (·.isZero)).size; .build ((Array.range 128).map fun i => K.dot e i G 0 n)
def Fr.ns (r : Fr) (K : GF) : Nat := (128 * r.nw + K.s - 1) / K.s
/-- one level: a block is ns symbols of K -/
def Fr.sym (r : Fr) (E K : GF) (ph : Map) : Array F := let ns := r.ns K; let T := Map.build r.T
  r.ka.zipIdx.flatMap fun (k, y) => let e := (E.tpow k 256).map fun x => ph (T x); let vw := r.vw.modify 0 (· ++ r.xw[y]!)
    let a := parMap (if r.gam.isEmpty then 0 else ns) 1 fun j => let h := hank K e (dualG K fun b => r.gam.getD (j * K.s + b) 0); r.al.mapIdx fun i x => (i * ns + j, h x)
    let gs : Array (Array (Nat × F) × Nat) := (vw.zipIdx.flatMap fun (l, v) => (l.foldl (fun (o : Array (Array (Nat × F))) x => o.modify (x.1 % 256) (·.push x)) (.replicate r.nw #[])).map (·, v)).filter (·.1 ≠ #[])
    let b := parMap gs.size 1 fun n => let (l, v) := gs[n]!; let u := 128 * (l[0]!.1 % 256)
      (Array.range 3).flatMap fun d => let j := u / K.s + d; let G := dualG K fun b => let c := j * K.s + b; if u ≤ c ∧ c < u + 128 then r.view[128 * v + c - u]! else 0
        if G.all (·.isZero) then #[] else let h := hank K e G; l.map fun x => (x.1 / 256 * ns + j, h x.2)
    gather (a ++ b) (.replicate (r.nb * ns) 0)
/-- pads of the ring rounds -/
def ny (ar : List Nat) (s : Nat) : Nat := (s.fold (fun i _ (T, n) => let h := (T + arity ar i - 1) / arity ar i; (h, n + (T - 1) / h)) (s, 0)).2
def level1 (q : Prog) (pub : Array F) : M Circ := do
  let p ← lp; let s := p.i "s"; let zk := p.i "zk"
  return ⟨(q.kc * q.nb * ((128 * q.nw + s - 1) / s) + zk * ny (p.v "ra") s) * s, 0, false, fun _ K => do
    let E := GF.init 128; let r ← front q pub E K
    return { v := ⟨r.v, #[]⟩, sym := fun ph yw => (r.sym E K ph ++ if zk = 0 then #[] else yw, 0), raw := r.terms, T0 := r.T }⟩
/-- Cantor basis, low bit 0 -/
def cantor (E : GF) : Array F := let c := Map.build (Ext.gauss ((Array.range 128).map fun i => if i = 0 then E.bs[0]! else E.FB[128 + i]! + .pow2 i))
  (31).repeat (fun a => a.push (c a.back!)) #[1]
/-- level 2 -/
def level2 (q : Prog) (pub : Array F) : M Circ := do
  let p ← lp; let E := GF.init 128; let m := E.mul; let zk := p.i "zk"; let jc := p.i "jc"; let ar := p.v "ja"; let nq := p.i "jq"; let np := p.i "jnp"; let kc := q.kc
  let r1 := (q.nw + jc - 1) / jc; let pr := ar.scanl (· * ·) 1; let R := pr.getLast!; let n := R / kc; let sp := n - r1
  let s0 := (pr.zip ar.dropLast).foldl (fun s e => if e.1 ≤ kc then max 1 (e.1 * e.2 / kc) else s) (p.i "js" 1)
  let on := fun t => t / kc < s0 ∨ s0 + sp ≤ t / kc ∨ zk = 1 ∧ t = kc * s0; let rows := (Array.range R).filter (on ·); let T := zk * (nq + np + 1)
  let b0 := T + zk * (2 + ny (p.v "jra") 128); let k := b0 + jc * q.nb; let jw := p.i "jw"; let nt := (k + jw - 1) / jw; let s := p.i "s"
  need (jc ≤ 64 ∧ nq ≤ 99 ∧ np ≤ 32 ∧ 2 ≤ ar.length ∧ R ≤ 512 ∧ R % kc = 0 ∧ r1 + zk ≤ n ∧ s0 + sp + zk ≤ n ∧ 1 ≤ s0 ∧ s0 = p.i "js" ∧ on (R - 1) ∧ 4 ≤ rows.size ∧ k = p.i "jk" ∧
    10 ≤ jw ∧ jw ≤ 64 ∧ p.v "jra" ≠ [] ∧ (pr.zip ar).all fun (P, w) => 2 ≤ w ∧ w ≤ 16 ∧ (P < kc → kc % P = 0 ∧ (kc % (P * w) = 0 ∨ P * w % kc = 0)) ∧
      (zk = 1 → ∀ u < 2 * w, ∃ x < P, on (x + P * (u / 2) + u % 2 * (R - P * w)))) "Johnson level"
  let fo ← forest 5 "jdep"; let sid := (← get).k0; let cap ← root fo 256
  let eta := (X.many np (X.many ar.length X.f) (← chal "jpin" (p.i "thrjp"))).1; let xi := eta.map (·[0]!)
  need (xi.all fun y => E.frob y 32 ≠ y ∧ xi.count y = 1) "pin point"
  let m0 ← post (np * ar.head!) 128; let _ ← chal "lag"
  let r ← front q pub E E; let om := r.T[0]!
  let (im, v, yw) ← frobenius "ring" E (p.v "jra") ⟨m om r.v, r.terms.map fun t => ⟨t.job, t.bit, m om t.co, 0⟩⟩
  let mut v := v; let mut u := #[1]; let mut a := #[1]; let mut al : Array Val := .replicate np {}
  for (w, i) in ar.zipIdx do
    let g ← post (2 * w - 2 + min i 1 * np * (w - 1)) 128; let z := (X.f (← chal "jfold" (p.i "thrjf"))).1; need (!z.isZero) "zero challenge"
    let pw := E.pows z (2 * w - 1); v := (2 * w - 2).fold (fun j _ v => v.add E g j pw[if j + 1 < w then j else j + 1]!) (v.scale E pw[w - 1]!)
    al := al.mapIdx fun e x => let y := E.pows eta[e]![i]! w
      if i = 0 then w.fold (fun j _ x => x.add E m0 (e * w + j) pw[j]!) x else (w - 1).fold (fun j _ x => x.add E g (2 * w - 2 + e * (w - 1) + j) (pw[j + 1]! + y[j + 1]!)) x
    u := ten E u (pw.extract 0 w); a := ten E a (pw.extract 0 w).reverse
  let ph := Map.build im; let e := kc.fold (fun y _ e => e.zipWith (fun s x => s + m a[R - kc + y]! (ph x)) (E.tpow (m om r.ka[y]!) 256)) (Array.replicate 256 0)
  let rw := fun j => a[kc * (if j % r1 < s0 then j % r1 else j % r1 + sp) + kc - 1]!
  let put := fun (f : F → F) (l : Array (Nat × F)) => l.map fun x => (b0 + x.1 % 256 / r1 * q.nb + x.1 / 256, m (rw (x.1 % 256)) (f x.2))
  let c1 := parMap jc 1 fun c => let h := hank E e (r1.fold (fun j _ H => H.zipWith (fun s x => s + m (rw j) x)
    (dualG E fun b => r.gam.getD (128 * (c * r1 + j) + b) 0)) (.replicate 128 0)); r.al.mapIdx fun i x => (b0 + c * q.nb + i, h x)
  let c2 := parMap r.vw.size 1 fun v => let h := hank E e (dualG E fun b => r.view[128 * v + b]!); put h.ap r.vw[v]!
  let A := gather (c1 ++ c2 ++ r.xw.mapIdx fun y => put (m (m om (m a[R - kc + y]! r.ka[y]!))))
    (.replicate T 0 ++ (if zk = 0 then #[] else #[a[0]!, 1] ++ E.tabm a[0]! yw) ++ .replicate (jc * q.nb) 0)
  return ⟨nt * ((128 * jw + s - 1) / s) * s, 0, true, fun _ K => do
    let (pos, x) ← query "jquery" fo nq (p.i "thrjq") (p.i "jgx") (p.i "jnodes"); need (nodes fo pos ≤ p.i "jnodes") "too many nodes"
    let (be, x) := X.many (nq + np) X.f x; let T0 := (X.many 128 K.rnd x).1; let cb := cantor E
    let jl ← opens fo cap 256 (if p.i "jsid" 1 = 0 then none else some sid) pos (128 * rows.size) (p.i "jnodes")
    let vs := #[v] ++ al.mapIdx fun i x => x.scale E be[nq + i]!
    let raw := (vs.flatMap (·.t)).map (fun t => T3.mk (t.job + t.fr <<< 32) t.bit t.co) ++
      (jl.zip be).flatMap fun (j, b) => rows.mapIdx fun i t => T3.mk (j + 128 <<< 32) (128 * i) (m b u[t]!)
    let tn := fun n (c x : F) => Nat.repeat (fun (o, x) => (ten E o #[1, x], m x (x + 1))) n (#[c], x)
    let lh := ((pos.map fun y => Map.build cb (.ofNat y)) ++ xi).zipWith (fun x c => let l := tn 8 1 x; (l.1, (tn ((k / 256).log2 + 1) c l.2).1)) be
    let lo := (Array.range 256).flatMap fun i => lh.map (·.1[i]!); let hi := (Array.range (k / 256 + 1)).flatMap fun i => lh.map (·.2[i]!)
    let A := pmap k fun i => (i % nt * 256 + i / nt, A[i]! + E.dot lo (i % 256 * be.size) hi (i / 256 * be.size) be.size)
    let r : Fr := ⟨nt, jw, 0, #[], T0, #[1], #[], #[], r.view, #[A], #[#[]]⟩
    return { v := ⟨vs.foldl (· + ·.c) 0, #[]⟩, sym := fun ph _ => (r.sym E K ph, 0), raw, T0, xpos := pos,
             TB := (Array.range 128).map fun i => m (m cb[i % 8]! (.pow2 (i / 32))) (m cb[i / 8 % 2 * 8]! cb[i / 16 % 2 * 16]!) }⟩
end TerminalVerifier
