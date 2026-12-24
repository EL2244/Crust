import Verifier.MerkleForests
import Verifier.DeepPinField
/-! One layer from the commitment to the queries; claims on hidden words; Frobenius and product rounds. -/
namespace TerminalVerifier
/-- co times (the word at this bit of the job)^(2^fr) -/
structure Term where (job bit : Nat) (co : F) (fr : Nat) deriving Inhabited
structure Val where (c : F := 0) (t : Array Term := #[]) deriving Inhabited
def Val.scale (v : Val) (f : GF) (a : F) : Val := ⟨f.mul v.c a, v.t.map fun x => { x with co := f.mul x.co a }⟩
def Val.add (v : Val) (f : GF) (m : Msg) (i : Nat) (co : F) (fr : Nat := 0) : Val := match m.job with
  | none => { v with c := v.c + f.mul co (if fr = 0 then m.e[i]! else f.frob m.e[i]! fr) }
  | some j => { v with t := v.t.push ⟨j, i * f.s, co, fr⟩ }
def GF.rnd (f : GF) : X F := f.coin <$> X.f
def Sm.rnd (f : Sm) (n : Nat) : X Poly := X.many n ((fun x => (x &&& f.mask).toUInt32) <$> X.u32)
/-- n coins of a draw with nu roots -/
def coins (kind : String) (f : GF) (nu n : Nat) : M (Array F) := do return (X.many n f.rnd (← chalF kind f.s nu)).1
/-- the coins of the generated system -/
structure Pk where (f : GF) (x : Xof)
def arity (l : List Nat) (i : Nat) : Nat := l.getD (min i (l.length - 1)) 2
/-- (blocks - 1, block length) of the rounds that bring T down to m or less -/
def steps (ar : List Nat) (m : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | n + 1, i, T => if T ≤ m then [] else let h := (T + arity ar i - 1) / arity ar i; ((T + h - 1) / h - 1, h) :: steps ar m n (i + 1) h
def fgo (kind : String) (f : GF) : List (Nat × Nat) → Val → M (Array F × Val × Array F)
  | [], v => pure (#[1], v, #[])
  | s :: t, v => do
    let m ← post s.1 f.s; let rho ← coins kind f 1 s.1
    let r ← fgo kind f t (s.1.fold (fun j _ v => (v.add f m j 1).add f m j rho[j]! (f.neg ((j + 1) * s.2))) v)
    pure (.ofFn (n := (s.1 + 1) * s.2) fun n => f.mul r.1[n.1 % s.2]! (f.frob (#[1] ++ rho)[n.1 / s.2]! (f.neg (n % s.2))), r.2.1, rho ++ r.2.2)
/-- The rounds S of Section 3.2, which turn a claim about bits into one about symbols. Returns the images of the X^c under the resulting map, the new claim and the challenges. -/
def frobenius (kind : String) (f : GF) (ar : List Nat) (v : Val) : M (Array F × Val × Array F) := do
  need (ar.all (2 ≤ ·)) "arity"; let r ← fgo kind f (steps ar 1 64 0 f.s) v
  pure (.ofFn (n := f.s) fun c => f.dot r.1 0 (.ofFn (n := f.s) fun o => f.FB[f.neg o * f.s + c]!) 0 f.s, r.2)
def pgo (f : GF) (m : Nat) : List (Nat × Nat) → Val → M (Array F × Array F × F × Val)
  | [], v => do let g ← post m f.s true; let r ← coins "tail" f 1 m; pure (r, g.e, 1, m.fold (fun i _ v => v.add f g i r[i]!) v)
  | s :: t, v => do
    let g ← post (2 * s.1) f.s; let r ← coins "prod" f (2 * s.1) 1; let pw := f.pows r[0]! (2 * s.1 + 1)
    let o ← pgo f m t ((2 * s.1).fold (fun j _ v => v.add f g j pw[if j < s.1 then j else j + 1]!) (v.scale f pw[s.1]!))
    pure (pmap ((s.1 + 1) * s.2) fun n => f.mul pw[n / s.2]! o.1[n % s.2]!, pmap ((s.1 + 1) * s.2) fun n => f.mul pw[s.1 - n / s.2]! o.2.1[n % s.2]!,
      f.mul o.2.2.1 pw[s.1]!, o.2.2.2)
/-- product rounds and tail on ns symbols: weights of the left and of the right symbols, the claim -/
def prods (f : GF) (pa : List Nat) (tail ns : Nat) (v : Val) : M (Array F × Array F × Val) := do
  need (pa.all (2 ≤ ·) ∧ 1 ≤ tail) "arity"; let l := steps pa tail 64 0 ns
  let o ← pgo f (l.foldl (fun _ s => s.2) ns) l v; let is := f.inv o.2.2.1; need (f.mul is o.2.2.1 = 1) "zero challenge"
  pure (pmap ns fun n => f.mul is o.1[n]!, pmap ns fun n => f.mul is o.2.1[n]!, o.2.2.2.scale f is)
/-- a term on a 128-bit word, read through T0; job + 2^32 fr (fr = 128: through TB) -/
structure T3 where (job bit : Nat) (co : F) deriving Inhabited
/-- v is over the layer's field s; if T0 is given (program layer), v.c is over GF(2^128).
sym ph yw = (weight in K of each committed symbol, constant over s); ph : s → K; yw = the ring's coins -/
structure Mid where
  v : Val
  sym : Map → Array F → Array F × F
  (raw : Array T3 := #[]) (T0 TB : Array F := #[]) (xpos : Array Nat := #[])
/-- W committed bits, J product layers; jx: level 1 of the two-level layer (no mask); go gets the fields s and K -/
structure Circ where
  (W J : Nat) (jx : Bool)
  go : GF → GF → M Mid
/-- in group m, data bit off + i of the job weighs u i -/
structure Xt where (job off m : Nat) (u : Array F)
/-- nf groups of L bits sum to 0, one of kap bits to 0, one to c -/
structure Extra where (nf L kap : Nat) (tm : Array Xt) (c : F)
structure Next where (e : ByteArray) (jobs : Array Job) (extra : Extra)
def packS (a : Poly) (L : Nat) : ByteArray := pack (a.map (·.toUInt64)) L
def rdp (n L : Nat) : M Poly := do return (← getS n L).map (·.toUInt32)
/-- byte of bit b of rows 8o.. in a hidden column -/
def cof (j : Job) (L r b o : Nat) : Nat := let h := if j.iv.isSome then 32 else 0; let p := o / 8 * 8 * L + b * min 8 (r / 8 - o / 8 * 8) + o % 8 + h
  let n := r / 8 * L + h; (if !j.sp then p else if p % 168 < 167 then p - p / 168 else n - n / 168 + p / 168) - h
/-- γ'(ζ0^d θ^b / (x - θ)), θ^k2 = ze -/
def wr (X : Ext) (k2 : Nat) (ze : F) (ga : Poly) (t : Nat) (x : UInt32) : Poly := let f := X.f; let K := X.K; let D := X.D
  let px := f.pows x (k2 + 1); let mu := K.inv (X.e px[k2]! + ze)
  let a := (Array.range D).map fun d => #[1, ze].flatMap fun w => let c := X.coords (K.mul (K.mul mu (.pow2 d)) w)
    Array.ofFn (n := k2) fun b => f.dot c 0 ga (t + b * D) D
  let pr := px.pop.reverse; .ofFn (n := k2 * D) fun i => f.dot pr 0 a[i.1 % D]! (i / D) k2
def zeta (X : Ext) : Nat → TerminalVerifier.X (Option F)
  | 0 => pure none
  | n + 1 => do let z ← X.K.rnd; if X.deg z then pure (some z) else zeta X n
def unpS (b : ByteArray) (n L : Nat) : Poly := .ofFn (n := n) fun i => (bits b (i * L) L).toUInt32
def ring (K : GF) (ra : List Nat) (md : Mid) (T : Array F) : M (Mid × Array F × Val) := do
  let r ← frobenius "ring" K ra { md.v with c := Map.build (if md.T0.size ≠ 0 then md.T0 else T) md.v.c }
  let u := md.sym (.build (T.map (Map.build r.1))) r.2.2
  return (md, u.1, { r.2.1 with c := r.2.1.c + Map.build T u.2 })
def lags : Nat → M Unit
  | 0 => pure ()
  | n + 1 => do let _ ← chal "lag"; lags n
/-- lags but the first, the layer's own rounds, field change, ring: symbol weights and the claim -/
def middle (C : Circ) (fs K : GF) (ra : List Nat) : M (Mid × Array F × Val) := do
  lags C.J
  let md ← C.go fs K
  let T ← if K.s < fs.s then coins "field" K 1 fs.s else pure ((Array.range fs.s).map F.pow2)
  ring K ra md T
/-- row i: ψ_i on θ^0, θ^1, .. -/
def psi (X : Ext) (r k2 : Nat) (ze : F) (Us : Array F) : Array (Array F) := let m := X.k / X.D; let zi := pmap m (X.zmap ze)
  pmap r fun i => .ofFn (n := k2) fun b => m.fold (fun j _ a => a + zi[j]! (Us.getD ((i * k2 + (k2 - 1 - b)) * m + j) 0)) 0
def ztest (f : Sm) (k n : Nat) (pt : Poly) (y : Nat → Nat → UInt32) (b : ByteArray) : Bool := let z := unpS b (n * k) f.L
  pt.size.all fun i _ => let p := f.pows pt[i]! k; n.all fun h _ => f.dot p 0 z (h * k) k = y h i
/-- n rows of k symbols are read short, rebuilt and absorbed; row h has the value y h i at point i -/
def zrows (f : Sm) (k n : Nat) (pt : Poly) (y : Nat → Nat → UInt32) : M ByteArray := do
  let u ← rdp (n * (k - pt.size)) f.L
  let b := packS ((Array.range n).flatMap fun h => Sm.padd (f.pmul (f.pzero pt) (u.extract (h * (k - pt.size)) ((h + 1) * (k - pt.size)))) (f.pinterp pt (.ofFn (n := pt.size) (y h ·)))) f.L
  need (ztest f k n pt y b) "row"; absorb b; pure b
def hrow (X : Ext) (v : F) : M Poly := do
  let f := X.f; let u := Sm.padd (f.pmul X.M (← rdp (X.k - 1) f.L)) (← rdp (X.k - X.D) f.L)
  let b := packS (Sm.padd u (f.pmul (X.coords (X.K.mul (v + X.sumchk u) X.iw[0]!)) X.M1)) f.L; let h := unpS b (2 * X.k - 1) f.L
  need ((X.k / X.D).fold (fun j _ s => s + X.evK h (X.zt j)) 0 = v) "sum"; absorb b; pure h
def Sm.tab (f : Sm) (a b : Nat) (x : Xof) : Array Poly := (TerminalVerifier.X.many a (f.rnd b) x).1
/-- what the final stage has read and drawn: pin, y0, γ1, z1, weights, h, ζ, y', γ, z -/
structure FO where (w : Array Poly) (b : ByteArray) (g1 : Array Poly) (b1 : ByteArray) (us : Array F) (h : Poly) (ze : F) (y1 : Poly) (g : Array Poly) (z : ByteArray)
/-- the final stage from its own rounds on; Q0 = quotients of the pin, n rows z -/
def finTail (C : Circ) (X : Ext) (fs : GF) (fo : Forest) (p : LP) (r n : Nat) (pos : Array Nat) (col : Array Poly) (Q0 : Nat → Poly)
    (o : Array F → Poly → F → Poly → Array Poly → ByteArray → FO) : M FO := do
  let f := X.f; let t := p.i "t"; let k2 := p.i "k2"; let nc := k2 * X.D; let pt := pos.map (·.toUInt32)
  let md ← middle C fs X.K (p.v "ra"); let h ← hrow X md.2.2.c; let x ← chalF "fold" X.K.s (2 * X.k - 2 + p.i "sig0")
  let some ze := (zeta X 64 x).1 | throw "zeta"
  let b ← send ((nc - X.D) * f.L); let x ← chal "gamma" (p.i "thrgam"); let g := f.tab n (t + nc) x
  let c := (psi X r k2 ze md.2.1).map X.flat; let y1 := unpS b (nc - X.D) f.L ++ X.coords (X.evK h ze)
  let Q1 := pmap pos.size fun i => q1 X k2 ze (comb f nc col[i]! (c[·]!) r y1) pt[i]!
  need (pos.size.all fun i _ => Q1[i]!.2) "quotient"
  let z ← zrows f (k2 * X.k - 1) n pt fun h i => f.dot g[h]! 0 (Q0 i) 0 t ^^^ f.dot g[h]! t Q1[i]!.1 0 nc
  need ((← query "query" fo (p.i "q") (p.i "thrq") (p.i "gx" 1) (p.i "nodes")).1 = pos) "positions differ"
  pure (o md.2.1 h ze y1 g z)
/-- the final stage after its commitment -/
def finBody (C : Circ) (X : Ext) (fs : GF) (fo : Forest) (p : LP) (r : Nat) (pos : Array Nat) (col : Array Poly) : M FO := do
  let f := X.f; let t := p.i "t"; let pt := pos.map (·.toUInt32); let sp := p.i "sp" = 1
  let x ← chal "pin" (p.i "thrpin"); let w := f.tab (r + 1) t x
  let b ← send (t * f.L); let x ← chal (if sp then "gamma1" else "lag") (if sp then p.i "thrpin" else 0)
  let Q0 := pmap pos.size fun i => q0 f (0 :: p.v "m0").toArray t w[0]! (comb f t col[i]! (w[· + 1]!) r (unpS b t f.L)) pt[i]!
  need (pos.size.all fun i _ => Q0[i]!.2) "xi in F"
  if sp then
    let g := f.tab 1 t x; let z ← zrows f (p.i "k2" * X.k - 1) 1 pt fun _ i => f.dot g[0]! 0 Q0[i]!.1 0 t
    let _ ← chal "lag"; finTail C X fs fo p r 1 pos col (Q0[·]!.1) (.mk w b g z)
  else finTail C X fs fo p r 2 pos col (Q0[·]!.1) (.mk w b #[] .empty)
def run (C : Circ) : M Next := do
  let p ← lp; let tm ← term; let c0 ← get; let L := p.i "L"; let D := p.i "D"; let k := p.i "k"; let t := p.i "t"; let sp := p.i "sp"; let k2 := p.i "k2"
  let zk := if C.jx then 0 else p.i "zk"; let q := p.i "q"; let k0 := k - zk * (q + 1); let k1 := k0 / k2; let hl := 2 * k1 - 1 + zk; let kap := L * D
  let s := p.i "s"; let mp := p.i "mp" = 1; let m := k1 / D; let nc := k2 * D; let na := t + nc; let fo ← forest (if tm then 2 else 5) "dep"
  let r0 := ((C.W + kap - 1) / kap + m * k2 - 1) / (m * k2); let r := if tm then r0 + 4 * zk else (r0 + 4 * zk + 7) / 8 * 8
  need (k0 = k2 * (m * D) ∧ 0 < k0 ∧ 2 ≤ D ∧ D ≤ 8 ∧ 80 ≤ kap ∧ kap ≤ 128 ∧ L ≤ 32 ∧ 80 ≤ s ∧ s ≤ 128 ∧ 8 < t ∧ q + 1 < k ∧ q ≤ 48 ∧ fo.n ≤ 2 ^ L ∧
    p.i "eta" = 2 ∧ p.i "iid" = 1 ∧ sp ≤ 1 ∧ zk ≤ 1 ∧ sp * p.i "zk" = 0 ∧ (if sp = 1 then p.i "sig0" = D + 1 else p.i "sig0" < D) ∧
    (if tm then ¬ mp ∧ zk = 0 ∧ t.gcd L = 1 else mp ∧ s = kap ∧ t % D = 0 ∧ (t / D).gcd kap = 1 ∧ 17 ≤ L ∧ L ≤ 24 ∧ t < 2 * k ∧ 24 ≤ nc ∧ p.i "nodes" ≠ 0) ∧
    (zk = 1 → q + 3 ≤ k2 ∧ 2 * D ≤ k1 ∧ t + q ≤ k + 1 ∧ 256 ≤ r0) ∧ (if tm then 0 else p.i "gst") + p.i "vg" = 0) "bad layer parameters"
  let X := Ext.init L D k1; let f := X.f; let K := X.K; let fs := if s = kap then K else GF.init s; let tp := (0 :: p.v "m0").toArray
  let t' := if mp then t / D else t; let a := p.i "a"
  need (tp.all (2 * · < t') && irrL (if mp then kap else L) t' (tapN tp) && X.ok && fs.ok) "modulus"
  need (q < a ∧ a + 2 * t + 9 ≤ fo.n ∧ q.fold (fun j _ y => y * (a - 1 - j)) (p.i "thrq" * 2 ^ c0.par.g.i "lam") < q.fold (fun j _ y => y * (fo.n - j)) (2 ^ 64)) "query bound"
  if tm then
    let e ← commitFin fo L r q; let _ ← finBody C X fs fo p r e.1 (e.2.map (·.map (·.toUInt32))); return ⟨.empty, #[], 0, 0, 0, #[], 0⟩
  let cap ← root fo 0
  let (xk, x) := TerminalVerifier.X.many (t / D) K.rnd (← chal "pin" (p.i "thrpin")); let sd := (TerminalVerifier.X.many 4 TerminalVerifier.X.u64 x).1.foldl p64 .empty; let G := (r + 63) / 64
  let some Mp := minP X tp xk | throw "xi in a subfield"
  let sb ← sq sd ((t + 6) / 7 * G); let phi := (pmap G (c := G) fun g => phiRows f t G g sb).flatten
  let j1 ← hide (t * L)
  let (g0, jz) ← if sp = 1 then do pure (#[(f.rnd t (← chal "gamma1" (p.i "thrpin"))).1 ++ .replicate nc 0], ← hide ((k - 1) * L)) else pure (#[], 0)
  let _ ← chal "lag"; let (md, Us, v) ← middle C fs K (p.v "ra")
  let j2 ← hide (hl * L)
  let some ze := (zeta X 64 (← chalF "fold" kap (hl - 1 + p.i "sig0"))).1 | throw "zeta"
  let zp := K.pows ze (2 * k1); let c := psi X r k2 ze Us
  let c := (if zk = 1 then c.set! r0 (.replicate (k2 - 3) 0 ++ #[zp[D]!, 1, zp[k1 - 1]!]) else c).map X.flat
  let jy ← hide (nc * L)
  let ga := g0 ++ (TerminalVerifier.X.many (2 - sp) (f.rnd na) (← chal "gamma" (p.i "thrgam"))).1
  let jh ← hide ((2 - sp) * (k - 1) * L)
  let (pos, _) ← query "query" fo q (p.i "thrq") (p.i "gx" 1) (p.i "nodes")
  -- the tests as equations on hidden words
  let pt := pos.map (·.toUInt32); let w := ga.map fun g => (wkPow f t Mp pt g).zipWith (fun w x => w ++ wr X k2 ze g t x) pt
  let cx := w.map fun w => pmap q fun i => Array.ofFn (n := r) fun j => f.dot phi[j.1]! 0 w[i]! 0 t ^^^ f.dot c[j.1]! 0 w[i]! t nc
  let pw := pt.map (f.pows · (k - 1))
  let a2 := fun (e : ByteArray) (a : Poly) => let e := a.foldl (p32 · ·.toUInt64) e; if a.size % 2 = 1 then p32 e 0 else e
  let e := q.fold (fun i _ e => (cx ++ w).foldl (a2 · ·[i]!) e) ((pos ++ md.xpos).foldl (p64 · ·.toUInt64) .empty)
  let e := v.t.foldl (p128 · ·.co) (p128 (zp.foldl p128 e) v.c ++ c0.k0 ++ zeros 200)
  let e := (md.raw.foldl (fun e x => p128 (p64 (p64 e x.job.toUInt64) x.bit.toUInt64) x.co) (md.T0.foldl p128 e))
  let jl ← opens fo cap 0 (if p.i "ns" = 0 then some c0.k0 else none) pos (r * L) (p.i "nodes")
  let jobs ← enter
  let lin := fun (a : Poly) => a.flatMap fun x => (L.repeat (fun e : Array F × UInt32 => (e.1.push (.of32 e.2), f.mx e.2)) (.mkEmpty L, x)).1
  let eb := (Array.range L).map fun b => X.emb (.pow2 b); let link := fun (a : Array F) => a.flatMap (K.tabm · eb); let E := GF.init 128; let T0 := Map.build md.T0
  return ⟨e, jobs, 2 * q, L, kap, (pmap (2 * q) fun m => let h := m / q; let i := m % q; let y := w[h]![i]!
    #[Xt.mk (if h < sp then jz else jh) ((h - sp) * (k - 1) * L) m (lin pw[i]!), ⟨j1, 0, m, lin (y.extract 0 t)⟩, ⟨jy, 0, m, lin (y.extract t)⟩,
      ⟨jl[i]!, 0, m, r.fold (fun j _ o => let du := f.dual cx[h]![i]![j]!
        L.fold (fun b _ o => o.set! (8 * cof jobs[jl[i]!]! L r b (j / 8) + j % 8) (.of32 du[b]!)) o) (.replicate (r * L) 0)⟩]).flatten ++
    #[⟨j2, 0, 2 * q, link (zp.extract 0 hl)⟩, ⟨jy, (nc - D) * L, 2 * q, link ((Array.range D).map F.pow2)⟩, ⟨j2, 0, 2 * q + 1, link (X.Ss.extract 0 hl)⟩] ++
    v.t.map (fun x => ⟨x.job, x.bit, 2 * q + 1, K.tabm x.co (K.FB.extract (x.fr * kap) (x.fr * kap + kap))⟩) ++ pmap md.raw.size fun i => let x := md.raw[i]!; let r := x.job >>> 32
      ⟨x.job % 2 ^ 32, x.bit, 2 * q + 1, (E.tabm x.co (if r < 128 then E.FB.extract (128 * r) (128 * r + 128) else md.TB)).map T0⟩, v.c⟩
end TerminalVerifier
