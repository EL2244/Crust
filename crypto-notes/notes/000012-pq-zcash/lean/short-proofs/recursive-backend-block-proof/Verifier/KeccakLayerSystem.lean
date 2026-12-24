import Verifier.LayerQueryBackend
import Verifier.KeccakWeightPull
/-! A layer on Keccak calls: the generated system, junctions, unit digits, and the pull of weights through the rounds. -/
namespace TerminalVerifier.KeccakLayerWeights
/-! Places: 3200 c + j is bit j of In, 3200 c + 1600 + j of Out of call c.  An equation: the bits at its places sum to its constant. -/
/-- data bit p of a job whose first call is c -/
def dat (j : Job) (c p : Nat) : List Nat := let q := p + if j.iv.isSome then 256 else 0
  if j.sp then let x := 3200 * (c + q / 1336) + q % 1336; if q < 1336 then [x] else [x, x - 1600] else
  if q < 256 then [3200 * c + q] else [3200 * (c + (q - 256) / 1024) + 256 + (q - 256) % 1024]
def bit (b : ByteArray) (i : Nat) : Bool := (by8 b (i / 8)).toNat.testBit (i % 8)
def firsts (jobs : Array Job) : Array Nat := (jobs.toList.scanl (· + ·.nb) 0).toArray
/-- padding; for each call tag and capacity, chain value; the digest -/
def eqs (jobs : Array Job) (ht : Nat) : List (List Nat × Bool) := let c0 := firsts jobs; jobs.toList.zipIdx.flatMap fun (j, n) => let c := c0[n]!
  (List.range (j.cap - j.bits - j.pn)).map (fun i => (dat j c (j.bits + i), false)) ++ (List.range j.nb).flatMap (fun b =>
    let l := b + 1 = j.nb; let o := if l then j.fz else if j.sp then 56 else 0; let x := 3200 * (c + b)
    let g := (if j.sp ∧ ¬ l then j.tg >>> 36 &&& 15 else (j.tg >>> j.fz.toUInt64 <<< j.fz.toUInt64 + (b <<< 40).toUInt64) >>> o.toUInt64).toNat
    (List.range ((320 - o) * (1 - ht))).map (fun i => ((x + 1280 + o + i) :: if j.sp ∧ b ≠ 0 then [x - 320 + o + i] else [], g.testBit i)) ++
    if b = 0 then j.iv.elim [] fun v => (List.range 256).map fun i => ([x + i], bit v i) else
    if j.sp then [] else (List.range 256).map fun i => ([x + i, x - 1600 + i], false)) ++
  (List.range j.ob).map fun i => ((3200 * (c + j.nb) - 1600 + i) :: j.par.elim [] fun p => dat jobs[p]! c0[p]! (8 * j.off + i), j.par.isNone && bit j.dig i)
def put (s : Array F × F) (e : (List Nat × Bool) × F) : Array F × F := (e.1.1.foldl (fun A x => A.modify x (· + e.2)) s.1, if e.1.2 then s.2 + e.2 else s.2)
/-- (places, constant, group, bits): each of the n equations is a group of one bit, numbered from nf + 2 -/
def ents (jobs : Array Job) (ex : Extra) (E : List (List Nat × Bool)) : List ((List Nat × Bool) × Nat × F) := let c0 := firsts jobs
  E.zipIdx.map (fun e => (e.1, ex.nf + 2 + e.2, 1)) ++ (([], true), ex.nf + 1, ex.c) :: ex.tm.toList.flatMap fun x =>
    x.u.toList.zipIdx.map fun u => ((dat jobs[x.job]! c0[x.job]! (x.off + u.2), false), min x.m (ex.nf + 1), u.1)
def len (ex : Extra) (m : Nat) : Nat := if m < ex.nf then ex.L else if m < ex.nf + 2 then ex.kap else 1
/-- bit b of group m weighs τ_e X^i: s bits in a row share a coin, but the first nf groups, drawn after the n equations, have one each -/
def slot (ex : Extra) (s n m b : Nat) : Nat × Nat := let n1 := (n + s - 1) / s; if m < ex.nf then (n1 + m, b) else
  let i := if m < ex.nf + 2 then n + (m - ex.nf) * ex.kap + b else m - (ex.nf + 2); (if i / s < n1 then i / s else i / s + ex.nf, i % s)
def ncoin (ex : Extra) (s n : Nat) : Nat := (n + 2 * ex.kap) / s + 1 + ex.nf
/-- weights of the places, and the constant -/
def system (jobs : Array Job) (ex : Extra) (N ht : Nat) (p : Pk) : Array F × F :=
  let E := eqs jobs ht; let n := E.length; let s := p.f.s; let cs := (X.many (ncoin ex s n) p.f.rnd p.x).1.map (p.f.tpow · s)
  let t := fun m b => let k := slot ex s n m b; cs[k.1]![k.2]!
  let T := (Array.range (ex.nf + 2)).map fun m => Map.build ((Array.range (len ex m)).map (t m))
  (ents jobs ex E).foldl (fun a e => put a (e.1, if e.2.1 < ex.nf + 2 then T[e.2.1]! e.2.2 else t e.2.1 0)) (.replicate (3200 * N) 0, 0)
/-- unit digits of degree e, arities a + 1: weights of the units, the claim -/
def digits (f : GF) (e : Nat) : List Nat → Val → M (Array F × Val)
  | [], v => pure (#[1], v)
  | a :: ua, v => do
    let g ← post (e * a) f.s; let r := (← coins "unit" f (e * a) 1)[0]!; let l := (Lg.pts f (e * a + 1)).ev f r
    let o ← digits f e ua ((e * a).fold (fun t _ v => v.add f g t (if t < a then l[t + 1]! + l[0]! else l[t + 1]!)) (v.scale f l[0]!))
    let l := (Lg.pts f (a + 1)).ev f r; return (tab (o.1.size * (a + 1)) fun i => f.mul l[i % (a + 1)]! (rd o.1 (i / (a + 1))), o.2)
def plus (v : Val) (c : F) : Val := { v with c := v.c + c }
/-- weights of the units and of the halves, the claim -/
abbrev Sg := Array F × Array (Array F) × Val
def layer (f : GF) (B : Sh) (p : LP) (ua : List Nat) (d : Nat) (s : Sg) : M Sg := do
  let a ← frobenius "frob" f (p.v "fa") (plus s.2.2 (kst f B d (· % 2 = 0) s.1 s.2.1)); let b ← digits f 3 ua a.2.1
  let z := sum B.nu fun u => f.mul (rd b.1 u) (rd s.1 u); need (f.mul (f.inv z) z = 1) "zero challenge"
  let c ← prods f (p.v "pa" (d - 1)) (p.i "tail" 5) (B.nsy d) (b.2.scale f (f.inv z)); let ph := Map.build a.1
  let I := (Array.range B.nu).map fun u => (f.tpow (rd s.1 u) f.s).map ph
  let E : Ly := ⟨.build (f.tabm (f.inv z) (tab f.s fun a => sum B.nu fun u => f.mul (rd b.1 u) I[u]![a]!)), c.1, c.2.1⟩
  let S := pmap (2 * (B.mm * B.C)) (c := 48) fun h => pull f B E d h (s.2.1.getD h #[])
  return (b.1, S, plus c.2.2 (kst f B d (fun h => h % 2 ≠ 0 ∧ d % 2 ≠ 0) b.1 S))
def layers (f : GF) (B : Sh) (p : LP) (ua : List Nat) : Nat → Sg → M Sg
  | 0, s => pure s
  | d + 1, s => do layers f B p ua d (← layer f B p ua (d + 1) s)
def last (B : Sh) (jobs : Array Job) (f K : GF) (w A : Array F) (s : Sg) : Mid :=
  let r := pmap (B.mm * B.C) fun k => let u := s.2.1.getD (2 * k) #[]; let q := s.2.1.getD (2 * k + 1) #[]
    if k % B.C < B.ht then let x := top f B w A (k / B.C) 0; let y := top f B w A (k / B.C) 1600
      tab 1600 fun j => if j < 1280 then rd u j + rd x j else rd q (j - 1280) + rd y (j - 1280)
    else tab 1600 fun j => rd u j + rd q j
  let tg := jobs.flatMap fun j => (Array.range j.nb).map fun b => j.tg + (b <<< 40).toUInt64
  { v := plus s.2.2 (sum (B.ht * B.mm) fun c => B.us c fun u => f.mul (rd s.1 u) (lsum tg[c * B.nu + u]! (s.2.1.getD (2 * (c * B.C)) #[]) 1280))
    sym := fun ph _ => (syms f K B s.1 r ph, 0) }
def go (B : Sh) (ua : List Nat) (jobs : Array Job) (ex : Extra) (f K : GF) : M Mid := do
  let p ← lp; let x := X.many (if ua = [] then 0 else B.nu) f.rnd (← chalF "tau" f.s (min B.nu 2)); let y := X.skip (4 * (B.mm * B.C)) x.2
  let A := system jobs ex B.N B.ht ⟨f, y.2⟩; let a ← digits f 2 ua ⟨A.2, #[]⟩
  let z := fun k => let t := y.2.group (y.1 + 4 * k) 1; tab 20 fun u => f.coin (u128 t (16 * u))
  let s ← layers f B p ua B.J (a.1, pmap (2 * (B.mm * B.C)) (tops f B a.1 A.1 (sum B.nu fun u => f.mul (rd a.1 u) (x.1.getD u 1)) z), a.2)
  return last B jobs f K a.1 A.1 s
/-- ht = 2: the system's digits ride on the first layer's -/
def go2 (B : Sh) (ua : List Nat) (jobs : Array Job) (ex : Extra) (f K : GF) : M Mid := do
  let p ← lp; let x := X.many (if ua = [] then 0 else B.nu) f.rnd (← chalF "tau" f.s (min B.nu 2)); let y := X.skip (4 * (B.mm * B.C)) x.2
  let A := system jobs ex B.N B.ht ⟨f, y.2⟩; let u := tab B.nu (x.1.getD · 1)
  let z := fun k => let t := y.2.group (y.1 + 4 * k) 1; tab 20 fun u => f.coin (u128 t (16 * u))
  let a ← layer f B p ua B.J (u, pmap (2 * (B.mm * B.C)) (tops f B u A.1 1 z), ⟨A.2, #[]⟩)
  return last B jobs f K (f.tabm (f.inv (sum B.nu fun i => f.mul (rd a.1 i) (rd u i))) a.1) A.1 (← layers f B p ua (B.J - 1) a)
def gsz : List Nat → Nat
  | [] => 1
  | a :: l => gsz l * (a + 1)
/-- product rounds and tail of layer d -/
def ps (B : Sh) (p : LP) (d : Nat) := steps (p.v "pa" (d - 1)) (p.i "tail" 5) 64 0 (B.nsy d)
def tl (B : Sh) (p : LP) (d : Nat) := (ps B p d).foldl (fun _ s => s.2) (B.nsy d)
def uas (p : LP) : List Nat := if p.v "ua" = [1] then [] else (p.v "ua").map (· - 1)
def shape (p : LP) (jobs : Array Job) : Sh := let sch := (p.v "sch").toArray; let C := sch.size / 2; let nu := gsz (uas p); let up := p.i "up"
  let N := (jobs.map (·.nb)).sum; let mm := (N + nu - 1) / nu; let bw := (Array.range C).map (sch[2 * ·]!); let fw := (Array.range C).map (sch[2 * · + 1]!)
  ⟨N, C, (fw ++ bw.map (2 * ·)).foldl max 0, nu, up, mm, min (p.i "m31") mm, p.i "s" / 8, p.i "L" * p.i "D" / up, min (p.i "ht") 1, bw, fw,
    (Array.range C).map fun i => (sch.extract 0 (2 * i + 1)).sum - min (p.i "ht") 1, (Array.range (nu / up)).map fun h => 200 * C * if (mm - 1) * nu + h * up < N then mm else mm - 1⟩
/-- the range tests, and what the proofs read of the shape -/
def Good (p : LP) (last : Bool) (jobs : Array Job) (ex : Extra) (B : Sh) : Prop := let fa := steps (p.v "fa") 1 64 0 (p.i "s")
  ((p.v "sch").length = 2 * B.C ∧ B.J ≤ 9 ∧ p.v "ua" ≠ [] ∧ ((p.v "ua").scanl (· * ·) 1).contains B.up ∧
    (B.ht ≠ 0 → p.i "ht" ≤ 2 ∧ B.bw[0]! = 1 ∧ jobs.all fun j => !j.sp ∧ j.fz = 0) ∧ jobs.all fun j => (j.ob = 0 ∨ j.ob = 256) ∧ j.nb ≤ 255 ∧ j.par.all fun y => 8 * j.off + 256 ≤ jobs[y]!.bits) ∧
  (ex.L ≤ 32 ∧ ncoin ex (p.i "s") (eqs jobs B.ht).length ≤ 999999 ∧ B.mm * B.C ≤ 8000 ∧ B.nu ≤ 256 ∧ 97 ≤ p.i "s" ∧ 8 ≤ B.pl) ∧
  ((last → B.ht = 0) ∧ B.cr[0]! + B.ht = B.bw[0]! ∧ (∀ i < B.C, (i + 1 < B.C → B.cr[i + 1]! = B.cr[i]! + B.fw[i]! + B.bw[i + 1]!) ∧ B.fw[i]! ≤ B.J ∧ 2 * B.bw[i]! ≤ B.J) ∧
    0 < B.C ∧ B.cr[B.C - 1]! + B.fw[B.C - 1]! + B.ht = 24) ∧ (∀ a ∈ uas p, 1 ≤ a ∧ a ≤ 15) ∧ (uas p ≠ [] → 2 ≤ B.nu) ∧ B.nu / B.up * B.up = B.nu ∧
  (∀ h < B.so.size, B.so[h]! ≤ B.mm * B.C * 200) ∧ (∀ e ≤ B.J, tl B p e ≤ 9999 ∧ 0 ∉ p.v "pa" (e - 1) ++ p.v "fa") ∧ B.N ≤ B.mm * B.nu ∧ fa.foldl (fun _ s => s.2) (p.i "s") = 1 ∧ ∀ s ∈ fa, s.1 ≤ 9999
instance {p l j e B} : Decidable (Good p l j e B) := by unfold Good; infer_instance
def circ (p : LP) (jobs : Array Job) (ex : Extra) (B : Sh) : Circ := ⟨B.sb (B.nu / B.up) * (p.i "L" * p.i "D"), B.J, false,
  (if B.ht ≠ 0 ∧ p.i "ht" = 2 then go2 else go) B (uas p) jobs ex⟩
/-- the layer in hand (after enter) on these jobs; 24 rounds -/
def make (jobs : Array Job) (ex : Extra) : M Circ := do
  let p ← lp; let t ← term; let B := shape p jobs; need (Good p t jobs ex B) "bad Keccak layer"; return circ p jobs ex B
end TerminalVerifier.KeccakLayerWeights
