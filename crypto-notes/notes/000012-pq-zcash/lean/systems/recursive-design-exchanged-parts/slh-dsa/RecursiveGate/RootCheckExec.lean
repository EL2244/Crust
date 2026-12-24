import RecursiveGate.NarrowVerifierText
import RecursiveGate.RegistryKey
import Region.RegionTableWeights
import RecursiveGate.KeyedBlake3Xof
import RecursiveVerifier.NativeCheck
/-! The root check, executable: the verifier's text over an oracle h on whole messages, both claims, the decider; Check on wire bytes. fill is advice. -/
namespace RecursiveGate.RootCheck
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider LedgerRules.BackendDecider LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits hiding E R
open CompiledCircuits.FrameRows (xr)
/-- key, message, output block -/
abbrev Orc := Dg → List K → Nat → Dg × Dg
/-- names key and message; the log entry is the place of the names -/
def pin (a : List Tm) : M (List Tm) := do
  need (a.length < 4096); let v ← fresh a.length fun v => a.zipIdx.map fun x => .d (v + x.2) x.1; let y := R a.length fun i => FrameRows.v (v + i); eqs y a; log (a.length + 4096 * v) ⟨.xor, []⟩; pure y
def ask (y : List Tm) (j n : Nat) : M (List Tm) := do let t := hint 20 n (c64 j :: y); let o ← vars false t; eqs o t; pure o
def kh (k : D Tm) (m : List Tm) : M (D Tm × List Tm) := do let y ← pin (k.l ++ m); let o ← ask y 0 4; pure (q4 o 0, y)
def lf (k : D Tm) (m : List Tm) : M (D Tm) := do let y ← kh k m; pure y.1
def sw (b x y : Tm) : Tm := xr x (ap .gate [xr x y, b])
/-- the digest and a fresh sibling, in the order of the bit -/
def pr (u : D Tm) (b : Tm) : M (List Tm) := do let s ← news 4; pure ((zip (sw b) u (q4 s 0)).l ++ (zip (sw b) (q4 s 0) u).l)
/-- kk: the class keys of trees (0) and steps (1) -/
def nat (kk : Nat → Nat → Dg) : Hp := ⟨List Tm, List Tm, [], [], fun _ => pure (fun i => mapD cs (kk 0 i), fun i => mapD cs (kk 1 i)), kh, fun y j hi => ask y j (if hi then 8 else 4), lf,
  fun k u b => do let p ← pr u b; lf k p, fun _ _ _ c u b => do let p ← pr u b; pure (c ++ p), fun k _ c => lf k c⟩
/-- verL with the history of the run -/
def verH (P : Hp) (s : RecursiveVerifier.NodeText.Sp) (L : List (Bool × Bool)) (ky : D Tm) (xs : List Tm) : M (Vo × List (List Tm × D Tm × P.Hd)) := do
  let y ← WideChildren.ver (layer P L xs) s ky xs; need (Tw.n y.2.2.2 = L.length); pure (⟨Tw.st y.2.2.2, y.1.v1, y.2.2.1, y.1.al, g y.1.sel 1, y.1.s6, [y.1.z], y.1.xz, y.1.rl, y.2.1, y.1.s, y.1.cf, []⟩, Tw.hs y.2.2.2)
/-- variables: id, rank, key, digest -/
def xs : List Tm := cs 1 :: (FrameRows.v4 6).l ++ [FrameRows.v 0, FrameRows.v 1, cs 0]
/-- the proof keys: a key derived on (domain, rank, registry key), xor the class -/
def keys (key : Dg) (dm rank : Nat) : Array Dg := let y := dk "pq shielded test proof keys" (#[(2 ^ 54 + 2 ^ 40 + dm * 2 ^ 32 + rank * 2 ^ 12).toUInt64] ++ ws4 (decW key)) 8
  (Array.range 2048).map fun i => encW (cls (of4 y (4 * (i % 2))) (i / 2))
def kf2 (kk : Array Dg) (q i : Nat) : Dg := kk.getD (2 * i + q) (dg [] 0)
/-- claims and segments of a verifier's text; its terms -/
abbrev Pr := (Vo × List (List Tm × D Tm × List Tm)) × S
def text (kk : Nat → Nat → Dg) (s : RecursiveVerifier.NodeText.Sp) : Pr := (verH (nat kk) s (stp s.sg) (FrameRows.v4 2) xs).run {}
def prep (key : Dg) (rank : Nat) (s : RecursiveVerifier.NodeText.Sp) : Pr := text (kf2 (keys key s.dm rank)) s
variable (h : Orc) (k b : ByteArray)
def ora (x : List K) : List K := let y := h (dg x 1) ((x.drop 5).take 2048) (x.getD 0 0).toNat; y.1.l ++ y.2.l
def v1F (u a : F) (t w s : Fs) : F := valK k (LedgerRules.BackendDecider.bits (lagv u) (eqF (t.extract 0 8))) s (eqF w) #[a, a * a, 1, 0, 0, 0]
def noC : Cf := fun _ _ x _ _ => (x, x)
def hints (q : Nat) (x : List K) : List K := if q = 20 then ora h x else
  let a := f3 x (x.length / 3)
  let y : F := match q with
    | 1 => a[0]! * inv a[1]!
    | 3 => let w := a[0]! * a[1]!; let (z, y) := (a[2]!, a[3]!); let d := (inv (kf (km z.b y.c ^^^ km z.c y.b))).a; let e1 := km d (km w.b y.c ^^^ km w.c y.b); let e2 := km d (km z.b w.c ^^^ km z.c w.b); ⟨(w + z * kf e1 + y * kf e2).a, e1, e2⟩
    | 4 => v1F k a[0]! a[1]! (a.extract 4 12) (a.extract 12 20) (a.extract 20)
    | _ => let n := (a.size - 38) / 2; v2F b (a.extract (2 * n + 6)) (.replicate 6 0 ++ a.extract 0 n) (a.extract n (2 * n + 6))
  [y.a.toBitVec, y.b.toBitVec, y.c.toBitVec]
/-- values of the variables, and the number of proof words read -/
def fill (X : Nat → List K → List K) (m : List K) (pf : Array K) (y : S) : Array K × Nat := Id.run do
  let mut σ := Array.replicate y.nv (0 : K); let mut i := 0; let mut l := []
  for e in y.ev do match e with
    | .p v => σ := σ.set! v (pf.getD i 0); i := i + 1
    | .d v (.out j t) => if j = 0 then l := t.ev (env noC m σ X)
                         σ := σ.set! v (l.getD j 0)
    | .d v t => let u := t.v (env noC m σ X); σ := σ.set! v u
    | _ => pure ()
  return (σ, i)
/-- a verifier: text, block bits of its shape, advice, the true value of the claim on the block matrices -/
structure Vr where
  y : Pr
  n : Nat
  X : Orc → ByteArray → Nat → List K → List K
  v1 : Env → F
def narrow (y : Pr) (n : Nat) : Vr := ⟨y, n, (hints · k), fun r => let f := y.1.1; v1F k (fE r (g f.gp 0)) (fE r f.al) (fs r f.xz) (fs r f.rl) (fs r f.s)⟩
variable (y : Vr) (m : List K) (pf : Array K)
def ρ : Env := env noC m (fill (y.X h b) m pf y.y.2).1 fun _ => ora h
/-- b = the file of the id, m = id, rank, key, digest, pf = the proof's words: all words are read, all terms vanish, both claims are true -/
def verify : Bool := let σ := fill (y.X h b) m pf y.y.2; let r := env noC m σ.1 fun _ => ora h; let f := y.y.1.1
  σ.2 = pf.size && y.y.2.z.all (·.v r = 0) && (f.xz.length = y.n + 8 ∧ f.rw.length = y.n + 8) && fE r f.v1 = y.v1 r && fE r f.v2 = v2F b (fs r f.cf) (fs r f.xz) (fs r f.rw)
def msg (r : Env) (o : Nat) : List K := R (o % 4096) fun i => r.v (o / 4096 + i)
/-- key and message of each call -/
def asks (r : Env) : List (List K) := y.y.2.c.map fun u => msg r u.1
/-- the run: words of each segment, key and message of its last step -/
def run (r : Env) : List (List K × List K) := y.y.1.2.map fun u => (u.1.map (·.v r), u.2.2.map (·.v r))
/-- words of the bytes -/
def wrd (e : List UInt8) : Array K := let b : ByteArray := ⟨e.toArray⟩; (Array.range (b.size / 8)).map fun i => (wu b i).toBitVec
variable (C : Nat → ByteArray) (key : Dg) (nb ib id rank : Nat) (d : Dg) (e : List UInt8)
def np : Nat := nb + 2 + nb + 8 + (5 + ib)
def stm : List K := .ofNat 64 id :: .ofNat 64 rank :: key.l ++ d.l
/-- elements of the accumulator: point, value, the region's value -/
def nA : Nat := np nb ib + 1 + (qOf C ib).isSome.toNat
def acc : List K := ((wrd e).extract 0 (3 * nA C nb ib)).toList
/-- proof and accumulator of the bytes e (accumulator, then proof) under the header digest d -/
def vf : Bool := let w := wrd e; let n := 3 * nA C nb ib; let a := acc C nb ib e
  e.length % 8 = 0 && n ≤ w.size && verify h (C id) y (stm key id rank d) (w.extract n) && (decF k C (nb + 2) nb ib (f3 a (np nb ib + 1)) && (qOf C ib).all fun q => let A := f3 a (np nb ib + 2); RegionReader.n2 q ≤ np nb ib ∧ RegionReader.valZ q A = A[np nb ib + 1]!)
def vρ : Env := ρ h (C id) y (stm key id rank d) ((wrd e).extract (3 * nA C nb ib))
/-- u32 count, then that many words, for each bundle; a count 0 is refused -/
def bundles : Nat → List UInt8 → Option (List (List W4))
  | _, [] => some []
  | f + 1, a :: b :: c :: d :: r => let n := a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)); let y : ByteArray := ⟨(r.take (32 * n)).toArray⟩
    if 0 < n ∧ y.size = 32 * n then (bundles f (r.drop (32 * n))).map (R n (fun i => w4 y y.size (32 * i)) :: ·) else none
  | _, _ => none
/-- the statement on the wire: anchor, bundles -/
def parse (s : List UInt8) : Option (W4 × List (List W4)) := let y : ByteArray := ⟨(s.take 32).toArray⟩; if y.size = 32 then (bundles s.length (s.drop 32)).map (w4 y 32 0, ·) else none
variable (o : LedgerRules.Ops W4) (g : Rgy) (one many : Nat) (Vf : Nat → Nat → Dg → List UInt8 → Bool) (blk : Bool) (a : W4) (ws : List (List W4))
def idH : Nat := if blk then g.top else if ws.length = 1 then one else many
/-- the header: id, rank, key, root, accumulator -/
def head : List K := .ofNat 64 (idH g one many blk ws) :: (R g.n (LedgerRules.RecursiveRows.hdr o g blk a ws e)).tail
/-- the pool and block forms of the check on open words; one, many = the ids of a lone bundle and of a list -/
def checkW : Bool := form o g blk a ws e && Vf (idH g one many blk ws) (g.rk + 1 + blk.toNat) (h g.ka (head e o g one many blk a ws) 0).1 e
/-- CHECK on the bytes of statement and object -/
def check (s : List UInt8) : Bool := (parse s).any fun x => checkW h e o g one many Vf blk x.1 x.2
end RecursiveGate.RootCheck
