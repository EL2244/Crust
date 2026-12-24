import Validator.ValidatorParts.Load
/-! The files as bytes; V tests pid, hm, f0, bd, ty, aty, fd on the log. -/
namespace ByteValidator
open CodeLoaders
def toS (b : ByteArray) : Str := b.data.toList.map (·.toFin)
/-- tabs; (full, pair) by step; what is hashed and not read: digests of the head programs and of the approval's own, the entries. -/
structure Raw where
  tabs : ByteArray
  progs : List (ByteArray × ByteArray)
  (heads apd ent : Str)
/-- All that fd binds; ty holds both steps. -/
structure Kit0 where
  raw : Raw
  (pid hm bd ty aty : Str)
/-- Where a program's counts say that it ends. -/
def pend (s : Str) : List Nat → Nat → Nat
  | [], o => o
  | z :: l, o => pend s l (o + 8 + z * val (sl s o 8))
def Whole (b : ByteArray) : Prop := b.size < 2 ^ 32 ∧ pend (toS b) sizes 24 = b.size
instance (b) : Decidable (Whole b) := by unfold Whole; infer_instance
namespace Kit0
variable (k : Kit0)
def ns : Nat := k.raw.progs.length
def Ok : Prop := (0 < k.ns ∧ k.ns ≤ 2 ∧ k.raw.tabs.size < 2 ^ 32) ∧ [k.pid, k.hm, k.bd, k.ty, k.aty, k.raw.heads, k.raw.apd, k.raw.ent].map (·.length) =
  [31, 144, 32, 64, 32, 512 * k.ns, 32, 21840] ∧ ∀ z ∈ k.raw.progs, Whole z.1 ∧ Whole z.2
instance : Decidable k.Ok := by unfold Ok; infer_instance
/-- f0, given the trees t of tabs and u of the programs. -/
def f0Of (t : Tm) (u : List Tm) : Tm := .tree 8 (.raw k.pid :: .raw ([0, 133, 5, 2, 1, 0].flatMap (le 4) ++ (le 4 k.raw.tabs.size ++ le 4 (22160 + 576 * k.ns))) ::
  t :: (Tm.chunks 6 k.hm ++ (Tm.chunks (16 * k.ns) k.raw.heads ++ (u ++ .raw k.raw.apd :: Tm.chunks 683 k.raw.ent))))
def ps : List ByteArray := k.raw.progs.flatMap fun z => [z.1, z.2]
def f0T : Tm := k.f0Of (.bytes 23 (toS k.raw.tabs)) (k.ps.map fun b => .bytes 7 (toS b))
def fdOf (f : Tm) : Tm := .call 24 0 0 0 f (.bytes 40 (k.bd ++ (k.ty ++ k.aty))) .nil
/-- f0T, one file at a time. -/
def f0 (g : Log) : Option Str := ((Tm.bytes 23 (toS k.raw.tabs)).eval g).bind fun t =>
  (k.ps.mapM fun b => (Tm.bytes 7 (toS b)).eval g).bind fun u => (k.f0Of (.raw t) (u.map .raw)).eval g
def its : Array ByteArray := items k.raw.tabs (65 * k.ns + 2)
/-- The bytes of the tables of step s. -/
def tabB (s : Nat) : ByteArray := k.its.getD s .empty
def lib : Lib := let it := k.its
  let st := fun s => let z := k.raw.progs.getD s (.empty, .empty); let f := pfile z.1; let fo := (f.recl + 63) / 64 * 4
    (progOf (pfile z.2) f.W.size fo it (k.ns + 2 + 64 * s + 16), progOf f f.W.size fo it (k.ns + 2 + 64 * s))
  let a := st 0; let b := if k.ns = 2 then st 1 else a
  ⟨k.ns = 2, a.1, a.2, b.1, b.2, apTab (it.getD k.ns .empty) k.hm⟩
def files (rules : Rules) (fd : Str) : Files Lib := let a := tables (k.tabB 0)
  ⟨rules, fd, k.aty, a, if k.ns = 2 then tables (k.tabB 1) else a, k.lib⟩
end Kit0
/-- The string that names a net: its hashes, its tags with their numbers, its parameters. -/
def pidS (E lag life delay : Nat) : Str := let S := fun s : String => 83 :: (le 4 s.length ++ ascii s); let N := fun x => 73 :: le 16 x
  let z := fun i j => 31 * 2 ^ 11 + 2 ^ 8 * i + j
  S "net toy" ++ S "TurboSHAKE256 1F; G one-block BLAKE2b-512" ++ 76 :: le 4 32 ++
  [("B", 13), ("D", 14), ("ak", 3), ("bn", z 0 4), ("ch", 18), ("cm", 7), ("dm", 11), ("en", 17), ("fe", 15), ("fl", 24), ("fm", z 0 0), ("fn", 25),
    ("hc", z 1 0), ("k1", 8), ("k2", 9), ("kd", 2), ("nd", 23), ("nf", 10), ("nk", 4), ("nm", 12), ("ow", 6), ("pd", 19), ("pk", 5), ("pn", z 0 2),
    ("po", z 0 1), ("pp", z 0 3), ("st", 22), ("tq", z 2 0), ("tx", 16), ("vk", 1), ("w1", 20), ("w2", 21)].flatMap
    (fun t => 76 :: le 4 2 ++ S t.1 ++ N (t.2 * if t.2 < 32 then 2 ^ 51 else 2 ^ 40)) ++
  N 62 ++ N 15 ++ S "logged" ++ [1, E, lag, life, delay].flatMap N
/-- The hashed entries are those that V runs. -/
def entOk (s : Str) : Bool := xents.zipIdx.all fun z => let u := s.drop (208 * z.2); let w := fun i => val (sl u (4 * i) 4); let l := z.1.ins ++ [z.1.top]
  [0, 1, 2, 3].map w == [z.1.J, z.1.P, z.1.g, l.length] && l.zipIdx.all fun (y, i) => [4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16].map (w <| 16 * i + ·) ==
    [y.w, y.nco, y.t, y.gq, y.gf, y.np, y.t3, y.lk, y.lm, y.H, y.gz, y.gg]
/-- The extension of the first record. -/
def extS (c : Cfg) (first : Bool) : Str :=
  if first then if c.cap < 2 ^ 64 then le 8 c.cap ++ le 8 c.dear ++ le 8 c.flow ++ le 4 c.notice else [] else []
/-- All subsidy on file below height h, branch by branch (starts rise). -/
def issue (h : Nat) : List Br → Nat
  | a :: b :: l => a.sub * (min b.t0 h - a.t0) + issue h (b :: l)
  | [a] => a.sub * (h - a.t0)
  | [] => 0
def capsOk (c : Cfg) : Bool := let z := c.b0 :: c.brs
  (if c.cap < 2 ^ 64 then decide (c.flow < 2 ^ 64 ∧ c.notice < 2 ^ 32) else
    decide ((c.cap = 2 ^ 128 ∧ c.flow = 2 ^ 128 ∧ c.notice = 0) ∧ c.dear = 16 * c.b0.price)) &&
  issue (min c.stop (2 ^ 32)) z ≤ c.cap
instance (c : Cfg) : Decidable c.Sane := by unfold Cfg.Sane; infer_instance
/-- A branch: its kit, fd, steps, rules. -/
structure Br0 where
  k : Kit0
  fd : Str
  (Ks rules : List Nat)
structure Raws where
  b0 : Br0
  bs : List Br0
  whole : Bool
variable (c : Cfg) (g : Log)
namespace Br0
variable (b : Br0)
def files : Files Lib := b.k.files ⟨b.rules.toArray⟩ b.fd
def steps : List (Nat × Str) := b.Ks.zipIdx.map fun s => (s.1, sl b.k.ty (32 * s.2) 32)
def tyS (K : Nat) : Str := zf 32 c.pid ++ b.k.bd ++ le 4 2 ++ (le 4 K ++ (le 4 c.E ++ (le 4 c.lag ++ le 4 c.life)))
def atS : Str := [71, 64, 4, 37, 5, 26, 4, 60, 0, 0, 0].flatMap (le 4) ++ zf 32 c.pid ++ (b.k.hm ++ b.k.bd)
/-- The calls that give ty of step s.2. -/
def tyOf (s : Nat × Nat) : Option (List Pt) := (dig g 1 (role "pm") (toS (b.k.tabB s.2))).bind fun y => (dig g 1 (role "id") (b.tyS c s.1 ++ y.1)).bind fun u =>
  if u.1 = sl b.k.ty (32 * s.2) 32 then some (u.2 ++ y.2) else none
/-- The set-up of the branch z after the one named pb, with extension x; the calls of aty, then of ty by step. -/
def check (pb x : Str) (z : Br) : Option (List (List Pt)) := let k := b.k
  if (k.Ok ∧ b.Ks.length = k.ns ∧ k.pid = c.pid) ∧ entOk k.raw.ent ∧ k.bd = z.bd ∧ k.ty.drop (32 * k.ns) = zero (64 - 32 * k.ns) ∧ b.rules.length = 38 ∧
    [0, 1, 2, 3, 6, 8, 5].map (b.rules.getD · 0) = [c.E, c.lag, c.life, c.delay, z.rs, z.sub, z.price] ∧ b.Ks.getLast? = some z.K then
  (k.f0 g).bind fun f0 => ((k.fdOf (.raw f0)).eval g).bind fun fd => (gb g 3 (role "hm") (zf 32 c.pid)).bind fun p => (g p.1).bind fun a =>
  (dig g 1 (role "br") (zf 32 c.pid ++ pb ++ le 4 z.t0 ++ le 1 1 ++ le 1 k.ns ++ b.Ks.flatMap (le 2) ++ b.rules.flatMap (le 8) ++ f0 ++ zero 32 ++ x)).bind
  fun bd => (dig g 1 (role "ty a") (b.atS c)).bind fun aty =>
  if fd = b.fd ∧ a.out 144 0 = k.hm ∧ bd.1 = k.bd ∧ aty.1 = k.aty then (b.Ks.zipIdx.mapM (b.tyOf c g)).map (aty.2 :: ·) else none else none
end Br0
namespace Raws
variable (f : Raws)
def load : Nets Lib := ⟨⟨(f.b0 :: f.bs).map (·.steps)⟩, f.b0.files, f.bs.map (·.files)⟩
/-- Ranges of the records; no number is cut where it is hashed. -/
def sane : Bool := let z := c.b0 :: c.brs
  decide (c.b0.t0 = 0 ∧ (z.map (·.t0)).Pairwise (· < ·) ∧ 0 < c.lag ∧ c.life ≤ 2 ^ 15) && z.all (·.t0 < 2 ^ 32) && (f.b0 :: f.bs).all fun b =>
    let R := (b.rules.getD · 0); decide (b.Ks.Pairwise (· < ·) ∧ R 6 ≤ 16 ∧ R 7 ≤ 2 ^ 14 ∧ R 9 ≤ 2 ^ 28 ∧ R 15 ≤ 2 ^ 13 ∧ R 4 ≤ 2 ^ 15 ∧ R 19 ≤ 2 ^ 12) && b.Ks.all (· < 1023) &&
      b.rules.all (· < 2 ^ 64) && [5, 6, 25, 29, 30, 33].all (0 < R ·)
/-- No extra file, no name twice; the ranges V tests; caps; every branch admits 32 actions and 2^16 bytes. -/
def roomy : Bool := let nf := f.load; ((f.whole ∧ ((c.b0 :: c.brs).map (·.bd)).Nodup) ∧ c.Sane ∧ capsOk c) &&
  (c.b0 :: c.brs).all fun b => (limL c nf 172000 b).any fun e => 32 ≤ e.n ∧ 2 ^ 16 ≤ e.bytes ∧ e.price = b.price ∧ e.K = b.K
def check : Option (List (List (List Pt))) := let z := c.b0 :: c.brs
  (dig g 1 (role "c.pid") (pidS c.E c.lag c.life c.delay) 31).bind fun p => if c.E < 2 ^ 32 ∧ p.1 = c.pid ∧ f.bs.length = c.brs.length ∧ f.sane c ∧ f.roomy c then
  (f.b0 :: f.bs).zipIdx.mapM fun b => let y := z.getD b.2 c.b0
    b.1.check c g ((zero 32 :: z.map (·.bd)).getD b.2 []) (extS c (b.2 = 0)) y else none
end Raws
/-- The calls of ty (of aty, if s = 0) join the calls that each round derives from. -/
def Octet.wider (D : List (List (List Pt))) (o : Octet) (s : Nat) (ctx : Str) : Octet :=
  {o with deps := o.deps.map (· ++ (D.getD (val (o.ctx.take 2)) []).getD s []), ctx := ctx}
def Report.wider (D : List (List (List Pt))) (R : Report) : Report :=
  ⟨R.seals, R.octets.map fun o => o.wider D (val ((o.ctx.drop 2).take 1) + 1) o.ctx, R.apps.map (·.wider D 0 [])⟩
/-- The validator on bytes. -/
def theU : Validator := {theV with
  Files := Raws
  run := fun c f r g bs => (f.check c g).bind fun D => (theV.run c f.load r g bs).map (·.wider D)
  keep := fun f => theV.keep f.load}
end ByteValidator
