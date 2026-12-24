import Validator.ValidatorParts.Slh
import Std.Data.HashMap
/-! Tests that only refuse more: headers, canonical bytes, floor, clear side, coinbase, caps, time. The supply bound does not use them. -/
namespace ByteValidator
/-- The rules of the record, in its order; 13, 16 to 18 and 31 to 33 serve merge nodes, which blocks before the switch to merging do not hold. -/
structure Rules where
  r : Array Nat
structure MS where
  hh : Str
  pool : Int
  coins : Std.ExtHashMap Str (Nat × Nat × Str)
def MS.init : MS := ⟨zero 32, 0, ∅⟩
/-- The cap on bytes: r[9], plus 32 for the block just before the stop. -/
def Rules.cap (ru : Rules) (c : Cfg) (t : Nat) : Nat := ru.r[9]! + if t + 1 = c.stop then 32 else 0
def hc (i : Nat) (x : Str) : Str := (H (frame 31 (2 ^ 48 + 2 ^ 40 * i + x.length) x)).take 32
def tq (i : Nat) (x : Str) : Str := (H (frame 31 (2 * 2 ^ 48 + 2 ^ 40 * i + x.length) x)).take 32
def sub (s : Str) (o n : Nat) : Str := (s.drop o).take n
def need (p : Bool) (e : String) : Except String Unit := if p then pure () else throw e
/-- A coin: 8 bytes of value, 12 of dv, 32 of aw. Routes: 0 none, 1 ring, 2 signed. -/
def coinOf (x : Str) : Except String (Nat × Str) := do
  let v := val (x.take 8)
  need (0 < v ∧ v < 2 ^ 51) "tr.v"
  return (v, x.drop 20)
def piece (f : Form) : Str := le 9 f.w ++ (if f.w / 2 ^ 66 % 4 = 3 then le 2 f.x else []) ++ (if f.vbal = 0 then [] else le 7 (f.vbal % 2 ^ 56).toNat) ++
  (if f.ex = 0 then [] else le 4 f.ex) ++ (if f.tl = 0 then [] else lebE 5 f.tl) ++ f.pl.flatMap (lebE 5)
def cd (a b : Nat) : Nat := (a + b - 1) / b
def more (c : Cfg) (net : Net) (ru : Rules) (g : Log) (s s' : LS) (m : MS) (b : Str) (k : Blk) : Except String MS := do
  let R := fun i => ru.r[i]!
  let t := s.len; let era := c.era t; let y := t + 1; let br := c.br t; let col := fun i => k.cols.getD i []
  need (b.length ≤ ru.cap c t) "bytes"
  need (val (b.take 4) = y ∧ sub b 4 32 = m.hh) "parent"
  need (b.drop 196 = k.cols.flatMap (fun x => lebE 5 x.length ++ x) ∧ k.cols.all (·.length < 2 ^ 28)) "parse"
  need (hc 12 (k.cols.zipIdx.flatMap fun z => hc z.2 z.1) = sub b 164 32) "col"
  let nc := ((leb 0 5).run' [col 0]).getD 0; let nm := k.ms.length; let a := (lebE 5 nc).length; let cbb := sub (col 0) a (52 * nc)
  need (nc ≤ 1024 ∧ nm ≤ 1024 ∧ (col 0).length = a + 52 * nc + (lebE 5 nm).length + 83 * nm ∧ col 1 = k.ys.flatMap (piece ·.f)) "canon"
  let ms := (k.ms.map (·.v)).sum
  let mut pool := m.pool + ms; let mut fees := 0; let mut burn := 0; let mut us := 0; let mut grp := 0
  let mut coins := m.coins; let mut made : Std.HashSet Str := ∅
  for (z, x) in k.ys.zip k.xs do
    let f := z.f; let C := (f.n + 1) / 2; let lo := min C br.rs; let h := z.st.headD default; let ro := (x.tp.getD 0 0).1; let ni := z.ids.length
    need (f.w < 2 ^ 71 ∧ ¬ (f.w / 2 ^ 66 % 4 = 3 ∧ f.n < 5 ∧ x.R = lo) ∧ f.tl < 2 ^ 20 ∧ f.pl.all (· < 2 ^ 19)) "canon"
    need (f.l % 2 ^ 15 = f.w % 2 ^ 15) "life"
    need (lo ≤ x.R ∧ x.R ≤ C) "R"
    need (f.ex = 0 ∨ t ≤ f.ex) "exp"
    need (h.step < (net.steps.getD k.br []).length) "step"
    let outs ← (chunks 52 (x.tp.getD (2 + 38 * ni) 0).1 (x.tp.drop (3 + 38 * ni))).mapM coinOf
    if f.tl ≠ 0 then
      need (ni ≠ 0 ∨ outs ≠ []) "canon.tp"
      need ((ro = 0 ∨ ro = 1 ∨ ro = 2) ∧ (ro = 0 ↔ ni = 0) ∧ (R 20).testBit ro) "tr.route"
      need (f.tl = x.tp.length + x.ev.length + x.sig.length) "canon.ts"
    let floor := R 5 * ((piece f).length + f.tl + 32 * C + 62 * f.n + 32 * f.nf.length + x.stubs.length + f.pl.sum)
    need (floor ≤ f.fee) "floor"
    let kd := sub x.ev 100 64; let LS := if ro = 2 then tq 1 (1 :: x.ev.take 64) else []
    if ro = 1 then need (name (H (two 13 f.n (x.ev.take 32 ++ zero 8 ++ sub x.ev 32 4) (H (two 14 3 (sub x.ev 36 64) kd)))) = h.a) "tr.ring"
    let mut bal : Int := 0
    for (id, e) in z.ids.zip (chunks 64 ni (x.ev.drop (x.ev.length - 64 * ni))) do
      let some (v, ripe, aw) := coins[id]? | throw "tr.once"
      need (ripe ≤ t) "tr.ripe"
      need (aw = tq 2 (if ro = 1 then tq 0 (e.take 32 ++ c.pid ++ kd) ++ e.drop 32 else e.drop 32 ++ tq 4 (e.take 32 ++ LS))) "tr.aw"
      bal := bal - v; coins := coins.erase id
    if ro = 2 then
      need (f.ex ≠ 0) "tr.exp"
      need (RefusalTests.slh (x.ev.take 32) (ascii "pq clear") (h.m ++ LS) x.sig) "tr.sig"
    for (o, i) in outs.zipIdx do
      let id := h.m ++ le 2 i ++ le 4 (if ni = 0 then y else 0)
      need (!made.contains id && !coins.contains id) "tr.made"
      made := made.insert id; coins := coins.insert id (o.1, 0, o.2); bal := bal + o.1
    need (bal = f.vbal) "tr.bal"
    fees := fees + f.fee; burn := burn + floor; pool := pool - (f.vbal + f.fee); grp := grp + C
    us := us + R 21 * C + R 22 * x.R + (if ro = 2 then R 34 else 0) + R 35 * ni
  need (((s.ms ++ k.ms).filter (·.t + c.delay = t)).length + (k.ys.map (·.f.n)).sum < R 7) "room"
  need (grp ≤ R 10) "groups"
  need ((k.ys.isEmpty ∧ nm = 0) ∨ (t + c.delay < 2 ^ 25 ∧ c.era (t + c.delay) < 1023)) "end"
  let cb ← (chunks 52 nc cbb).mapM coinOf
  let tx := tq 3 cbb
  for (o, i) in cb.zipIdx do
    let id := tx ++ le 2 i ++ le 4 y
    need (!made.contains id && !coins.contains id) "tr.made"
    coins := coins.insert id (o.1, t + R 4, o.2)
  need (ms + (cb.map (·.1)).sum + burn + R 5 * R 19 * (nm + nc - 1) ≤ br.sub + fees) "cb"
  need (0 ≤ pool) "pool"
  let some an := s'.anc.head? | throw "state"
  let some F := s'.files[min (c.ix (t + 1)) 1023]? | throw "state"
  need (sub b 36 64 = an.1) "rt"; need (sub b 100 32 = F.nr.1) "nr"; need (some (sub b 132 32) = (zid g (t + 1) an.2 F.fw).map (if t + 1 = c.stop then zero 32 else ·)) "zid"
  if !k.ys.isEmpty then
    need (k.lists.length ≤ R 11) "seals"
    let mut slow := 0
    for (l, _) in k.lists do
      need (l ≠ [] ∧ l.length ≤ R 15 ∧ l.length < 2 ^ 14) "items"
      let ty := fun x : Stmt => 2 * x.step + if x.g < x.R then 1 else 0
      let n := l.foldl (fun (a : Std.HashMap Nat Nat) x => a.insert (ty x) (a.getD (ty x) 0 + 1)) ∅
      us := us + R 26 + R 27 * (n.toList.filter (2 < ·.2)).length
      let mut es : Std.HashMap Nat Nat := ∅; let mut te : Std.HashSet (Nat × Nat) := ∅
      for x in l do
        if !es.contains x.e then
          let T := (x.recs.map ntops).sum
          es := es.insert x.e T; us := us + R 28 + cd T (R 29)
        let T := es.getD x.e 0
        if 2 < n.getD (ty x) 0 then
          us := us + R 23
          if !te.contains (ty x, x.e) then te := te.insert (ty x, x.e); us := us + cd T (R 30)
        else slow := slow + 1; us := us + R 24 + cd T (R 25)
    if t % c.E < c.lag ∧ 1 ≤ era ∧ era ≤ 1023 then us := us + cd ((s.files[era]?.elim 0 (·.N)) * (R 36 + R 37)) (1000 * c.lag)
    need (slow ≤ R 12) "slow"; need (us ≤ R 14) "time"
  return ⟨hc 13 (br.bd ++ b.take 196), pool, coins⟩
end ByteValidator
