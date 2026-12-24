import Validator.ValidatorParts.Base
/-! The seal's verifier as a tree of moves, and its interpreter on bytes and the log (chain, rounds, openings). -/
namespace ByteValidator
/-- send n words (the last cut bytes are not sent and read 0); a round with b ground bits and n coins, of which f0..f1-1 lie off
GF(2^64); the root of level l; the columns qs (nb bytes, zero filled to blocks of 88) of the tree of root j, level l, width N. -/
inductive XP (α : Type) where
  | pure (a : α)
  | fail
  | send (n cut : Nat) (k : Array F → XP α)
  | round (b n f0 f1 : Nat) (k : Array F → XP α)
  | root (l lN : Nat) (k : Unit → XP α)
  | cols (j l nb N : Nat) (qs : List Nat) (k : List Str → XP α)
namespace XP
def bind {α β : Type} : XP α → (α → XP β) → XP β
  | pure a, f => f a
  | fail, _ => fail
  | send n c k, f => send n c fun w => (k w).bind f
  | round b n f0 f1 k, f => round b n f0 f1 fun w => (k w).bind f
  | root l lN k, f => root l lN fun u => (k u).bind f
  | cols j l nb N qs k, f => cols j l nb N qs fun c => (k c).bind f
instance : Monad XP := {pure := .pure, bind := bind}
def test {α : Type} (c : Bool) (k : Unit → XP α) : XP α := if c then k () else fail
end XP
namespace SealLevels
/-- Cut or zero filled to n bytes; n words. -/
def fit (n : Nat) (s : Str) : Str := (s ++ zero n).take n
def wl : Nat → Str → List F
  | 0, _ => []
  | n + 1, s => F.word s 0 :: wl n (s.drop 16)
/-- A call of G': t3..t7 t0 t1 t2 | C | D; its digest. -/
def gp (kind ht j b ix : Nat) (C D : Str) : Pt :=
  Fin.ofNat 256 (b + 32) :: le 4 ix ++ [Fin.ofNat 256 kind, Fin.ofNat 256 ht, Fin.ofNat 256 j] ++ fit 32 C ++ fit 88 D
def lab (a : Ans) : Str := (a 0).1.take 32
def dig (g : Log) (p : Pt) : Option Str := (g p).map lab
/-- Coin 0 is bytes 32-47 of block 0, coins 4j-3..4j are block j; the ground bits are the low bits of bytes 48-55. -/
def coins (a : Ans) (n : Nat) : V := let bl := tab ((n + 6) / 4) fun j => (a (Fin.ofNat 512 j)).1
  tab n fun i => F.word bl[(i + 3) / 4]! (if i = 0 then 2 else (i + 3) % 4)
def ground (a : Ans) (b : Nat) : Bool := val (((a 0).1.drop 48).take 8) % 2 ^ b == 0
def offSub (c : Array F) (f0 f1 : Nat) : Bool := (List.range (f1 - f0)).all fun i => c[f0 + i]!.frob 64 != c[f0 + i]!

/-- The stream left, the nonce bits left, state, bytes not yet absorbed, counter, roots, a root in this round. -/
structure Ch where
  s : Str
  nb : List Bool
  st : Str
  buf : Str
  ix : Nat
  roots : List Str
  rooted : Bool
section
variable (g : Log) (sid : Str)
def drain : Nat → Str → Nat → Str → Option (Str × Nat × Str)
  | 0, st, ix, b => some (st, ix, b)
  | n + 1, st, ix, b => (dig g (gp 1 0 0 0 ix st (b.take 64))).bind fun st' => drain n st' (ix + 1) (b.drop 64)
def ones : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: l => some (0, l)
  | true :: l => (ones l).map fun r => (r.1 + 1, r.2)
def num : List Bool → Nat
  | [] => 0
  | b :: l => b.toNat + 2 * num l
def nonce (b : Nat) (nb : List Bool) : Option (Nat × List Bool) := (ones nb).bind fun r =>
  if r.1 ≤ 511 ∧ (r.2.take (b - 7)).length = b - 7 then some (r.1 * 2 ^ (b - 1) + 64 * num (r.2.take (b - 7)), r.2.drop (b - 7)) else none
def rpt (b ix : Nat) (st buf : Str) (c : Nat) : Pt := gp 2 0 0 b ix st (fit 48 buf ++ le 8 c)
/-- The least nonce that grinds and whose coins are admitted. -/
def grind (b n f0 f1 ix : Nat) (st buf : Str) : Nat → Nat → Option Ans
  | 0, _ => none
  | m + 1, c => (g (rpt b ix st buf c)).bind fun a =>
    if ground a b && offSub (coins a n) f0 f1 then some a else grind b n f0 f1 ix st buf m (c + 1)
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x < y then x :: y :: l else if x = y then y :: l else y :: ins x l
/-- The digest of a column of n blocks. -/
def colDig (l q : Nat) : Nat → Nat → Str → Str → Option Str
  | 0, _, h, _ => some h
  | n + 1, first, h, c => (dig g (gp (4 + 16 * l) n first 0 q h (c.take 88))).bind fun h' => colDig l q n 0 h' (c.drop 88)
def readCols (l nb : Nat) : List Nat → Str → Option (List (Nat × Str × Str) × Str)
  | [], s => some ([], s)
  | q :: qs, s => if (s.take nb).length = nb then
      let cb := (nb + 87) / 88; let c := fit (88 * cb) (s.take nb)
      (colDig g l q cb 1 sid c).bind fun h => (readCols l nb qs (s.drop nb)).map fun r => ((q, c, h) :: r.1, r.2)
    else none
def node (l ht x : Nat) (a b : Str) : Option Str := dig g (gp (5 + 16 * l) ht 0 0 x sid (fit 32 a ++ fit 32 b))
/-- The parent of a node whose sibling is sent (or lies past the width wd). -/
def alone (l ht wd x : Nat) (h s : Str) : Option (Str × Str) :=
  let sib := if x ^^^ 1 < wd then s.take 32 else zero 32
  if sib.length = 32 then (if x % 2 = 0 then node g sid l ht (x / 2) h sib else node g sid l ht (x / 2) sib h).map
    fun z => (z, if x ^^^ 1 < wd then s.drop 32 else s) else none
def climb1 (l ht wd : Nat) : List (Nat × Str) → Str → Option (List (Nat × Str) × Str)
  | [], s => some ([], s)
  | [(x, h)], s => (alone g sid l ht wd x h s).map fun z => ([(x / 2, z.1)], z.2)
  | (x, h) :: (y, h') :: d, s =>
    if x % 2 = 0 ∧ y = x + 1 then (node g sid l ht (x / 2) h h').bind fun z => (climb1 l ht wd d s).map fun r => ((x / 2, z) :: r.1, r.2)
    else (alone g sid l ht wd x h s).bind fun z => (climb1 l ht wd ((y, h') :: d) z.2).map fun r => ((x / 2, z.1) :: r.1, r.2)
def climb (l : Nat) : Nat → Nat → Nat → List (Nat × Str) → Str → Option (List (Nat × Str) × Str)
  | 0, _, _, d, s => some (d, s)
  | n + 1, ht, wd, d, s => (climb1 g sid l (ht + 1) wd d s).bind fun r => climb l n (ht + 1) ((wd + 1) / 2) r.1 r.2
def pick (t : List (Nat × Str × Str)) : List Nat → Option (List Str)
  | [] => some []
  | q :: qs => (t.find? (·.1 == q)).bind fun z => (pick t qs).map (z.2.1 :: ·)
/-- The columns qs under the root rt, and the stream left. -/
def openc (l nb N : Nat) (rt : Str) (qs : List Nat) (s : Str) : Option (List Str × Str) :=
  (readCols g sid l nb (qs.foldr ins []) s).bind fun r => (climb g sid l (lg N) 0 N (r.1.map fun z => (z.1, z.2.2)) r.2).bind fun t =>
    if t.1.all (·.2 == rt) then (pick r.1 qs).map (·, t.2) else none
end
end SealLevels
section
open SealLevels
variable (g : Log) (sid : Str)
def XP.run {α : Type} : XP α → Ch → Option (α × Ch)
  | .pure a, c => if c.s.isEmpty ∧ c.buf.isEmpty ∧ c.rooted = false ∧ c.nb.length < 8 ∧ c.nb.all (!·) then some (a, c) else none
  | .fail, _ => none
  | .send n cut k, c => let t := c.s.take (16 * n - cut) ++ zero cut
    if t.length = 16 * n then (drain g ((c.buf ++ t).length / 64) c.st c.ix (c.buf ++ t)).bind fun r =>
      (k (wl n t).toArray).run {c with s := c.s.drop (16 * n - cut), st := r.1, ix := r.2.1, buf := r.2.2} else none
  | .round b n f0 f1 k, c => if b < 32 ∧ n < 1022 ∧ c.buf.length ≤ 48 then (nonce b c.nb).bind fun r =>
      (grind g b n f0 f1 c.ix c.st c.buf (min (2 ^ (b - 1)) 64) r.1).bind fun a =>
      (k (coins a n)).run {c with nb := r.2, st := lab a, ix := c.ix + 1, buf := [], rooted := false} else none
  | .root l lN k, c => let rt := c.s.take 32; let m := (c.buf.length + 63) / 64
    if rt.length = 32 ∧ c.rooted = false then (drain g m c.st c.ix (fit (64 * m) c.buf)).bind fun r =>
      (dig g (gp 9 0 0 0 r.2.1 r.1 (rt ++ le 8 (5 + 16 * l + 256 * lN)))).bind fun st =>
      (k ()).run {c with s := c.s.drop 32, st := st, ix := r.2.1 + 1, buf := [], roots := c.roots ++ [rt], rooted := true} else none
  | .cols j l nb N qs k, c => c.roots[j]?.bind fun rt => (openc g sid l nb N rt qs c.s).bind fun r => (k r.1).run {c with s := r.2}
/-- The verifier e on the bytes of a seal: its output, the roots, the last state. -/
def XP.verify {α : Type} (e : XP α) (s : Str) : Option (α × List Str × Str) :=
  let n := val (s.take 2); let nb := (s.drop 2).take n
  if 0 < n ∧ nb.length = n ∧ sid.length = 32 then
    (e.run g sid ⟨s.drop (2 + n), nb.flatMap fun b => (List.range 8).map b.1.testBit, sid, [], 0, [], false⟩).map
      fun r => (r.1, r.2.roots, r.2.st ++ le 8 (r.2.ix - 1)) else none
end

/-! Rounds of degree 2; io reads words and coins (the identity, or iota). -/
namespace XP
variable (io : F → F)
/-- A sum round: the coin and the new value. -/
def sumr (v : F) : XP (F × F) := send 2 0 fun m => round 6 1 0 0 fun c =>
  let x := io c[0]!; let m1 := io m[1]!; pure (x, io m[0]! + x * (v + m1 + x * m1))
def eqr (r v : F) : XP (F × F) := send 2 0 fun m => round 6 1 0 0 fun c =>
  let x := io c[0]!; let m0 := io m[0]!; let m1 := io m[1]!; pure (x, v + r * (m0 + m1) + x * m0 + x * x * m1)
/-- Rounds f i, .., f (i + n - 1): the coins and the last value. -/
def rounds (f : Nat → F → XP (F × F)) : Nat → Nat → F → XP (List F × F)
  | 0, _, v => pure ([], v)
  | n + 1, i, v => (f i v).bind fun o => (rounds f n (i + 1) o.2).bind fun r => pure (o.1 :: r.1, r.2)
end XP
/-- What the first three steps leave: the value, the point (lg J coins), the weights on In and on Out (64 lane + bit). -/
structure Front where
  v : F
  r : Array F
  UB : Array F
  UF : Array F
end ByteValidator
