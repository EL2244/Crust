import LedgerSpec.CoinSet
import LedgerSpec.TickHistory
import ExecutableRuns.HashInstances
/-! Runs the validator that forgets old inputs, with the coin set, on blocks of the Rust ledger (code/systems/prime-design-rules), read from
standard input. Anchors, names, roots and headers are hashed as the circuits hash them. Txids, sighashes and coin ids come from a table. -/
open RunHarness PrimeDesign
def tags : List String := "idle hd pk cm pad fb mk nf sp ou rk fm fcw dg fee au af ak c c0 msg pol kl kn as aw ch nd list jn s0 sq st ep rl rn wd cg on yb ys yf yl em ez zb".splitOn
/-- BLAKE3 of the tag's block and the words, each given as a little-endian number; the result has its first byte on top. -/
def framed (t : String) (l : List W) : W :=
  let head : List W := [ofLimbs (.ofNat (val "pq-prime".toUTF8.toList)) (.ofNat (tags.idxOf t + 1)) 0 0, ofLimbs 0 0 0 1]
  let y := Blake3.long ((head ++ l).foldl pushW .empty) 0 0 8; rev (ofLimbs y.a y.b y.c y.d)
where rev (x : W) : W := num (val (bytesOf x).reverse)
def rev := framed.rev
structure Row where (key txid m : W) (ids : List W)
structure Blk where (cb : W) (rows : List Row) (bytes : Str)
def Blk.H (b : Blk) : Call → W
  | (.st, [a, e, n]) => framed "st" [rev a, e, rev n]
  | (.ep, [a, e]) => framed "ep" [rev a, e]
  | (.ez, [a, e, f, o]) => framed "ez" [rev a, e, rev f, rev o]
  | (.list, [k, d, r]) => framed "list" [k + 1 + d <<< 64, rev r]
  | (.yl, l) => framed "yl" l
  | (.em, _) => framed "em" [0]
  | (.fee, [f, x, g, v, e, t]) => framed "fee" [rev f, x, rev g, num (v.toNat % 2 ^ 64), e, rev t]
  | (.ch, l) => framed "ch" (l.map rev) | (.nd, l) => framed "nd" (l.map rev) | (.ys, l) => framed "ys" (l.map rev)
  | (.yf, l) => framed "yf" (l.map rev) | (.zb, l) => framed "zb" (l.map rev) | (.dg, l) => framed "dg" (l.map rev)
  | (.au, l) => framed "au" (l.map rev) | (.af, l) => framed "af" (l.map rev) | (.wd, l) => framed "wd" (l.map rev)
  | (.rest, [_, k]) => k
  | (.txid, [_, _, k, _, _]) => ((b.rows.find? (·.key = k)).map (·.txid)).getD 1
  | (.sigh, t :: _) => ((b.rows.find? (·.txid = t)).map (·.m)).getD 1
  | (.id, [_, t, j]) => ((b.rows.find? (·.txid = t)).bind (·.ids[j.toNat]?)).getD 1
  | (.id, _) => b.cb
  | (.kd, [_, k]) => rev k
  | (.ow, [_, k]) => k
  | _ => 1
def Blk.env (b : Blk) : Env := ⟨b.H, fun a _ _ g => a = 0 ∨ g.head? = some 1⟩
/-- An ideal block proof has the length of a real one. It is the hash of the header that was derived, and then zeros. -/
def acc (any : Bool) (a y : W) (p : Str) : Bool :=
  any || (p.length = 107459 && (p.drop 32).all (· = 0) && num (val (p.take 32).reverse) = framed "hd" [15, 0, rev a, rev y, 0, 0])
abbrev In := StateT Nat (ReaderT ByteArray Id)
def getN (n : Nat) : In Str := do let i ← get; set (i + n); pure ((← read).extract i (i + n)).toList
def u32 : In Nat := val <$> getN 4
def wd : In W := (num <| val ·.reverse) <$> getN 32
def rep {α : Type} (f : In α) : In (List α) := do
  let mut o := #[]
  for _ in [0:← u32] do o := o.push (← f)
  pure o.toList
def str : In String := do pure (String.fromUTF8! ⟨(← getN (← u32)).toArray⟩)
def blk : In Blk := do pure ⟨← wd, ← rep do pure ⟨rev (← wd), ← wd, ← wd, ← rep wd⟩, ← getN (← u32)⟩
abbrev St := View (histFile .real) × List Coin
/-- One block. A block of a coinbase alone goes to the coin set, and reaches the validator as an empty block unless it is the last. -/
def step (any last : Bool) (s : St) (b : Blk) : Option St := do
  let txs := (parse b.bytes).getD []; let idle := !last && txs.length = 1 && txs.all (!·.body.eff.on)
  let v ← (onto .real _ (acc any) s.1 (if idle then [0] else b.bytes)).run b.env
  pure ({ v with arch := [] }, (← (take (fun _ => 1000000) (s.2, []) (txs.map (·.body), s.1.ch.len)).run b.env).1)
/-- The number of blocks taken, and the state after them. -/
def steps (any : Bool) (s : St) (bs : List Blk) : Nat × St := Id.run do
  let mut (n, s) := (0, s)
  for b in bs do
    let some u := step any (n + 1 = bs.length) s b | break
    (n, s) := (n + 1, u)
  pure (n, s)
partial def readAll (h : IO.FS.Stream) (b : ByteArray) : IO ByteArray := do
  let x ← h.read 1000000; if x.isEmpty then pure b else readAll h (b ++ x)
def main : IO Unit := do
  let data ← readAll (← IO.getStdin) .empty
  let some g := (histFile .real).init.run (Blk.env ⟨0, [], []⟩) | throw (IO.userError "init")
  let mut (pos, stage, same, more) := (0, ((⟨g, ⟨0, []⟩, [], []⟩, []) : St), 0, [])
  while pos < data.size do
    let first := pos = 0
    let ((name, stop, any, bs), p) := (do pure (← str, ← str, ← u32, ← rep blk) : In _).run pos data; pos := p
    let (n, s) := steps (any = 1) stage bs
    if first then stage := s
    if n + 1 < bs.length ∨ (stop = "" ∧ n < bs.length) then throw (IO.userError s!"{name}: Lean refuses block {n}, which the ledger accepts")
    let lean := n = bs.length
    IO.println s!"{name}: {if lean then "accepted" else "refused"}{if lean ∧ stop ≠ "" then s!" by Lean, refused by {stop}" else ""}"
    if lean ∧ stop ≠ "" then more := more ++ [stop] else same := same + 1
  IO.println s!"same verdict {same}; accepted by Lean alone {more.length}, under checks {more.eraseDups}"
