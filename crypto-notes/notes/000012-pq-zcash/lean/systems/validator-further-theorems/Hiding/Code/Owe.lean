import Hiding.Code.SealLists
/-! V, or lax, less the proofs of the last block. -/
namespace ByteValidator
variable (full : Bool) (c : Cfg)
/-- Seals, octets, approvals that a block adds to the report. -/
def Blk.adds (k : Blk) : Nat × Nat × Nat := ((ixOf k.cols).length, (k.ys.map fun y => (y.st.length + 7) / 8).sum, ((k.ys.flatMap (·.st)).filter fun x => x.g < x.R).length)
def Short (l : List (List Str)) : Prop := l.length ≤ 8192 ∧ l.eraseDups.length ≤ 8 ∧ (l.map (·.flatten.length)).all (· < 2 ^ 32)
instance (l) : Decidable (Short l) := by unfold Short; infer_instance
/-- The step of a statement and whether it has an approval, from which Files.need counts the sites of a list. -/
def Stmt.kind (x : Stmt) : Nat × Bool := (x.step, x.g < x.R)
def Files.need (fl : Files Lib) (l : List (Nat × Bool)) : Nat := SealFront.sites (SealFront.groups ([0, 1].flatMap fun s =>
  [((fl.on s).x.pair, Array.replicate (l.count (s, true)) ()), ((fl.on s).x.full, .replicate (l.count (s, false)) ())]))
def VS.owe (nf : Nets Lib) (r : Coin) (g : Log) (v : VS) (b : Str) : Option (Str × List Stmt) := do
  let k ← v.s.lax c nf.net g b
  let fl := nf.kit k.br; let xs : List Stmt := k.ys.flatMap Mined.st; let ix := ixOf k.cols; let rs := (xs.map Stmt.recs).toArray
  let ks := (xs.map Stmt.kind).toArray
  let _ ← (if full then (v.s.step c nf.net g b).bind fun q => (more c nf.net fl.rules g v.s q.1 v.m b k).toOption else some v.m)
  test (k.adds.1 + v.R.seals.length ≤ 2 ^ 33 ∧ k.adds.2.1 + v.R.octets.length ≤ 2 ^ 41 ∧ k.adds.2.2 + v.R.apps.length ≤ 2 ^ 44)
  test ((∀ x ∈ k.cols, x.length < 2 ^ 28) ∧ (full → 244 + ((k.cols.set 10 []).map List.length).sum + ix.length * 172004 ≤ fl.rules.r[9]!))
  test (k.br ≤ nf.ks.length ∧ ix.flatten.mergeSort = List.range xs.length ∧ ∀ x ∈ xs, x.step ≤ fl.x.two.toNat ∧ x.K = (fl.at x.step).tb.K)
  test ((∀ l ∈ ix.map (List.map fun j : Nat => rs[j]!), Short l) ∧ ∀ l ∈ ix.map (List.map fun j : Nat => ks[j]!), fl.need l ≤ 2 ^ 21)
  test (fl.testHonest r)
  return (fl.aty, xs)
def oweU (f : Raws) (r : Coin) (g : Log) (bs : List Str) : Option (Str × List Stmt) :=
  (f.check c g).bind fun _ => (after theM c f.load g r bs.dropLast).bind fun v => bs.getLast?.bind (v.owe full c f.load r g)
/-- The cap on bytes of the branch named bd, if its files pass. -/
def roomU (f : Raws) (r : Coin) (bd : Str) : Option Nat := let nf := f.load; let b := c.no bd; let fl := nf.kit b
  if (b ≤ nf.ks.length ∧ (nf.net.steps.getD b []).length ≤ fl.x.two.toNat + 1 ∧ fl.rules.r[9]! ≤ 2 ^ 28) ∧ fl.testHonest r then some fl.rules.r[9]! else none
end ByteValidator
