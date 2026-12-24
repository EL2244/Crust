import Validator.ValidatorParts.Setup
/-! V, with the last block tested for its proofs only. -/
namespace ByteValidator
/-- LS.step less names, mints, trees, files, clear coins, money. -/
def LS.lax (c : Cfg) (net : Net) (g : Log) (s : LS) (b : Str) : Option Blk := do
  let cs ← cols b
  let u ← rdBlk c s.len b.length cs
  let v ← (u.1.2.mapM (ext c) : Rd _) u.2
  let ys ← mines c net g s u.1.2 v.1
  let w ← (if ys.isEmpty then some ([], v.2) else rlog v.2)
  test (∀ x ∈ w.2.take 11, x = [])
  let ls ← cover (ys.flatMap (·.st)).toArray w.1
  let l ← (moves c b s.len).run' cs
  test (l.1.map (·.1) = u.1.2)
  return ⟨c.no (c.br s.len).bd, u.1.1, ys, v.1, cs, ls⟩
variable {X : Type} (M : Mods X) (c : Cfg) (nf : Nets X) (g : Log)
def VS.lax (v : VS) (b : Str) : Except String Report := do
  let k ← orE "ledger" (v.s.lax c nf.net g b)
  let p ← proofs M c (nf.kit k.br) g k
  let R : Report := ⟨p.1.seals ++ v.R.seals, p.1.octets ++ v.R.octets, p.1.apps ++ v.R.apps⟩
  let _ ← orE "brief" (test (R.seals.length ≤ 2 ^ 33 ∧ R.octets.length ≤ 2 ^ 41 ∧ R.apps.length ≤ 2 ^ 44))
  pure R
def laxN (r : Coin) (bs : List Str) : Option Report := (after M c nf g r bs.dropLast).bind fun v => bs.getLast?.elim (some v.R) fun b => (v.lax M c nf g b).toOption
def laxU (f : Raws) (r : Coin) (g : Log) (bs : List Str) : Option Report := (f.check c g).bind fun D => (laxN theM c f.load g r bs).map (·.wider D)
end ByteValidator
