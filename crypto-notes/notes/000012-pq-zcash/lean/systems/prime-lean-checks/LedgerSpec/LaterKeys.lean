import LedgerSpec.Completeness
/-! New notes are not blocked; later circuit keys and branches; no coins; dates. -/
namespace PrimeDesign
/-- The words that a new note of x shows: cm and pad (on its rk w), or the change at a fee and an epoch. -/
def Item.news (y : Item) (x : Eff) (w : W) (fee e : Nat) : Pg (List W) := do
  let o := y.o.at (← x.txid); if y.role = .fee then do pure [← (← o.change fee e).cm] else do pure [← o.cm, ← h .pad [o.rcm, o.pk, num o.v, w]]
/-- Such a word of a sound account's screen is filed only in a transaction where one of its screens held that rk or fcw.
So ready's premise 'new' fails only by the account's consent. -/
def Unblocked (hist : Cfg → Hist) : Prop := ∀ c E acc bs D N r, c.Ok → (world c (hist c) acc bs D N).run E = some r → Extracted r acc bs →
  ∀ p ∈ r.shown, ∀ y ∈ p.words.zip p.grp.items, y.2.role ≠ .spend → Sound N.safe p.grp.acct → ∀ fee e ws, let n := y.2.news p.eff y.1.2 fee e
  n.run E = some ws → let L := (world c (hist c) acc bs D N).log E ++ n.log E
  Pair E L ∨ Slip L ∨ Forge L r N.safe ∨ ∀ b ∈ r.ch.bodies, ∀ w ∈ ws, w ∈ b.2.words → ∃ q ∈ r.shown, q.grp.acct = p.grp.acct ∧ q.eff = b.2.eff ∧ y.1 ∈ q.words
/-- The validator under a schedule (key, branch) by height: proofs go to that key's test; br reads a branch off the signed bytes. Stamps owed, by key. -/
def later (c : Cfg) (Hi : Hist) (sch : Nat → Nat × Nat) (br : Str → Nat) (acc : Nat → W → W → Str → Bool) (bs : List Str) : Pg (List (Nat × W × W)) := do
  let r ← bs.foldlM (fun (x : View Hi × List (Nat × W × W)) s => do
    let k := sch x.1.ch.len; let v ← block c Hi (acc k.1) x.1 s; need (∀ b ∈ v.ch.all.drop x.1.ch.all.length, br b.2.eff.rest = k.2)
    pure (v, x.2 ++ (v.owed.drop x.1.owed.length).map (k.1, ·))) (⟨← Hi.init, ⟨0, []⟩, [], []⟩, [])
  pure r.2
/-- An extractor hands over one derivation a key, none reading another's objects, each on any part of the SAME rows and dials. Safe's claims (not
NfOnly, Unblocked, Dated, Live) hold over the whole chain; the half on branches restates later's test.
Live's hosts start from the archive, so no object under an earlier key is needed. -/
def Keys (hist : Cfg → Hist) : Prop := ∀ c E sch br acc bs (Ds : List (Dag (hist c))) N r ow got, c.Ok →
  (later c (hist c) sch br acc bs).run E = some ow → (Ds.mapM (stamps c _)).run E = some got → (world c (hist c) all bs [] N).run E = some r →
  (∀ s ∈ ow, ∀ t ∈ mined bs, ∀ z ∈ t.2.stamp, acc s.1 s.2.1 s.2.2 z.proof → s.2 ∈ got.getD s.1 []) →
  let L := (world c (hist c) all bs [] N).log E ++ (Ds.mapM (stamps c _)).log E
  (∀ p ∈ r.shown, ∀ b ∈ r.ch.all, p.eff = b.2.eff → br p.eff.rest = (sch b.1).2) ∧
  (Pair E L ∨ Slip L ∨ ∃ B, Funds c E L r B ∧ Kept c E r B ∧ (Forge L r N.safe ∨ Auth c E L r N.safe B))
/-- With X there is no Slip, by definition: that circuits test sets exactly moves into Extracted. -/
def Calm (hist : Cfg → Hist) : Prop := ∀ c E acc bs D N, c.X → ¬ Slip ((world c (hist c) acc bs D N).log E)
/-- The last height shown. A mode that refuses a press with none (em at the end of time, an unopened fcw, no expiry) is the default device's check; press has no such
mode. A far bound passes: only the user's comparison of heights catches it. -/
def Shown.last (c : Cfg) (p : Shown) : Option Nat := if !p.eff.on then (if p.eff.exp = 0 then none else some p.eff.exp) else
  (((p.grp.items.filter (·.role = .fee)).map (·.em) ++ (p.far.filter (·.1.fee)).map (·.1.em)).find? (· < c.emax)).map fun e => (e + 2) * 2 ^ c.lgE - 1
def Dated (hist : Cfg → Hist) : Prop := ∀ c E acc bs D N r, c.Ok → (world c (hist c) acc bs D N).run E = some r → Extracted r acc bs →
  let L := (world c (hist c) acc bs D N).log E
  Pair E L ∨ Slip L ∨ ∀ p ∈ r.shown, ∀ n ∈ p.last c, ∀ b ∈ r.ch.all, p.eff = b.2.eff → b.1 ≤ n
end PrimeDesign
