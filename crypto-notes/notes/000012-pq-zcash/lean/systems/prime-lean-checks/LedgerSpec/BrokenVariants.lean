import LedgerSpec.DeviceScreen
/-! Broken variants. Each drops or weakens one test of a step, the history, the validator, the coin set or the device. For each, a run meets the hypotheses,
its log holds no pair, slip or forgery, and a named harm is done; so the claim is false of the variant. The list is a sample of the tests, not all of them. -/
namespace PrimeDesign
/-! ## Safe, for any steps, validator and device -/
structure Rules (Hi : Hist) where
  step : Wit Hi → Option (Obj Hi) → Option (Obj Hi) → Pg (Obj Hi)
  block : (W → W → Str → Bool) → View Hi → Str → Pg (View Hi)
  press : Seed → Bool → Group → Eff → List Act → List Far → Pg Shown
abbrev Variant := Cfg → ∀ Hi, Rules Hi
def rules : Variant := fun c Hi => ⟨step c, block c Hi, fun s w G x l f => press s w G x l f⟩
def worldBy (c : Cfg) (Hi : Hist) (R : Rules Hi) (acc : W → W → Str → Bool) (bs : List Str) (D : Dag Hi) (N : Named) : Pg Res := do
  let v ← (do bs.foldlM (R.block acc) ⟨← Hi.init, ⟨0, []⟩, [], []⟩ : Pg _)
  let obs ← D.foldlM (fun obs n => do pure (obs ++ [← R.step n.1 (← child obs n.2.1) (← child obs n.2.2)])) []
  let shown ← N.presses.mapM fun p => R.press p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  let pks ← N.addrs.mapM fun x => do pure (x.1, (← x.1.addr x.2).2.2)
  pure ⟨v.ch, v.owed, obs.filterMap fun | .stamp a Y => some (a, Y) | _ => none, shown,
    pks ++ shown.flatMap fun p => (p.grp.items.filter (·.own ≠ none)).map fun y => (p.grp.acct, y.o.pk), ← N.held.mapM (·.look (c.ep v.ch.len + 2))⟩
def SafeBy (hist : Cfg → Hist) (M : Variant) : Prop := ∀ c E acc bs D N r, c.Ok → (worldBy c (hist c) (M c _) acc bs D N).run E = some r → Extracted r acc bs →
  let L := (worldBy c (hist c) (M c _) acc bs D N).log E
  r.ch.all = (mined bs).map (fun t => (t.1, t.2.body)) ∧
  (Pair E L ∨ Slip L ∨ ∃ B, Funds c E L r B ∧ Kept c E r B ∧ (Forge L r N.safe ∨ Auth c E L r N.safe B))
inductive Harm | inflates | twice | steals | replays | overcharges | late | diverts
/-- More leaves the pool than entered; two actions spend one note; a sound account's note is spent with no press of that account; one approval is mined twice;
a fee passes its cap; a bundle is mined two epochs past its bound; a mined note shown as own is not at the account's address. -/
def Harm.Done (c : Cfg) (E : Env) (r : Res) (safe : List (Nat × Str)) : Harm → Prop
  | inflates => r.ch.pool < 0
  | twice => ∃ x ∈ r.looks, 1 < ((r.ch.bodies.flatMap (·.2.pairs)).filter fun p => p.1 ∈ x.nfs ∨ p.2 ∈ x.nfs).length
  | steals => ∃ x ∈ r.looks, ∃ a, (a, x.o.pk) ∈ r.pks ∧ Sound safe a ∧ 0 < x.o.v ∧ ∃ b ∈ r.ch.bodies, x.hit b.2 ∧ ∀ p ∈ r.shown, p.grp.acct ≠ a
  | replays => ∃ p ∈ r.shown, p.eff.rks ≠ [] ∧ 1 < (r.ch.all.filter (·.2.eff = p.eff)).length
  | overcharges => ∃ p ∈ r.shown, ∃ b ∈ r.ch.bodies, ∃ x ∈ p.words.zip p.grp.items, x.1 = (true, b.2.eff.fcw) ∧ x.2.fm < b.2.fee
  | late => ∃ p ∈ r.shown, ∃ b ∈ r.ch.bodies, ∃ x ∈ p.words.zip p.grp.items, x.1 = (true, b.2.eff.fcw) ∧ x.2.em + 1 < c.ep b.1
  | diverts => ∃ p ∈ r.shown, (∃ b ∈ r.ch.bodies, b.2.eff = p.eff) ∧ ∃ y ∈ p.grp.items, 0 < y.o.v ∧
      ∃ j ∈ y.own, ((p.grp.acct.addr j).run E).map (·.2.2) ≠ some y.o.pk
def Loses (hist : Cfg → Hist) (M : Variant) (k : Harm) : Prop := ∃ c E acc bs D N r, let w := worldBy c (hist c) (M c _) acc bs D N
  c.Ok ∧ c.X ∧ w.run E = some r ∧ Extracted r acc bs ∧ ¬ Pair E (w.log E) ∧ ¬ Slip (w.log E) ∧ ¬ Forge (w.log E) r N.safe ∧ k.Done c E r N.safe

namespace Broken
variable (c : Cfg) {Hi : Hist}
abbrev Step (Hi : Hist) := Wit Hi → Option (Obj Hi) → Option (Obj Hi) → Pg (Obj Hi)
/-- FeeJoin does not test the sum. -/
def noBalance : Step Hi
  | .feeJoin o au fee vb e em fm x, some (.act a _ A), none => step c (.feeJoin o au fee vb e em fm x) (some (.act a (.ofInt 72 (vb + o.v)) A)) none
  | w, l, r => step c w l r
/-- An output's value has no range test. -/
def noRange : Step Hi | .outputAttach rcm pk v, none, none => pure (.ouh rcm pk v) | w, l, r => step c w l r
/-- FeeJoin, with the test of the cap or of the last epoch left out. -/
def feeBy (cap date : Bool) : Step Hi
  | .feeJoin o au fee vb e em fm x, some (.act a n A), none => do
    let chg ← (← o.change fee e).cm
    need ((cap → fee ≤ fm) ∧ o.v ≤ MAX ∧ vb.natAbs ≤ MAX ∧ n = .ofInt 72 (vb + o.v) ∧ chg ≠ 0 ∧ e ≤ c.emax ∧ (date → e ≤ em))
    x.add c A [← fRoot (← o.fcw au em fm) fee chg vb e o.psi]; pure (.bun a 0 x.A)
  | w, l, r => step c w l r
def noCap : Step Hi := feeBy c false true
def noDate : Step Hi := feeBy c true false
/-- Bind does not compare the values shown absent with the note's nullifiers. -/
def noBind : Step Hi | .bind, some (.seg lo es en hi _), some (.secret cm ..) => pure (.clearHd cm lo es en hi) | w, l, r => step c w l r
/-- LiveExtend does not test that the two stretches meet, in epoch and anchor. -/
def noMeet : Step Hi
  | .liveExtend, some (.liveHd cm ..), some (.clearHd cm' _ _ en hi) => do need (cm = cm'); pure (.liveHd cm en hi) | w, l, r => step c w l r
/-- SpendRoot does not test that ak opens the note's pk. -/
def noKey : Step Hi
  | .spendRoot u ak nk t sw, some (.sph cm n0 n1 a _ v), none => do step c (.spendRoot u ak nk t sw) (some (.sph cm n0 n1 a (← h .pk [ak, nk]) v)) none
  | w, l, r => step c w l r
/-- No step tests a signature. -/
def mute {α : Type} : Pg α → Pg α | .ask u k => .ask u fun w => mute (k w) | .sig _ _ _ _ k => mute k | .say l r k => .say l r (mute k) | p => p
def noSig : Step Hi := fun w l r => mute (step c w l r)
/-- The first AuthSign does not start the count at t. A later one does not test that its key comes after the last. -/
def noQuorum : Step Hi
  | .authSign x, none, none => do let y ← x.run; need (x.next = 0); pure (.auths y.2.1 y.2.2 (← name c .act [])) | w, l, r => step c w l r
def noOrder : Step Hi
  | .authSign x, some (.auths s o A), none => do
    let avk ← { x with next := 0 }.test; need (s = (← h .sg [avk, x.m, x.cl, num x.next, num x.left]))
    pure (.auths (← h .sg [avk, x.m, x.cl, num (x.place + 1), num (x.left - 1)]) o A)
  | w, l, r => step c w l r
variable (Hi) (acc : W → W → Str → Bool) (v : View Hi)
/-- block, shown the old bodies through f. -/
def through (f : Nat × Body → Body) (s : Str) : Pg (View Hi) := do
  let u ← block c Hi acc { v with ch.all := v.ch.all.map fun b => (b.1, f b) } s
  pure { u with ch.all := v.ch.all ++ u.ch.all.drop v.ch.all.length }
/-- New words are compared with no old ones, or with this epoch's alone. Input ids are compared inside a block alone, as in forget. -/
def noWindow : Str → Pg (View Hi) := through c Hi acc v fun b => { b.2 with pairs := [], chg := 0 }
def halfWindow : Str → Pg (View Hi) := through c Hi acc v fun b => if c.ep b.1 < c.ep v.ch.len then { b.2 with pairs := [], chg := 0 } else b.2
def noIds : Str → Pg (View Hi) := through c Hi acc v fun b => { b.2 with eff.ins := [] }
/-- The device does not test the address of an output called own. -/
def noOwn (s : Seed) (w : Bool) (G : Group) (x : Eff) (l : List Act) (f : List Far) : Pg Shown := do
  pure { ← press s w { G with items := G.items.map fun y => if y.role = .out then { y with own := none } else y } x l f with grp := G }
/-- Absence is taken from any leaf of the epoch's file. A lift may name any anchor. -/
def anyLeaf : Option Empty → FileHist.Wt → W → Pg Ext
  | _, .gap e fin lo z z' p, _ => do
    need (e < c.emax ∧ p.sibs.length ≤ 64); pure ⟨e, lo, ← h .ep [← FileHist.shut c fin e (← path .yf (← h .yl [z, z']) p.i p.sibs) lo, num (e + 1)]⟩
  | _, _, _ => .fail
def anyAnchor : Option Empty → FileHist.Wt → W → Pg W | _, .born t _, _ => pure t | o, w, a => FileHist.lift c o w a
def noGap : Hist := { histFile c with absent := anyLeaf c }
def noLift : Hist := { histFile c with lift := anyAnchor c }
end Broken
def steps (f : ∀ (_ : Cfg) {Hi : Hist}, Broken.Step Hi) : Variant := fun c Hi => { rules c Hi with step := f c }
def blocks (f : ∀ (_ : Cfg) (Hi : Hist), (W → W → Str → Bool) → View Hi → Str → Pg (View Hi)) : Variant := fun c Hi => { rules c Hi with block := f c Hi }
def presses (f : Seed → Bool → Group → Eff → List Act → List Far → Pg Shown) : Variant := fun c Hi => { rules c Hi with press := f }
open Broken in
def Unsafe : Prop := (∀ hist, SafeBy hist rules ↔ Safe hist) ∧ (∀ hist M k, Loses hist M k → ¬ SafeBy hist M) ∧
  Loses histFile (steps @noBalance) .inflates ∧ Loses histFile (steps @noRange) .inflates ∧ Loses noLift rules .inflates ∧
  Loses noGap rules .twice ∧ Loses histFile (steps @noBind) .twice ∧ Loses histFile (steps @noMeet) .twice ∧
  Loses histFile (blocks noWindow) .twice ∧ Loses histFile (blocks halfWindow) .twice ∧ Loses histFile (blocks noIds) .replays ∧
  Loses histFile (steps @noSig) .steals ∧ Loses histFile (steps @noQuorum) .steals ∧ Loses histFile (steps @noOrder) .steals ∧
  Loses histFile (steps @noKey) .steals ∧ Loses histFile (steps @noCap) .overcharges ∧ Loses histFile (steps @noDate) .late ∧
  Loses histFile (presses noOwn) .diverts

/-! ## The coin set -/
abbrev Take := (Nat → Nat) → List Coin × List Coin → List Body × Nat → Pg (List Coin × List Coin)
def coinsBy (tk : Take) (iss : Nat → Nat) (bs : List Str) : Pg (List Coin × List Coin) :=
  (bs.map fun s => ((parse s).getD []).map (·.body)).zipIdx.foldlM (tk iss) ([], [])
/-- Coins and pool together pass the issuance. -/
def Mints (tk : Take) : Prop := ∃ c E acc bs D N r iss s, let L := (world c (histFile c) acc bs D N).log E ++ (coinsBy tk iss bs).log E
  c.Ok ∧ c.X ∧ (world c (histFile c) acc bs D N).run E = some r ∧ Extracted r acc bs ∧ N.safe = [] ∧ (coinsBy tk iss bs).run E = some s ∧ ¬ Pair E L ∧ ¬ Slip L ∧
  (((List.range r.ch.len).map iss).sum : Nat) < ((s.1.map (·.2.2)).sum : Nat) + r.ch.pool
/-- An input other than the coinbase need not be held; an input is held, but at another amount. -/
def Broken.noHeld : Take := fun iss s b => do
  let cb ← h .id [2, num b.2]
  take iss (s.1 ++ (← ((b.1.flatMap (·.eff.ins)).filter (·.id ≠ cb)).mapM fun i => do pure (i.id, ← owner (i.alg, i.key), i.amt)), s.2) b
def Broken.noAmount : Take := fun iss s b =>
  take iss (s.1.map fun k => (k.1, k.2.1, (((b.1.flatMap (·.eff.ins)).find? (·.id = k.1)).map (·.amt)).getD k.2.2), s.2) b
def Unbacked : Prop := ¬ Mints take ∧ Mints Broken.noHeld ∧ Mints Broken.noAmount

/-! ## Seen, for any device -/
abbrev Check := Kem → Cfg → Ask → Pg (Shown × Screen)
def SeenBy (ck : Check) : Prop := ∀ Q c E acc bs D N r (as : List Ask) ss, c.Ok → (world c (histFile c) acc bs D N).run E = some r → Extracted r acc bs →
  (as.mapM (ck Q c)).run E = some ss → ss.map (·.1) ⊆ r.shown → let L := (world c (histFile c) acc bs D N).log E ++ (as.mapM (ck Q c)).log E
  Pair E L ∨ Slip L ∨ Forge L r N.safe ∨ ∃ B, Funds c E L r B ∧
  (∀ z ∈ as.zip ss, ∀ b ∈ r.ch.all, z.1.x = b.2.eff → z.2.2.Tells E b ∧ ∀ g ∈ B, (g.ht, g.b) = b → z.2.2.Pays Q c E L z.2.1.grp.acct z.1.l g) ∧
  (∀ g ∈ B, ∀ a w, Sound N.safe a → Owns r a g w → ∃ p ∈ r.shown, p.eff = g.b.eff ∧ p.grp.acct = a ∧ w ∈ p.words ∧ (a.alg, p.seed.key.1) ∈ N.safe) ∧
  (∀ b ∈ r.ch.all, ∀ i ∈ b.2.eff.ins, (i.alg, i.key) ∈ N.safe → ∃ p ∈ r.shown, p.eff = b.2.eff ∧ i.id ∈ p.grp.ins ∧
    (i.alg, i.key) ∈ p.seed.tks ∧ ∀ z ∈ ss, z.1 = p → z.2.index ≠ none) ∧
  ∀ y ∈ ss, ∀ z ∈ ss, y.2.name = z.2.name → (r.ch.all.filter fun b => b.2.eff.txid.run E ∈ [some y.2.tx, some z.2.tx]).length ≤ 1
inductive Lie | fee | name | lost
/-- The miner takes more than the number shown; two transactions of one name are mined; a screen with no line makes a note of value that the account's
scan does not find. -/
def Lie.Told (Q : Kem) (c : Cfg) (E : Env) (r : Res) (as : List Ask) (ss : List (Shown × Screen)) : Lie → Prop
  | fee => ∃ z ∈ as.zip ss, ∃ b ∈ r.ch.all, z.1.x = b.2.eff ∧ z.2.2.away < b.2.surplus
  | name => ∃ y ∈ ss, ∃ z ∈ ss, y.2.name = z.2.name ∧ 1 < (r.ch.all.filter fun b => b.2.eff.txid.run E ∈ [some y.2.tx, some z.2.tx]).length
  | lost => ∃ z ∈ as.zip ss, ∃ b ∈ r.ch.all, r.ch.bodies = [b] ∧ z.1.x = b.2.eff ∧ z.2.2.paid = [] ∧ ∃ x ∈ r.looks, x.filed c r ∧ 0 < x.o.v ∧
      ∀ s ∈ (scan Q z.2.1.grp.acct b.2 (c.ep b.1)).run E, x.o ∉ s
def Fools (ck : Check) (k : Lie) : Prop := ∃ Q c E acc bs D N r, ∃ as : List Ask, ∃ ss,
  let L := (world c (histFile c) acc bs D N).log E ++ (as.mapM (ck Q c)).log E
  c.Ok ∧ c.X ∧ (world c (histFile c) acc bs D N).run E = some r ∧ Extracted r acc bs ∧ (as.mapM (ck Q c)).run E = some ss ∧ ss.map (·.1) ⊆ r.shown ∧
  ¬ Pair E L ∧ ¬ Slip L ∧ ¬ Forge L r N.safe ∧ k.Told Q c E r as ss
namespace Broken
/-- The number shown is the cap alone. The name is that of the payees, not of an input. -/
def capOnly : Check := fun Q c a => do let z ← check Q c a; pure (z.1, { z.2 with away := (((a.items.filter (·.role = .fee)).map (·.fm)).sum : Nat) })
def payeeName : Check := fun Q c a => do
  let z ← check Q c a; pure (z.1, { z.2 with name := ← F (← if a.d.copy.isNone then F a.d.sd 24 else pure 0) 16 (a.l.map (·.pk)) })
/-- check, with the test of the memo (built) on or off. -/
def memoBy (on : Bool) : Check := fun Q c a => do
  let d := a.d; let x := a.x; let y ← load d; let A := y.2; let G : Group := ⟨A, a.items, a.ins⟩; let one := d.copy.isNone
  let p ← press { y.1 with tks := ← a.js.mapM (tkey d A) } true G x []; let n ← get (p.last c)
  let u ← get ((← (a.items.filter (·.role = .spend)).mapM fun i => do pure [1, ← i.o.cm]) ++ a.ins.map ([0, ·]))[a.coin]?
  let l := a.l; let es ← l.mapM (·.entry Q ((pack x.memo).getD 1 0)); let _ ← (if on && x.on then built Q G x l else pure () : Pg Unit)
  let _ ← a.own.toList.mapM fun i => do need (one ∧ (← get x.outs[i]?).1 = (← back d A x))
  need (p.words = x.links.tail ++ x.links.take 1 ∧ x.rks.Pairwise (· < ·) ∧
    (∀ y ∈ a.items, (y.role = .fee → y.own ≠ none) ∧ (y.role = .spend ∨ y.own.all (2 ^ 128 ≤ ·.toNat))) ∧
    ((a.items.filter fun y => y.role = .out ∧ y.own = none).map (·.o.at 0)).Perm ((l.zip es).map fun u => ⟨u.1.pk, u.1.v, 0, u.2.2⟩))
  pure (p, ⟨d.index, ← A.avk, ← x.txid, (p.signed.headD (0, [], 0)).2.2,
    ← l.mapM fun u => do pure (← F 0 15 [u.j, u.pk, u.ek], u.v, u.text), x.outs, a.own,
    (((a.items.filter (·.role = .fee)).map (·.fm)).sum : Nat) + G.rest x + amts x.ins - amts (x.pick a.ins), if x.exp = 0 then n else min x.exp n,
    ← F (← if one then F d.sd 24 else pure 0) 16 u⟩)
def unread : Check := memoBy false
end Broken
open Broken in
def Untrue : Prop := (SeenBy check ↔ Seen) ∧ (∀ ck k, Fools ck k → ¬ SeenBy ck) ∧ memoBy true = check ∧
  Fools capOnly .fee ∧ Fools payeeName .name ∧ Fools unread .lost
def Fails : Prop := Unsafe ∧ Unbacked ∧ Untrue
end PrimeDesign
