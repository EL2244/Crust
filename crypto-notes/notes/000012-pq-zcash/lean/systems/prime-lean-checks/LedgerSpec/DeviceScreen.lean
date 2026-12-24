import LedgerSpec.ScanDelivery
import LedgerSpec.NonEmptyClauses
/-! The default device: press with more refusals and a checked memo, and claims on what the user SEES.
LIMITS: those of the safety and finding claims. (1) Presses of other kinds (joint, undated) may be listed beside; Safe alone speaks of them. One key and branch
(not joined to Keys); input amounts as the request states them (not joined to Coined). (2) Duties, outside: firmware, seed; at founding reading t and the keys (avk alone
hides a founder's t = 1 or extra key) and comparing across devices; reading every line; matching avk, fp, values, texts, names, heights off the host; noting
tx and last. (3) Screens here show fewer fields than real ones (no t, keys, j, text name, sums of inputs, kept, branch, fp of coins), and words whole: a clash
of words cut short is outside. Labels of F stand for network and kind; rest is signed unread. (4) Fillers, order and coins of entries are the host's here, so
delivery rests on Decaps agreeing under the coin used (the real device derives it from z, which a host may redraw); scan gives no text and no index: no clause
leads from found to owned (Lands). (5) The host picks the coin named, perhaps of value 0 or not yet made; the name is not signed, and lands once a CHAIN
(so on both sides of a split). A shared account is sure of ONE screen; members must agree on the name. (6) Foreign inputs are unshown, netted in away (a
co-funder's input may be dropped unseen: the account then pays all lines itself); the marked output counts as leaving, and no scan reads it; the sum in Pays
follows from Tells and Funds; a far last height passes. (7) Stream covers items only: ids and lines are held, m and the memo are single calls. Takes is given
the coin keys, lacks foreign inputs and marks by fcw, does not say that new notes differ, and is not joined to ready. That its K holds no collision of one
fixed hash is unproved. Paid asks for no shared press, and its tests may pass every signature and proof.
Lands: one note, one key, no payee, coin, quorum or cost; its host fixes z = 0 and is no wallet. Drawn says definitions twice and is no claim of secrecy. address is not fixed where page fails; the list is not complete.
OUTSIDE: the profile with an unread memo, refusing a coinbase id, lock, transparent address screens, coins of several keys, export (it signs nothing),
replay of ids. -/
namespace PrimeDesign
/-- Firmware: keys from a secret word (ANY function), schemes, name of the text. A seed with an account: an index,
or a label with the members' copy (t, keys, secret parts). -/
structure Dev where (kg : W → Str × W) (alg talg : Nat) (text sd label : W) (copy : Option (Nat × List (Str × W) × List W))
variable (Q : Kem) (c : Cfg) (d : Dev)
def load : Pg (Seed × Acct) := do
  let g := fun t => F d.sd t [d.text, d.label, num d.alg, num d.copy.isSome.toNat]; let s : Seed := ⟨d.alg, d.kg (← g 19), ← g 20, []⟩
  match d.copy with
  | none => do need (d.label.toNat < 8); pure (s, s.acct)
  | some y => do
    need (y.2.2.length = y.2.1.length ∧ (s.key, ← g 21) ∈ y.2.1.zip y.2.2)
    pure (s, ⟨d.alg, y.1, y.2.1, ← F 0 22 (d.text :: d.label :: num d.alg :: num y.1 :: (← y.2.1.mapM leaf) ++ y.2.2)⟩)
/-- The opening of an own coin: blind, the device's policy (1 of 1, height 0), key. The word for change, from the first id or fcw. -/
def tkey (a : Acct) (j : W) : Pg (Nat × Str) := do
  let b ← F a.vr 17 [← a.avk, j]; let k ← F d.sd 23 [d.text, d.label, num d.talg]
  pure (d.talg, (List.range 32).map (.ofNat <| b.toNat / 256 ^ ·) ++ [1, 1, 0] ++ (d.kg k).1)
def back (a : Acct) (x : Eff) : Pg W := do owner (← tkey d a (← F 0 18 [(x.ins.map (·.id)).headD x.fcw]))
/-- String j of an account: fp, pk, key pair. The address screen: index of a single account, avk, fp. -/
def page (a : Acct) (j : W) : Pg (W × W × W × W) := do
  let i := Q.ix (← F a.vr 0) j; let k ← keys Q a i; let pk := (← a.addr j).2.2; need (i < Q.g ∧ j.toNat < 2 ^ 128); pure (← F 0 15 [j, pk, k.1], pk, k)
def Dev.index : Option W := if d.copy.isNone then d.label else none
def address (j : W) : Pg (Option W × W × W) := do let y ← load d; pure (d.index, ← y.2.avk, (← page Q y.2 j).1)
/-- The device; from the host: indices of coins, items, ids, signed data, lines, the coin named, and, on the user's entry, the output marked own. -/
structure Ask where (d : Dev) (js : List W) (items : List Item) (ins : List W) (x : Eff) (l : List Payee) (coin : Nat) (own : Option Nat)
/-- paid: fp, value, text; away: ONE number, cap + rest + foreign inputs. -/
structure Screen where
  (index : Option W) (avk tx M : W) (paid : List (W × Nat × W)) (clear : List (W × Nat)) (own : Option Nat) (away : Int) (last : Nat) (name : W)
def check (a : Ask) : Pg (Shown × Screen) := do
  let d := a.d; let x := a.x; let y ← load d; let A := y.2; let G : Group := ⟨A, a.items, a.ins⟩; let one := d.copy.isNone
  let p ← press { y.1 with tks := ← a.js.mapM (tkey d A) } true G x []; let n ← get (p.last c)
  let u ← get ((← (a.items.filter (·.role = .spend)).mapM fun i => do pure [1, ← i.o.cm]) ++ a.ins.map ([0, ·]))[a.coin]?
  let l := a.l; let es ← l.mapM (·.entry Q ((pack x.memo).getD 1 0)); let _ ← (if x.on then built Q G x l else pure () : Pg Unit)
  let _ ← a.own.toList.mapM fun i => do need (one ∧ (← get x.outs[i]?).1 = (← back d A x))
  need (p.words = x.links.tail ++ x.links.take 1 ∧ x.rks.Pairwise (· < ·) ∧
    (∀ y ∈ a.items, (y.role = .fee → y.own ≠ none) ∧ (y.role = .spend ∨ y.own.all (2 ^ 128 ≤ ·.toNat))) ∧
    ((a.items.filter fun y => y.role = .out ∧ y.own = none).map (·.o.at 0)).Perm ((l.zip es).map fun u => ⟨u.1.pk, u.1.v, 0, u.2.2⟩))
  pure (p, ⟨d.index, ← A.avk, ← x.txid, (p.signed.headD (0, [], 0)).2.2,
    ← l.mapM fun u => do pure (← F 0 15 [u.j, u.pk, u.ek], u.v, u.text), x.outs, a.own,
    (((a.items.filter (·.role = .fee)).map (·.fm)).sum : Nat) + G.rest x + amts x.ins - amts (x.pick a.ins), if x.exp = 0 then n else min x.exp n,
    ← F (← if one then F d.sd 24 else pure 0) 16 u⟩)
variable (S : Screen) (E : Env) (L : List Ev)
/-- S is true of transaction b: outputs, date, the miner's take. Of page g: ALL notes made are at a's change addresses, found by a if of value, or are the
lines, one to one, each bound to its text and found by the account whose string has its fp (l: the coins checked); notes and ALL inputs spent, less notes
kept, are shown. -/
def Screen.Tells (b : Nat × Body) : Prop := b.2.eff.txid.run E = some S.tx ∧ b.2.eff.outs = S.clear ∧ b.1 ≤ S.last ∧ b.2.surplus ≤ S.away
def Screen.Pays (a : Acct) (l : List Payee) (g : Page) : Prop := let Has := fun a o => ∃ s ∈ (scan Q a g.b (c.ep g.ht)).run E, o ∈ s
  a.avk.run E = some S.avk ∧ ∃ ks ps, (g.made c).Perm (ks ++ ps) ∧ (ks.filter (0 < ·.1.v)).length ≤ 2 ∧ ps.map (·.1.v) = S.paid.map (·.2.1) ∧
    worth g.spent + amts g.b.eff.ins - worth ks ≤ worth ps + ((S.clear.map (·.2)).sum : Nat) + S.away ∧ l.length = ps.length ∧
    (∀ o ∈ ks, (o.1.v = 0 ∨ Has a o.1) ∧ ∃ j : W, ∃ q ∈ (a.addr j).run E, 2 ^ 128 ≤ j.toNat ∧ q.2.2 = o.1.pk ∧ (a.addr j).log E ⊆ L) ∧
    ∀ y ∈ (ps.zip S.paid).zip l, let o := y.1.1.1; Spelled E L (F y.2.r 7 [num o.v, y.1.2.2.2]) o.rcm ∧ ∀ b j, ∀ k ∈ (page Q b j).run E,
      let e := Q.enc k.2.2.1 y.2.mu; k.1 = y.1.2.1 → Pair E (L ++ (page Q b j).log E) ∨ o.pk = k.2.1 ∧ (Q.dec k.2.2.2 e.1 = some e.2 → Has b o)
/-- EVERY screen is true of what is mined on its signed data; what moves a sound account's note or a safe key's coin has its own press there (a check,
or one of another kind, with no screen here); one name lands once. -/
def Seen : Prop := ∀ Q c E acc bs D N r (as : List Ask) ss, c.Ok → (world c (histFile c) acc bs D N).run E = some r → Extracted r acc bs →
  (as.mapM (check Q c)).run E = some ss → ss.map (·.1) ⊆ r.shown → let L := (world c (histFile c) acc bs D N).log E ++ (as.mapM (check Q c)).log E
  Pair E L ∨ Slip L ∨ Forge L r N.safe ∨ ∃ B, Funds c E L r B ∧
  (∀ z ∈ as.zip ss, ∀ b ∈ r.ch.all, z.1.x = b.2.eff → z.2.2.Tells E b ∧ ∀ g ∈ B, (g.ht, g.b) = b → z.2.2.Pays Q c E L z.2.1.grp.acct z.1.l g) ∧
  (∀ g ∈ B, ∀ a w, Sound N.safe a → Owns r a g w → ∃ p ∈ r.shown, p.eff = g.b.eff ∧ p.grp.acct = a ∧ w ∈ p.words ∧ (a.alg, p.seed.key.1) ∈ N.safe) ∧
  (∀ b ∈ r.ch.all, ∀ i ∈ b.2.eff.ins, (i.alg, i.key) ∈ N.safe → ∃ p ∈ r.shown, p.eff = b.2.eff ∧ i.id ∈ p.grp.ins ∧
    (i.alg, i.key) ∈ p.seed.tks ∧ ∀ z ∈ ss, z.1 = p → z.2.index ≠ none) ∧
  ∀ y ∈ ss, ∀ z ∈ ss, y.2.name = z.2.name → (r.ch.all.filter fun b => b.2.eff.txid.run E ∈ [some y.2.tx, some z.2.tx]).length ≤ 1
/-- avk fixes text, label, kind, and a seed's key; an index is shown for the seed's own account only; a string's pk fixes account and index, so
it is no change address. -/
def Loads : Prop := (∀ E d e y z w, (load d).run E = some y → (load e).run E = some z → y.2.avk.run E = some w → z.2.avk.run E = some w →
    Pair E ((load d).log E ++ (load e).log E ++ y.2.avk.log E ++ z.2.avk.log E) ∨ y.2 = z.2 ∧ (d.text, d.label, d.copy) = (e.text, e.label, e.copy) ∧
    (d.copy = none → d.sd = e.sd) ∧ (d.sd = e.sd → d.kg = e.kg → y.1.key = z.1.key)) ∧
  (∀ Q E d j, ∀ y ∈ (load d).run E, y.1.key ∈ y.2.ks ∧ (∀ i ∈ d.index, y.2 = y.1.acct ∧ i = d.label ∧ i.toNat < 8) ∧ ∀ k ∈ (page Q y.2 j).run E,
    ∀ w ∈ y.2.avk.run E, (address Q d j).run E = some (d.index, w, k.1)) ∧ (∀ Q E d j, (load d).run E = none → (address Q d j).run E = none) ∧
  ∀ Q E a j (b : Acct) i, ∀ q ∈ (b.addr i).run E, (Q.ix (E.H (.wf, [b.vr, 0])) i < Q.g → i.toNat < 2 ^ 128 → ((page Q b i).run E).isSome) ∧
    ∀ k ∈ (page Q a j).run E, q.2.2 = k.2.1 → Pair E ((page Q a j).log E ++ (b.addr i).log E) ∨ b = a ∧ i = j ∧ i.toNat < 2 ^ 128
/-- One pass over the items, on a word and a sum, gives M and away. check is a whole press under the account loaded; coin keys and the marked word are
the device's own; fp, name and last height are what a user compares. -/
def pass (G : Group) : Pg (W × Int) := do G.items.foldlM (fun s y => do
  pure (← links s.1 [← G.link y], s.2 + match y.role with | .spend => (y.o.v : Int) | .out => -y.o.v | .fee => y.fm - y.o.v)) (← h .c0 [], 0)
def Stream : Prop := ∀ Q c E a z, (check Q c a).run E = some z → let x := a.x; let d := a.d
  let Own := fun j k => (tkey d z.1.grp.acct j).run E = some k ∧ k.2.drop 32 = [1, 1, 0] ++ (d.kg (E.H (.wf, [d.sd, 23, d.text, d.label, num k.1]))).1
  (∃ s ∈ (pass z.1.grp).run E, ∃ m ∈ x.m.run E, z.2.M = E.H (.msg, [m, s.1, z.2.avk]) ∧ z.2.away = s.2 + amts x.ins - ((x.outs.map (·.2)).sum : Nat)) ∧
  (∃ y ∈ (load d).run E, ∃ ks, (press { y.1 with tks := ks } true ⟨y.2, a.items, a.ins⟩ x []).run E = some z.1 ∧ ∀ k ∈ ks, ∃ j, Own j k) ∧
  z.2.index = d.index ∧
  (∀ i ∈ z.2.own, d.index ≠ none ∧ ∃ k, Own (E.H (.wf, [0, 18, (x.ins.map (·.id)).headD x.fcw])) k ∧ (owner k).run E = z.2.clear[i]?.map (·.1)) ∧
  (∀ u ∈ a.l.zip z.2.paid, ∀ b, ∀ k ∈ (page Q b u.1.j).run E, (u.1.pk, u.1.ek) = (k.2.1, k.2.2.1) → u.2.1 = k.1) ∧
  (∃ u, ((∃ i ∈ a.items, i.role = .spend ∧ ∃ w ∈ i.o.cm.run E, u = [1, w]) ∨ ∃ i ∈ a.ins, u = [0, i]) ∧
    z.2.name = E.H (.wf, (if d.copy.isNone then E.H (.wf, [d.sd, 24]) else 0) :: 16 :: u)) ∧
  (if x.exp = 0 then x.on else z.2.last ≤ x.exp) ∧ ∀ y ∈ a.items, y.role = .fee → y.em < c.emax ∧ z.2.last < (y.em + 2) * 2 ^ c.lgE
/-- A request on own notes and coins, with outputs, lines, change v and fee f. -/
def wish (a : Ask) (v f : Nat) : Pg Unit := do
  let x := a.x; let y ← load a.d; let ks ← a.js.mapM (tkey a.d y.2); plain y.1 ⟨y.2, a.items, []⟩; let _ ← x.txid
  let _ ← a.own.toList.mapM fun i => do need (x.ins ≠ [] ∧ (← get x.outs[i]?).1 = (← back a.d y.2 x))
  need ((∀ y ∈ a.items, y.role = .spend) ∧ a.coin < a.items.length + a.ins.length ∧ a.ins = x.ins.map (·.id) ∧ v ≤ MAX ∧ f ≤ MAX ∧
    (∀ i ∈ x.ins, a.d.copy.isNone ∧ (i.alg, i.key) ∈ ks) ∧ a.l.length + x.ins.length ≤ 4096 ∧ (∀ u ∈ a.l, u.v ≤ MAX ∧ u.j.toNat < 2 ^ 128) ∧
    (x.on ∨ x.exp ≠ 0 ∧ a.items.length + a.l.length = 0))
/-- For any such request and bound e, a host with no seed completes the bundle, and the device takes it. -/
def Takes : Prop := ∃ K : Kem → Group → List Payee → Nat → Nat → Nat → Pg (List Item × List W × W × Str), ∀ Q c E a v f e, e < c.emax → let x := a.x
  Then E [] (wish a v f)
  (if !x.on then do let _ ← check Q c a else do
    let y ← K Q ⟨(← load a.d).2, a.items, a.ins⟩ a.l v f e
    let _ ← check Q c { a with items := y.1, x := { x with rks := y.2.1, fcw := y.2.2.1, memo := y.2.2.2 } }
    let g := fun (l : List Item) k => (l.filter (·.role = k)).map fun i => (i.o.v, i.o.psi, i.o.rcm, i.own, i.em, i.fm)
    need ((g y.1 .spend).Perm (g a.items .spend) ∧ (y.1.map (·.kept)).sum = v ∧ (g y.1 .fee).map (·.2.2.2.2) = [(e, f)] ∧
      y.1.length ≤ a.items.length + a.l.length + 6)) (2 ^ 24)
/-- ONE run meets Seen and Coined with no break in the log, every press being a check. A sound account spends a coin under a safe key; a scan finds a note
that this made; a second screen spends that note and is mined; a payee finds the value of its line, and the payer its change. -/
def Paid : Prop := ∃ Q E acc bs D N r iss s, ∃ as : List Ask, ∃ ss,
  let L := (world c (histFile c) acc bs D N).log E ++ (as.mapM (check Q c)).log E ++ (coins iss bs N.safe).log E
  let Has := fun a (b : Nat × Body) (P : Note → Prop) => ∃ f ∈ (scan Q a b.2 (c.ep b.1)).run E, ∃ o ∈ f, P o
  (world c (histFile c) acc bs D N).run E = some r ∧ Extracted r acc bs ∧ (as.mapM (check Q c)).run E = some ss ∧ r.shown = ss.map (·.1) ∧
  (coins iss bs N.safe).run E = some s ∧ ¬ Pair E L ∧ ¬ Slip L ∧ ¬ Forge L r N.safe ∧
  ∃ b ∈ r.ch.bodies, ∃ z ∈ ss, z.1.eff = b.2.eff ∧ Sound N.safe z.1.grp.acct ∧ (∃ i ∈ b.2.eff.ins, 0 < i.amt ∧ (i.alg, i.key) ∈ N.safe) ∧
  ∃ b' ∈ r.ch.bodies, ∃ z' ∈ ss, z'.1.eff = b'.2.eff ∧ z'.1.grp.acct = z.1.grp.acct ∧
    Has z.1.grp.acct b (fun o => 0 < o.v ∧ ∃ i ∈ z'.1.grp.items, i.role = .spend ∧ i.o = o) ∧ Has z.1.grp.acct b' (0 < ·.v) ∧
    ∃ y ∈ z'.2.paid, 0 < y.2.1 ∧ ∃ a j, a ≠ z.1.grp.acct ∧ ∃ k ∈ (page Q a j).run E, k.1 = y.1 ∧ ¬ Pair E (L ++ (page Q a j).log E) ∧
      Has a b' fun o => (o.pk, o.v) = (k.2.1, y.2.1)
/-- Takes is met by a request with a note, a coin and a line. -/
def Wished : Prop := ∃ E a v f, (wish a v f).run E = some () ∧ ¬ Pair E ((wish a v f).log E) ∧ a.x.on ∧ a.items ≠ [] ∧ a.ins ≠ [] ∧ a.l ≠ []
/-- load takes any index below 8, and any copy that holds the seed's key beside its part. -/
def Boots : Prop := ∀ (E : Env) (d : Dev), let g := fun t => E.H (.wf, [d.sd, t, d.text, d.label, num d.alg, 1]); (d.copy = none → d.label.toNat < 8) →
  (∀ y ∈ d.copy, y.2.2.length = y.2.1.length ∧ (d.kg (g 19), g 21) ∈ y.2.1.zip y.2.2) → ((load d).run E).isSome
/-- The spend key hashes seed, text, label, scheme, kind; a shared account is its copy's; avk shown is the account's; with no bundle there is no line. -/
def Keyed : Prop := (∀ E d, ∀ y ∈ (load d).run E, y.1.key = d.kg (E.H (.wf, [d.sd, 19, d.text, d.label, num d.alg, num d.copy.isSome.toNat])) ∧
    ∀ z ∈ d.copy, y.2.alg = d.alg ∧ y.2.t = z.1 ∧ y.2.ks = z.2.1) ∧
  ∀ Q c E a, ∀ z ∈ (check Q c a).run E, z.1.grp.acct.avk.run E = some z.2.avk ∧ (a.x.on ∨ z.2.paid = [])
/-- A string's key pair is made by gen from the viewing root; a coin's opening and a seed's vr hold the seed under the hash only. -/
def Drawn : Prop := (∀ Q E b j, ∀ k ∈ (page Q b j).run E, let z := E.H (.wf, [b.vr, 0]); k.2.2 = Q.gen (E.H (.wf, [z, 1, num (Q.ix z j)]))) ∧ ∀ E d,
  (∀ a j, ∀ k ∈ (tkey d a j).run E, ∃ w ∈ a.avk.run E, k = (d.talg, (List.range 32).map (.ofNat <| (E.H (.wf, [a.vr, 17, w, j])).toNat / 256 ^ ·) ++
    [1, 1, 0] ++ (d.kg (E.H (.wf, [d.sd, 23, d.text, d.label, num d.talg]))).1)) ∧
  ∀ y ∈ (load d).run E, y.1.vr = E.H (.wf, [d.sd, 20, d.text, d.label, num d.alg, num d.copy.isSome.toNat])
variable (Hi : Hist) (v : View Hi) (s : Seed) (j : W) (o : Note) (e0 : Nat) (R : W → Nat → W) (th kf : W) (fee em ex : Nat)
/-- A sweep in the default shape (spend, change, fee note worth its cap), from the export alone: items, words, memo; then its new words. -/
def layout : Pg (Item × Item × Item × W × W × W × Str) := do
  let a := s.acct; let ok ← F a.vr 8; let G : Group := ⟨a, [], []⟩
  let m := [0, num (o.v - fee) ^^^ (← F ok 10 [0, num 0]), num fee ^^^ (← F ok 10 [0, num 1]), 1, ← F ok 14 [0], 0, 0, 0, 0, 0, 0, 0].flatMap
    fun w : W => (List.range 32).map (.ofNat <| w.toNat / 256 ^ ·)
  let k : W := (← F ok 9 [0]) ||| 2 ^ 255; let x : Eff := ⟨[], [], [], 0, true, 0, [], 0, m⟩; let i1 : Item := ⟨.spend, o, j, th, 0, 0, 0⟩
  let i2 : Item := ⟨.out, ← record a x 0, k, th, 0, 0, 0⟩; let i3 : Item := ⟨.fee, ← record a x 1, k, 0, kf, em, fee⟩
  pure (i1, i2, i3, (← G.link i1).2, (← G.link i2).2, (← G.link i3).2, m)
def newly (y : Nat) (i2 i3 : Item) (w t : W) : Pg (List W × List W) := do
  let n := i2.o.at t; pure ([← n.cm, ← h .pad [n.rcm, n.pk, num n.v, w]], ← (List.range' (y - 1) 2).mapM fun e => do (← (i3.o.at t).change fee e).cm)
def lands (sg : W → Str) : Pg Unit := do
  let p ← layout s j o th kf fee em; let y := c.ep v.ch.len; let lt := p.2.2.2.1 < p.2.2.2.2.1
  let its := if lt then [p.1, p.2.1, p.2.2.1] else [p.2.1, p.1, p.2.2.1]
  let x : Eff := ⟨[], [], [], ex, true, 0, if lt then [p.2.2.2.1, p.2.2.2.2.1] else [p.2.2.2.2.1, p.2.2.2.1], p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  let n ← newly fee y p.2.1 p.2.2.1 p.2.2.2.2.1 (← x.txid); let _ ← check Q c ⟨d, [], its, [], x, [], 0, none⟩
  if ∃ b ∈ v.ch.bodies, y ≤ c.ep b.1 + 1 ∧ ∃ w ∈ n.1 ++ n.2, w ∈ b.2.words then pure () else
  ready c Hi v [s] ⟨[(⟨s.acct, its, []⟩, [(0, sg (← approval s.acct x (← h .c0 []) (x.links.tail ++ x.links.take 1)))])], x, fee, [], R, fun _ => e0⟩
/-- At any dials an owned note of a single account passes check AND ready (so Live pays it), unless a new word already stands in the window. -/
def Lands : Prop := ∀ Q c Hi E bs v d s j o e0 R th kf fee em ex sg, let p := owned c Hi v s j o e0 R; let q := lands Q c d Hi v s j o e0 R th kf fee em ex sg
  (validate c Hi all bs).run E = some v → (load d).run E = some (s, s.acct) → (∀ m, E.vf s.alg s.key.1 m (sg m)) → 1 ≤ fee ∧ fee ≤ o.v ∧
    c.ep v.ch.len ≤ em ∧ em < c.emax ∧ 6 ≤ c.room ∧ ex < 2 ^ 32 ∧ (ex = 0 ∨ v.ch.len ≤ ex) → p.run E = some () →
  q.run E = some () ∨ Pair E (p.log E ++ q.log E)
/-- Lands is met, and the sweep reaches the test of the signature, so its new words are not on chain. -/
def Landed : Prop := ∃ Q E bs v d s j o e0 R th kf fee em ex sg,
  let p := owned c (histFile c) v s j o e0 R; let q := lands Q c d (histFile c) v s j o e0 R th kf fee em ex sg
  (validate c (histFile c) all bs).run E = some v ∧ (load d).run E = some (s, s.acct) ∧ (∀ m, E.vf s.alg s.key.1 m (sg m)) ∧ (1 ≤ fee ∧ fee ≤ o.v ∧
    c.ep v.ch.len ≤ em ∧ em < c.emax ∧ 6 ≤ c.room ∧ ex < 2 ^ 32 ∧ (ex = 0 ∨ v.ch.len ≤ ex)) ∧ p.run E = some () ∧ ¬ Pair E (p.log E ++ q.log E) ∧
  ∃ m, .sig s.alg s.key.1 m ∈ q.log E
def Screens : Prop := Found histFile ∧ Finds ∧ Seen ∧ Loads ∧ Stream ∧ Takes ∧ Boots ∧ Keyed ∧ Drawn ∧ Lands ∧ Paid .real ∧ Wished ∧ Landed .real
end PrimeDesign
