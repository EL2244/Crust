import LedgerSpec.Derivations
import LedgerSpec.Device
/-! Funds and authority, on WITNESSES. No chance, time or security level is stated.
LIMITS. ASSUMED: an EXTRACTOR, run on the provers' programs, hands over in time, with no seed and no new press, a finite derivation D by the steps of each
stamp taken (Extracted; that some D exists is free by counting and says nothing; no extractor is in Lean); circuits enforce steps, types, ranges, set tests
and the framing of calls, a fused step being a DAG of rows inside one proof (the link to circuits covers a part). No break is bounded. Colliding calls exist by
counting, so the claim means something only for inputs that a program made. H stands for all hashes at once, and may be set apart on calls that no circuit,
node or device makes; collisions inside vf (long keys) count as Forge. N lists ALL presses of safe keys up to the last block, and each must be one that
press takes (rosters packed from place 0, ranges); a safe key signs in press alone. More nodes or names add calls or void the run. Shown is a
record, not a screen. A roster is the host's word: claims are on the account whose avk was shown, and on its NAMED addresses. With t keys lost no
screen need exist. Kept means paid to the account's address with the shown opening, not that the owner finds it. A seen output is no credit:
two payers may see it, it is made and charged once, the user's other account may keep it. Opening an fcw hands out its pk and rcm. An approval lands at any
time up to its bound or expiry, for ever if both are far; a press with no own or opened fcw sees no bound. A held approval may name a note that a later
transaction makes, or one mined again after a fork; sweeping known notes does not cancel it; rival helps only a user who compares names of inputs. A txid
with no action, input or output may recur (fcw alone: once an anchor epoch up to its bound). An output's rk and pad, or an fcw, may recur under two presses, so
a retry on other notes pays twice. That no other txid and no note recurs rests on the two validator rules stated last below AND on input ids never recurring,
which validate tests over the whole chain (a coin set may replace that). Transparent inputs are taken as transactions state them, so issuance is unbounded here (Coined bounds it). The fee field is no
payment: miners are due inputs + vBal + fee - outputs. Sums are over Z. clear and half of dated restate tests of the validator. One omits nk, theta, pad,
e0, e and the fee note's au, em. Rules that refuse all meet Safe: see Live, Met, Ready. The validator caps stamps and needs an input or vBal + fee > 0;
32-byte keys, Cfg.Ok and one shape of file narrow the claims; a cap on words and a refusal of undated or coinless presses would only narrow the rules.
OUTSIDE: headers, forks, relay; extensions (new rows or dials, another txid, parser or bundle word); faulty keys, faults,
privacy, quantum parties, any implementation.
CLAIM. Safe: if the validator takes a chain from genesis and an extractor hands over D that meets Extracted, then supply, single spending, what screens
showed and authority hold, or the log of that one run shows a break. Apply it to each prefix of a chain. -/
namespace PrimeDesign
variable (c : Cfg) (Hi : Hist) (E : Env)
/-! ## What is named beside the chain -/
/-- mk of the note o, whose pk opens on (ak, nk). -/
def master (o : Note) (ak nk : W) : Pg W := do need (o.pk = (← h .pk [ak, nk])); mkey o nk (← o.cm)
/-- A note as its holder names it, with the epoch of its filing; look gives cm and the nullifiers of the epochs below n. -/
structure Held where (o : Note) (ak nk : W) (e0 : Nat)
structure Look extends Held where (cm : W) (nfs : List W)
def Held.look (n : Nat) (x : Held) : Pg Look := do
  need (x.o.v ≤ MAX); pure ⟨x, ← x.o.cm, ← (List.range n).mapM (nf (← master x.o x.ak x.nk))⟩
/-- All presses of devices; keys that sign by presses only; addresses; filings. -/
structure Named where (presses : List (Seed × Bool × Group × Eff × List Act × List Far)) (safe : List (Nat × Str)) (addrs : List (Acct × W)) (held : List Held)
structure Res where (ch : Chain) (owed got : List (W × W)) (shown : List Shown) (pks : List (Acct × W)) (looks : List Look)
/-- One program, one log: the validator on bytes, the derivation, the devices, the calls that spell what is named. -/
def world (acc : W → W → Str → Bool) (bs : List Str) (D : Dag Hi) (N : Named) : Pg Res := do
  let v ← validate c Hi acc bs
  let obs ← eval c D
  let shown ← N.presses.mapM fun p => press p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  let pks ← N.addrs.mapM fun x => do pure (x.1, (← x.1.addr x.2).2.2)
  pure ⟨v.ch, v.owed, obs.filterMap fun | .stamp a Y => some (a, Y) | _ => none, shown,
    pks ++ shown.flatMap fun p => (p.grp.items.filter (·.own ≠ none)).map fun y => (p.grp.acct, y.o.pk), ← N.held.mapM (·.look (c.ep v.ch.len + 2))⟩
variable (L : List Ev) (r : Res) (safe : List (Nat × Str))
/-- The transactions in the bytes, with heights. THE HYPOTHESIS: a stamp owed, if acc takes a proof on the chain for it, is in the D handed over. -/
def mined (bs : List Str) : List (Nat × Tx) := bs.zipIdx.flatMap fun b => ((parse b.1).getD []).map (b.2, ·)
def Extracted (acc : W → W → Str → Bool) (bs : List Str) : Prop :=
  ∀ s ∈ r.owed, ∀ t ∈ mined bs, ∀ z ∈ t.2.stamp, acc s.1 s.2 z.proof → s ∈ r.got
/-- The breaks. Two logged calls with one output, or one with output 0; a test by coins passed on unequal multisets; a signature passed under a safe key
on a message that no press signed. -/
def Pair : Prop := ∃ x, .call x ∈ L ∧ (E.H x = 0 ∨ ∃ y, .call y ∈ L ∧ x ≠ y ∧ E.H x = E.H y)
def Slip : Prop := ∃ l l', .same l l' ∈ L ∧ ¬ l.Perm l'
def Forge : Prop := ∃ a k m, .sig a k m ∈ L ∧ (a, k) ∈ safe ∧ ∀ p ∈ r.shown, (a, k, m) ∉ p.signed
/-- p gives x, on calls that are all in the log. -/
def Spelled {α : Type} (p : Pg α) (x : α) : Prop := p.run E = some x ∧ p.log E ⊆ L

/-! ## The pages: what each mined bundle opens to -/
structure Line extends Act where (nk : W) (e0 e : Nat) (pad : List W)
def Line.pair (y : Line) : Pg (W × W) :=
  if y.spend then do let mk ← master y.o y.au y.nk; pure (← nf mk y.e, ← nf mk (y.e + 1)) else do pure (← y.o.cm, ← h .pad y.pad)
structure Page where (ht : Nat) (b : Body) (lines : List Line) (cap : Note) (au : W) (e : Nat) (chg : Note) (em fm : Nat) (t : W)
/-- Filings: note and epoch. -/
def Page.spent (g : Page) : List (Note × Nat) := (g.lines.filter (·.spend)).map fun y => (y.o, y.e0)
def Page.made (g : Page) : List (Note × Nat) := (g.chg :: (g.lines.filter (!·.spend)).map (·.o)).map (·, c.ep g.ht)
def worth (l : List (Note × Nat)) : Int := ((l.map (·.1.v)).sum : Nat)
def amts (l : List TIn) : Int := ((l.map (·.amt)).sum : Nat)
/-- Every word of the body opens; new notes carry the txid; a pad hashes its note and rk; the fee is under its cap; spends and change are of one epoch, this or the last;
the bundle balances over the integers. -/
def Page.ok (g : Page) : Pg Unit := do
  need (g.b.eff.rks = (← g.lines.mapM (·.rk)) ∧ g.b.pairs.map asc = (← g.lines.mapM (·.pair)).map asc ∧ g.b.eff.fcw =
    (← g.cap.fcw g.au g.em g.fm) ∧ g.chg = (← g.cap.change g.b.fee g.e) ∧ g.b.chg = (← g.chg.cm) ∧ g.b.fee ≤ g.fm ∧ g.cap.v ≤ MAX ∧
    (∀ y ∈ g.lines, y.spend → y.e = g.e) ∧ g.e ≤ c.ep g.ht ∧ c.ep g.ht ≤ g.e + 1 ∧ g.e ≤ g.em ∧
    g.t = (← g.b.eff.txid) ∧ (∀ x ∈ g.made c, x.1.psi = g.t) ∧
    (∀ y ∈ g.b.eff.rks.zip g.lines, y.2.spend ∨ y.2.pad = [y.2.o.rcm, y.2.o.pk, num y.2.o.v, y.1]) ∧
    worth g.spent = worth (g.made c) + g.b.eff.vb + g.b.fee)
variable (B : List Page)
def Look.id (x : Look) : Note × Nat := (x.o, x.e0)
def Look.filed (x : Look) : Bool := r.ch.bodies.any fun b => c.ep b.1 = x.e0 ∧ x.cm ∈ b.2.words
def Look.hit (x : Look) (b : Body) : Bool := b.words.any (· ∈ x.nfs)
/-- once: no note is made or spent twice, and each spent one was made in an earlier block. -/
structure Funds : Prop where
  pagesOk : B.map (fun g => (g.ht, g.b)) = r.ch.bodies ∧ ∀ g ∈ B, Spelled E L (g.ok c) ()
  once : ((B.flatMap (·.made c)).map (·.1)).Nodup ∧ ((B.flatMap (·.spent)).map (·.1)).Nodup ∧
    ∀ g ∈ B, ∀ x ∈ g.spent, ∃ g' ∈ B, g'.ht < g.ht ∧ x ∈ g'.made c
  pool : r.ch.pool = worth (B.flatMap (·.made c)) - worth (B.flatMap (·.spent)) ∧ 0 ≤ r.ch.pool
  /-- No transaction pays out more than its inputs and its bundle give; no input serves twice. -/
  clear : (∀ b ∈ r.ch.all, ((b.2.eff.outs.map (·.2)).sum : Nat) ≤ amts b.2.eff.ins + if b.2.eff.on then b.2.eff.vb + b.2.fee else 0) ∧
    (r.ch.all.flatMap fun b => b.2.eff.ins.map (·.id)).Nodup
  /-- Nothing is mined past its expiry. No change word recurs, so no proved form is mined twice. -/
  dated : (∀ b ∈ r.ch.all, b.2.eff.exp = 0 ∨ b.1 ≤ b.2.eff.exp) ∧ (r.ch.bodies.map (·.2.chg)).Nodup
  /-- On words alone: named filings that show no nullifier are covered by the pool. -/
  sup : worth ((r.looks.filter fun x => x.filed c r ∧ r.ch.bodies.all (!x.hit ·.2)).map (·.id)).eraseDups ≤ r.ch.pool
  /-- The pages agree with holders. A cm is a word of one bundle at most; a shown nullifier is a spend of this note. -/
  named : ∀ x ∈ r.looks, (x.filed c r ↔ x.id ∈ B.flatMap (·.made c)) ∧ (r.ch.bodies.filter (x.cm ∈ ·.2.words)).length ≤ 1 ∧
    ∀ g ∈ B, x.hit g.b ↔ x.o ∈ g.spent.map (·.1)
  /-- On words alone: one action at most shows a nullifier of a note; only a txid with no action, input or output recurs. -/
  dbl : ∀ x ∈ r.looks, ((r.ch.bodies.flatMap (·.2.pairs)).filter fun p => p.1 ∈ x.nfs ∨ p.2 ∈ x.nfs).length ≤ 1
  fresh : r.ch.all.Pairwise fun x y => x.2.eff.txid.run E = y.2.eff.txid.run E → x.2.eff.rks = [] ∧ x.2.eff.ins = [] ∧ x.2.eff.outs = []
  /-- The fee note, less the fee, goes to its own pk. -/
  change : ∀ g ∈ B, g.chg.pk = g.cap.pk ∧ g.chg.v + g.b.fee = g.cap.v
  /-- The cm of every note made, named or not, is published once: one bundle shows it, and no bundle shows a word twice. -/
  sole : (∀ g ∈ B, ∀ x ∈ g.made c, ∀ w ∈ x.1.cm.run E, (r.ch.bodies.filter (w ∈ ·.2.words)).length = 1) ∧ ∀ b ∈ r.ch.bodies, b.2.words.Nodup
/-- Where the word w is mined, it opens on this kind and note (a new one at that txid). -/
def Page.Has (g : Page) (w : W) (spend : Bool) (o : Note) : Prop :=
  ∀ y ∈ g.b.eff.rks.zip g.lines, y.1 = w → y.2.spend = spend ∧ y.2.o = if spend then o else o.at g.t
/-- What a screen showed of a word is what the word does; the txid fixes all words; own notes are at own addresses; a word has one account,
and fcw one list of own inputs. -/
structure Kept : Prop where
  items : ∀ p ∈ r.shown, ∀ g ∈ B, (∀ x ∈ p.words.zip p.grp.items,
    if x.2.role = .fee then x.1.2 = g.b.eff.fcw → g.cap = x.2.o.at g.t ∧ g.fm = x.2.fm else g.Has x.1.2 (x.2.role = .spend) x.2.o) ∧
    ∀ x ∈ p.seen, g.Has x.2 x.1.spend x.1.o
  txid : ∀ p ∈ r.shown, ∀ b ∈ r.ch.all, p.eff.txid.run E = b.2.eff.txid.run E →
    { p.eff with ins := [] } = { b.2.eff with ins := [] } ∧ p.eff.ins.map (·.id) = b.2.eff.ins.map (·.id)
  own : ∀ p ∈ r.shown, ∀ y ∈ p.grp.items, ∀ j ∈ y.own, ((p.grp.acct.addr j).run E).map (·.2.2) = some y.o.pk
  apart : ∀ p ∈ r.shown, ∀ q ∈ r.shown, ∀ w ∈ p.words, w ∈ q.words → p.grp.acct = q.grp.acct ∧ (w.1 → p.grp.ins = q.grp.ins)
  /-- An approval of an action, input or output lands once at most; so does one of all whose screens share a spent note or an own input. -/
  single : ∀ p ∈ r.shown, p.eff.rks ≠ [] ∨ p.eff.ins ≠ [] ∨ p.eff.outs ≠ [] → (r.ch.all.filter (·.2.eff = p.eff)).length ≤ 1
  rival : ∀ p ∈ r.shown, ∀ q ∈ r.shown, (∃ i ∈ p.grp.ins, i ∈ q.grp.ins) ∨ (∃ y ∈ p.grp.items, ∃ u ∈ q.grp.items,
    y.role = .spend ∧ u.role = .spend ∧ y.o = u.o) → (r.ch.all.filter fun b => b.2.eff = p.eff ∨ b.2.eff = q.eff).length ≤ 1
  /-- The rest shown with fcw is what foreign words take, plus vBal and own inputs less transparent outputs (with no foreign part: fee beyond the cap). -/
  rest : ∀ p ∈ r.shown, ∀ g ∈ B, let x := g.b.eff; p.eff = x → (true, x.fcw) ∈ p.words → p.grp.rest x =
    (((x.rks.zip g.lines).filter fun y => (false, y.1) ∉ p.words).map fun y => if y.2.spend then -(y.2.o.v : Int) else y.2.o.v).sum +
      x.vb + amts (x.pick p.grp.ins) - ((x.outs.map (·.2)).sum : Nat)
  /-- All outputs on one screen, own or foreign, are made, each on its own. With no bundle the screen counts all inputs and all outputs. -/
  seen : ∀ p ∈ r.shown, (∀ g ∈ B, p.eff = g.b.eff → let o := p.seen.map (·.1.o.at g.t) ++ (p.grp.items.filter (·.role = .out)).map (·.o.at g.t)
    o.Nodup ∧ o ⊆ (g.made c).tail.map (·.1)) ∧
    (p.eff.on = false → p.grp.out p.eff = amts p.eff.ins ∧ p.grp.rest p.eff = amts p.eff.ins - ((p.eff.outs.map (·.2)).sum : Nat))
  /-- A foreign fee note shown is the fee note. With no word unopened, the fee note was shown and the outputs shown are ALL others of the bundle. -/
  far : ∀ p ∈ r.shown, ∀ g ∈ B, p.eff = g.b.eff → (∀ y ∈ p.far, y.1.fee → g.cap = ⟨y.1.a, y.1.w, g.t, y.1.b⟩ ∧ g.fm = y.1.fm) ∧
    (p.eff.links ⊆ p.words ++ p.seen.map (false, ·.2) ++ p.far.map (·.2) → ((∃ y ∈ p.grp.items, y.role = .fee) ∨ ∃ y ∈ p.far, y.1.fee) ∧
      ((g.made c).tail.map (·.1)).Perm (p.seen.map (·.1.o.at g.t) ++ (p.grp.items.filter (·.role = .out)).map (·.o.at g.t)))
  /-- A fcw shown, own or opened, is mined at most one epoch past its bound. -/
  cancel : ∀ p ∈ r.shown, ∀ g ∈ B, (∀ x ∈ p.words.zip p.grp.items, x.1 = (true, g.b.eff.fcw) → c.ep g.ht ≤ x.2.em + 1) ∧
    ∀ y ∈ p.far, y.2 = (true, g.b.eff.fcw) → c.ep g.ht ≤ y.1.em + 1
  /-- Mode whole: the bundle spends and makes exactly the notes shown, and the miner takes rest + fee + foreign inputs. -/
  whole : ∀ p ∈ r.shown, ∀ g ∈ B, let x := g.b.eff; let o := fun k => (p.grp.items.filter (·.role = k)).map (·.o); p.whole → p.eff = x →
    (g.spent.map (·.1)).Perm (o .spend) ∧ ((g.made c).tail.map (·.1)).Perm ((o .out).map (·.at g.t)) ∧ (o .fee).map (·.at g.t) = [g.cap] ∧
    amts (x.pick p.grp.ins) + x.vb - ((x.outs.map (·.2)).sum : Nat) = p.grp.rest x
  /-- A fee note shown pays its pk what the screen kept, plus the cap less the fee, and no more. -/
  fold : ∀ p ∈ r.shown, ∀ g ∈ B, ∀ x ∈ p.words.zip p.grp.items, x.1 = (true, g.b.eff.fcw) →
    g.chg.pk = x.2.o.pk ∧ g.b.fee ≤ x.2.fm ∧ g.chg.v + g.b.fee = x.2.kept + x.2.fm
/-- The word w of page g is account a's: it spends a note of one of a's NAMED addresses (pks), or a device made it for a. -/
def Owns (a : Acct) (g : Page) (w : Link) : Prop := (∃ y ∈ g.b.eff.rks.zip g.lines, y.2.spend ∧ (a, y.2.o.pk) ∈ r.pks ∧ w = (false, y.1)) ∨
  ∃ p ∈ r.shown, p.grp.acct = a ∧ w ∈ p.words ∧ w ∈ g.b.eff.links
/-- t distinct keys of a signed ONE message on transaction x and the words l; each safe one by a press on just these. -/
def Signed (a : Acct) (x : Eff) (l : List Link) : Prop := ∃ M s, Spelled E L (do approval a x (← h .c0 []) l) M ∧ List.Sublist s a.ks ∧
  s.length = a.t ∧ s ≠ [] ∧ (s.map (·.1)).Nodup ∧ ∀ k ∈ s, .sig a.alg k.1 M ∈ L ∧ ((a.alg, k.1) ∈ safe →
    ∃ p ∈ r.shown, (a.alg, k.1, M) ∈ p.signed ∧ k = p.seed.key ∧ p.grp.acct = a ∧ p.eff = x ∧ p.words = l)
/-- Fewer than t keys are lost. What leaves a in g's transaction: notes, and inputs listed in any press; only notes kept in G come back. -/
def Sound (a : Acct) : Prop := (a.ks.filter fun k => (a.alg, k.1) ∉ safe).length < a.t
def lost (a : Acct) (g : Page) (G : Group) : Int := worth (g.spent.filter fun x => (a, x.1.pk) ∈ r.pks) +
  amts (g.b.eff.pick ((r.shown.filter fun p => p.grp.acct = a ∧ p.eff = g.b.eff).flatMap (·.grp.ins))) -
  worth ((g.made c).tail.filter fun x => ∃ y ∈ G.items, y.role = .out ∧ y.own ≠ none ∧ y.o.at g.t = x.1) -
  if ∃ y ∈ G.items, y.role = .fee ∧ y.own ≠ none ∧ y.o.at g.t = g.cap then g.chg.v else 0
structure Auth : Prop where
  /-- ONE list, signed by a, holds all of a's words in a bundle; a sound account has a screen on it; any such screen showed as leaving at least
  what left. Other presses on the transaction add no loss and no payment. -/
  used : ∀ g ∈ B, ∀ a, let All := fun l => ∀ w, Owns r a g w → w ∈ l
    let On := fun p : Shown => p ∈ r.shown ∧ p.grp.acct = a ∧ p.eff = g.b.eff
    (∀ w, Owns r a g w → ∃ l, All l ∧ l ⊆ g.b.eff.links ∧ Signed E L r safe a g.b.eff l ∧ (Sound safe a → ∃ p, On p ∧ p.words = l)) ∧
    ∀ p, On p → All p.words → lost c r a g p.grp ≤ p.grp.out p.eff
  /-- An input under a safe key was listed in a press on this transaction, under the seed's own account, that showed the transparent outputs;
  it is foreign to no such press. -/
  inputs : ∀ b ∈ r.ch.all, ∀ i ∈ b.2.eff.ins, (i.alg, i.key) ∈ safe → ∃ p ∈ r.shown, p.eff = b.2.eff ∧ i.id ∈ p.grp.ins ∧
    (i.alg, i.key) ∈ p.seed.tks ∧ p.grp.acct = p.seed.acct ∧ (p.eff.on → (true, p.eff.fcw) ∈ p.words) ∧
    ∀ q ∈ r.shown, q.eff = p.eff → (q.eff.on → (true, q.eff.fcw) ∈ q.words) → i.id ∈ q.grp.ins
  /-- A whole screen is exact, but for the fee left under an own cap. -/
  tight : ∀ g ∈ B, ∀ p ∈ r.shown, p.whole → p.eff = g.b.eff → p.grp.out p.eff =
    lost c r p.grp.acct g p.grp + if ∃ y ∈ p.grp.items, y.role = .fee ∧ y.own ≠ none then (g.fm - g.b.fee : Int) else 0
def Safe (hist : Cfg → Hist) : Prop := ∀ c E acc bs D N r, c.Ok → (world c (hist c) acc bs D N).run E = some r → Extracted r acc bs →
  let L := (world c (hist c) acc bs D N).log E
  r.ch.all = (mined bs).map (fun t => (t.1, t.2.body)) ∧
  (Pair E L ∨ Slip L ∨ ∃ B, Funds c E L r B ∧ Kept c E r B ∧ (Forge L r N.safe ∨ Auth c E L r N.safe B))
/-- With no break, a body opens one way. -/
def One : Prop := ∀ c E L (g g' : Page), g.b = g'.b → Spelled E L (g.ok c) () → Spelled E L (g'.ok c) () → Pair E L ∨ Slip L ∨
  let f := fun y : Line => (y.spend, y.o, y.au); g.lines.map f = g'.lines.map f ∧ g.cap = g'.cap ∧ g.chg = g'.chg ∧ g.fm = g'.fm
/-- m fixes all signed data, the txid too. -/
def Fixes : Prop := ∀ E (x y : Eff) m, x.m.run E = some m → y.m.run E = some m → Pair E (x.m.log E ++ y.m.log E) ∨ x = y
end PrimeDesign
