import LedgerSpec.Statement
/-! Completeness.
CLAIM. Take any chain that passes the validator's own rules (all proofs are accepted, so its words may be malicious). One host program, fixed before the hash,
turns an approved plan into a derivation and a block that is accepted next, regroups stamps and packs blocks, or its log holds a collision (Pair).
SCOPE. Steps have no size cap. That a derivation yields a proof is outside, as are the sizes of circuits, running time, co-payers who prove apart, rival
transactions and relay. No host uses ranges, cross, later walks or the steps from soft on, which only the executable runs exercise. Hosts read the whole
archive, which a pruned validator drops, and fill at most 2 MB. Plans with an action, no input and vBal + fee ≤ 0 are not served, though press signs them.
Tests of version, branch, lock and least height, and the device's refusals of coinless or undated plans, are not among these rules. During the hold the host
uses the last epoch's anchor, which wallets must not do, since it shows a note's age; no statement covers waiting for the hold to end. None chains pay, join
and pack.
BUDGETS. Each host is proved to finish within a budget of logged events beyond those of its hypothesis. The budgets are loose: from 2^46 up at the real
parameters (2^36 at least), times items and epochs (Sweeps: 2^21). Input words are not bounded. That K holds no collision of one fixed hash is not proved.
HYPOTHESES. They mention press, Tx.ok, look and avk. Sweeps and Looks say what these accept (the device accepts more than the specified one), and Heard says
that the device signs what is tested. See also Ready, NfOnly ('unhit') and Unblocked ('new'). Met exhibits a run that meets the hypothesis of
pay, and Witnessed runs for the other clauses; their tests may accept every signature and proof. The block that paid and packed build is judged by a proof
test that accepts just the stamps derived. -/
namespace PrimeDesign
variable (c : Cfg) (Hi : Hist)
def all : W → W → Str → Bool := fun _ _ _ => true
/-- What the host holds: vr, no signing key. Groups, each with signatures and their places; inputs' signatures; R for room; filing epochs. -/
structure Order where (gs : List (Group × List (Nat × Str))) (x : Eff) (fee : Nat) (tsg : List Str) (R : W → Nat → W) (e0 : Note → Nat)
def Order.items (o : Order) : List Item := o.gs.flatMap (·.1.items)
/-- room holds for cm in e0 and for nf_e in each closed epoch e (here: none is the top word). -/
def thin (v : View Hi) (R : W → Nat → W) (k : Look) : Bool := ((k.cm, k.e0) :: k.nfs.zipIdx).all fun x => k.e0 ≤ x.2 ∧ x.2 < c.ep v.ch.len →
  Hi.room ((v.arch.zipIdx.filter (c.ep ·.2 = x.2)).flatMap (·.1.flatMap (·.2))) (R x.1 x.2) x.1
/-- The premises, as a program: devices of distinct accounts approve groups that share out the words; t keys each and all inputs signed;
spent notes are filed and show no nullifier; new words are new; sums, sizes, dates fit; in the hold only older notes move. -/
def ready (v : View Hi) (ss : List Seed) (o : Order) : Pg Unit := do
  let x := o.x; let y := c.ep v.ch.len; let sum := fun p : Item → Bool => ((o.items.filter p).map (·.o.v)).sum
  let ls ← (ss.zip o.gs).mapM fun g => do
    let a := g.2.1.acct; let p ← press g.1 false g.2.1 x []; need ((g.2.2.map (·.1)).Pairwise (· < ·) ∧ g.2.2.length = a.t ∧ p.words ≠ [])
    let _ ← g.2.2.mapM fun k => do Pg.sig a.alg (← get a.ks[k.1]?).1 (← approval a x (← h .c0 []) p.words) k.2 (pure ())
    pure p.words
  let t ← (Tx.mk ⟨x, x.rks.map fun _ => (1, 1), o.fee, 1⟩ o.tsg none).ok
  let old := (← o.gs.mapM fun g => (g.1.items.filter (·.role = .spend)).mapM fun i => do
    let q ← g.1.acct.addr (i.own.getD 0); Held.look (y + 2) ⟨i.o, q.1, q.2.1, o.e0 i.o⟩).flatten
  let new ← ((ls.flatten.zip o.items).filter (·.2.role ≠ .spend)).mapM fun i => let n := i.2.o.at t; if i.2.role = .fee
    then (List.range' (y - 1) 2).mapM fun e => do (← n.change o.fee e).cm else do pure [← n.cm, ← h .pad [n.rcm, n.pk, num n.v, i.1.2]]
  let ws := fun e : Nat => (v.ch.bodies.filter (c.ep ·.1 = e)).flatMap (·.2.words)
  need (x.on ∧ ss.length = o.gs.length ∧ (o.gs.map (·.1.acct)).Nodup ∧ ls.flatten.Perm x.links ∧
    (sum (·.role = .spend) : Int) = sum (·.role ≠ .spend) + x.vb ∧ (old.flatMap (·.nfs) ++ new.flatten).Nodup)
  need ((∀ k ∈ old, k.cm ∈ ws k.e0 ∧ v.ch.bodies.all (!k.hit ·.2)) ∧ ∀ w ∈ new.flatten, w ∉ ws y ++ ws (y - 1))
  need (((v.ch.all.flatMap (·.2.eff.ins) ++ x.ins).map (·.id)).Nodup ∧ y < c.emax ∧ 2 * x.rks.length + 2 ≤ c.room)
  need ((x.rest ++ x.memo ++ x.ins.flatMap TIn.key ++ o.tsg.flatten).length + 96 * (x.rks.length + x.ins.length + x.outs.length) ≤ 1500000)
  need ((x.exp = 0 ∨ v.ch.len ≤ x.exp) ∧ old.all (thin c Hi v o.R) ∧ (∀ i ∈ o.items, i.role = .fee → y ≤ i.em ∧ o.fee ≤ i.fm) ∧
    (c.hold ≤ v.ch.len % 2 ^ c.lgE ∨ 0 < y ∧ ∀ k ∈ old, k.e0 < y))
def stamps (D : Dag Hi) : Pg (List (W × W)) := do pure ((← eval c D).filterMap fun | .stamp a Y => some (a, Y) | _ => none)
/-- Epoch, anchor, transactions (the first carries the stamp, if any has a bundle), proof string. -/
structure Lot where (e : Nat) (a : W) (l : List Tx) (pf : Str)
def Lot.on (u : Lot) : List Body := (u.l.map (·.body)).filter (·.eff.on)
/-- pay: a derivation, and the block for each proof string. join: more nodes, from two stamps (place, anchor, words) to the words k.
pack: the block from lots. -/
structure Host where
  pay : View Hi → Order → Pg (Dag Hi × (Str → Str))
  join : View Hi → Nat → Nat → (Nat × W × List W) → (Nat × W × List W) → List W → Pg (Dag Hi)
  pack : View Hi → List Lot → Pg Str
variable {Hi} (K : Host Hi) (v : View Hi)
def paid (o : Order) (pf : Str) : Pg Unit := do
  let y ← K.pay v o; let got ← stamps c Hi y.1; let v' ← block c Hi (fun a Y q => (a, Y) ∈ got ∧ q = pf) v (y.2 pf)
  need ((v'.ch.all.drop v.ch.all.length).map (fun b => (b.2.eff, b.2.fee)) = [(o.x, o.fee)])
/-- Nodes p.1 and q.1 of D are stamps on canonical lists at anchors of one epoch e; then so is any part k of their words, at an anchor of e. -/
def two (D : Dag Hi) (e : Nat) (p q : Nat × W × List W) (k : List W) : Pg Unit := do
  let obs ← eval c D; let _ ← name c .wd k
  let _ ← [p, q].mapM fun u => match obs[u.1]? with
    | some (Obj.stamp a Y) => do need (a = u.2.1 ∧ Y = (← name c .wd u.2.2) ∧ (e, a) ∈ Hi.seen v.st) | _ => .fail
  need (k ⊆ p.2.2 ++ q.2.2)
def joined (D : Dag Hi) (e : Nat) (p q : Nat × W × List W) (k : List W) : Pg Unit := do
  let got ← stamps c Hi (D ++ (← K.join v e D.length p q k)); let Y ← name c .wd k
  need (∃ s ∈ got, s.2 = Y ∧ (e, s.1) ∈ Hi.seen v.st)
/-- Transactions, with or without bundle, that pass alone, are distinct and new, and fit; live anchors. Then, with a proof for each lot's stamp on its
words, the block of stamped and stripped transactions is taken. -/
def pile (us : List Lot) : Pg Unit := do
  let l := us.flatMap (·.l); let ids ← l.mapM (·.ok); let y := c.ep v.ch.len; let ws : List W := us.flatMap (·.on.flatMap (·.words))
  need (ids.Nodup ∧ y ≤ c.emax ∧ ws.Nodup ∧ (us.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj)
  let _ ← us.mapM fun u => do
    need (u.on = [] ∨ (u.l.take 1).any (·.body.eff.on) ∧ (u.e, u.a) ∈ Hi.seen v.st ∧ c.names v.ch.len u.e ∧ (u.on.flatMap (·.words)).length < c.room)
    need ((u.on.flatMap (·.eff.rks)).Nodup ∧ (u.on.map fun b => (b.eff.fcw, b.fee)).Nodup ∧ ∀ b ∈ u.on, 2 * b.pairs.length + 2 ≤ c.room)
  let old : List W := (v.ch.bodies.filter (y ≤ c.ep ·.1 + 1)).flatMap (·.2.words); need (∀ w ∈ old, w ∉ ws)
  need ((v.ch.all.flatMap (·.2.eff.ins) ++ l.flatMap fun t : Tx => t.body.eff.ins).map TIn.id).Nodup
  need (∀ t ∈ l, let x := t.body.eff; (x.on ∨ t.body.chg = 0) ∧ (x.exp = 0 ∨ v.ch.len ≤ x.exp))
  need ((l.map fun t => let x := t.body.eff; (x.rest ++ x.memo ++ x.ins.flatMap TIn.key ++ t.sigs.flatten).length +
    96 * (x.rks.length + x.ins.length + x.outs.length + 2)).sum + (us.map (·.pf.length + 96)).sum ≤ 1999000)
def packed (us : List Lot) : Pg Unit := do
  let ys ← us.mapM fun u => do pure (u.a, ← name c .wd (sorted (← u.on.mapM (·.word c u.e))), u.pf)
  let v' ← block c Hi (fun a Y q => (a, Y, q) ∈ ys) v (← K.pack v us)
  need ((v'.ch.all.drop v.ch.all.length).map (·.2) = us.flatMap (·.l.map (·.body)))
/-- After p, q runs or the logs show a pair; q adds at most n calls. -/
def Then (E : Env) (L : List Ev) (p q : Pg Unit) (n : Nat) : Prop := p.run E = some () →
  (q.log E).length ≤ (p.log E).length + n ∧ (q.run E = some () ∨ Pair E (L ++ p.log E ++ q.log E))
def Live (hist : Cfg → Hist) : Prop := ∃ K : ∀ c, Host (hist c), ∀ c E bs v, c.Ok → (validate c (hist c) all bs).run E = some v →
  let L := (validate c (hist c) all bs).log E
  let n := 2 ^ (c.cb + c.cd + 20) * ((v.arch.flatMap (·.flatMap (·.2))).length + v.ch.len + 2 ^ 16)
  (∀ s o pf, pf.length ≤ 400000 → Then E L (ready c _ v s o) (paid c (K c) v o pf) (n * o.items.length * (v.ch.len / 2 ^ c.lgE + 2))) ∧
  (∀ D e p q k, Then E L (two c v D e p q k) (joined c (K c) v D e p q k) n) ∧
  (∀ us, Then E L (pile c v us) (packed c (K c) v us) n) ∧
  (c.ep v.ch.len ≤ c.emax → ((block c _ (fun _ _ _ => false) v [0]).run E).isSome)
/-- Any roster with the seed's key, any notes. like: equal but for the pk of own notes, which K fills in. -/
def plain (s : Seed) (G : Group) : Pg Unit := do
  let a := G.acct
  need (a.alg = s.alg ∧ a.alg < 256 ∧ s.key ∈ a.ks ∧ 1 ≤ a.t ∧ a.t ≤ a.ks.length ∧ a.ks.length ≤ 16 ∧ (a.ks.map (·.1)).Nodup ∧ (a.ks.map (·.2)).Nodup ∧
    ∀ k ∈ a.ks, k.1.length = 32)
  need (G.items.length ≤ 4096 ∧ (G.items.map (·.theta)).Nodup ∧ ∀ i ∈ G.items, i.o.v ≤ MAX ∧ (i.role = .spend → i.own ≠ none) ∧
    (i.role = .fee → i.em < 2 ^ 64 ∧ i.fm ≤ i.o.v ∧ (i.own = none → i.fm = i.o.v)))
def like (l l' : List Item) : Pg Unit :=
  let f : Item → Item := fun i => if i.own = none then i else { i with o := { i.o with pk := 0 } }; need (l.map f = l'.map f)
/-- One fee note, in any transaction whose inputs are all own and that pays its outputs: K also gives rks and fcw; the device takes that whole, and
the transaction rules take it with the replies of a signer that is correct for the seed's keys. -/
def mine (s : Seed) (G : Group) (x : Eff) (fee : Nat) : Pg Unit := do
  plain s G; need ((G.items.filter (·.role = .fee)).length = 1 ∧ G.ins = x.ins.map (·.id))
  need (x.on ∧ x.exp < 2 ^ 32 ∧ x.vb.natAbs ≤ MAX ∧ fee ≤ MAX ∧ (G.items.length = 1 → x.vb = 0) ∧ x.ins.length ≤ 4096 ∧
    (∀ i ∈ x.ins, G.acct = s.acct ∧ (i.alg, i.key) ∈ s.tks ∧ i.amt ≤ MAX ∧ i.alg < 256) ∧
    (∀ o ∈ x.outs, o.2 ≤ MAX) ∧ (x.ins = [] → 0 < x.vb + fee ∨ G.items.length = 1 ∧ x.outs = []) ∧
    ((x.outs.map (·.2)).sum : Nat) ≤ amts x.ins + x.vb + fee)
def swept (plan : Pg (List Item × List W × W)) (sg : Nat × Str × W → Str) (s : Seed) (G : Group) (x : Eff) (fee : Nat) : Pg Unit := do
  let y ← plan; let x := { x with rks := y.2.1, fcw := y.2.2 }
  let p ← press s true { G with items := y.1 } x []; let _ ← (Tx.mk ⟨x, x.rks.map fun _ => (1, 1), fee, 1⟩ (p.signed.tail.map sg) none).ok
  like y.1 G.items
/-- Joint: beside any foreign words and inputs, some opened, one fcw at most; or no bundle, all inputs own, outputs paid: then Tx.ok takes it too. -/
def part (s : Seed) (G : Group) (x : Eff) (seen : List Act) (far : List Far) : Pg Unit := do
  let n := (G.items.filter (·.role = .fee)).length; plain s G
  need (x.exp < 2 ^ 32 ∧ x.vb.natAbs ≤ MAX ∧ (x.rks = [] → x.vb = 0) ∧ (∀ i ∈ x.ins, i.amt ≤ MAX ∧ i.alg < 256) ∧ (∀ o ∈ x.outs, o.2 ≤ MAX) ∧
    x.ins.length + seen.length + far.length ≤ 4096 ∧ n + (far.filter (·.fee)).length ≤ 1 ∧ ∀ y ∈ seen, y.spend = false ∧ y.o.v ≤ MAX)
  need ((G.items.map (·.theta) ++ seen.map (·.theta) ++ far.map (·.a)).Nodup ∧ G.ins ⊆ x.ins.map (·.id) ∧
    (∀ y ∈ far, y.fm ≤ y.w ∧ y.w ≤ MAX ∧ y.em < 2 ^ 64) ∧
    (∀ i ∈ x.pick G.ins, G.acct = s.acct ∧ (i.alg, i.key) ∈ s.tks) ∧ if x.on then G.ins = [] ∨ n = 1 else G.items = [] ∧ seen.length + far.length = 0 ∧
      x.rks = [] ∧ x.fcw = 0 ∧ x.memo = [] ∧ x.pick G.ins = x.ins ∧ ((x.outs.map (·.2)).sum : Nat) ≤ amts x.ins ∧ (x.ins = [] → x.outs = []))
def took (plan : Pg (List Item × List W × W)) (sg : Nat × Str × W → Str) (s : Seed) (G : Group) (x : Eff) (seen : List Act) (far : List Far) : Pg Unit := do
  let y ← plan; let gs ← far.mapM (·.link); let fs ← seen.mapM fun a => rkOut a.theta a.o.rcm a.o.pk a.o.v a.au
  let fcw := if G.items.any (·.role = .fee) then y.2.2 else ((gs.find? (·.1)).getD (true, x.fcw)).2
  let p ← press s false { G with items := y.1 } { x with rks := y.2.1 ++ fs ++ (gs.filter (!·.1)).map (·.2) ++ x.rks, fcw } seen far
  like y.1 G.items; if x.on then pure () else do let _ ← (Tx.mk ⟨x, [], 0, 0⟩ (p.signed.tail.map sg) none).ok
def Sweeps : Prop := ∃ K : Group → Pg (List Item × List W × W), ∀ E sg s G x, (∀ k ∈ s.tks, ∀ m, E.vf k.1 k.2 m (sg (k.1, k.2, m))) →
  (∀ fee, Then E [] (mine s G x fee) (swept (K G) sg s G x fee) (2 ^ 21)) ∧
  ∀ seen far, Then E [] (part s G x seen far) (took (K G) sg s G x seen far) (2 ^ 21)
def Heard : Prop := ∀ E s wh G x seen far p, (press s wh G x seen far).run E = some p →
  (∀ M, (do approval G.acct x (← h .c0 []) p.words : Pg W).run E = some M → (G.acct.alg, s.key.1, M) ∈ p.signed) ∧
  ∀ m, x.m.run E = some m → ∀ i ∈ x.pick G.ins, (i.alg, i.key, E.H (.tsig, [m, i.id])) ∈ p.signed
def Looks : Prop := ∀ E n (x : Held), x.o.v ≤ MAX → x.o.pk = E.H (.pk, [x.ak, x.nk]) → ((x.look n).run E).isSome
def Starts (hist : Cfg → Hist) : Prop := ∀ c E, c.Ok → ((validate c (hist c) all []).run E).isSome
/-- The premises are met, with no pair in the log, by a run at the dials c: value enters by an input, a note of a sound account of two keys is spent two epochs
after its filing, a stripped bundle is mined, and a further spend is ready. -/
def Met (c : Cfg) (hist : Cfg → Hist) : Prop := ∃ E acc bs D N r v ss o, let L := (world c (hist c) acc bs D N).log E
  (world c (hist c) acc bs D N).run E = some r ∧ Extracted r acc bs ∧ ¬ Pair E L ∧ ¬ Slip L ∧ ¬ Forge L r N.safe ∧ 0 < r.ch.pool ∧
  (∃ b ∈ r.ch.bodies, b.2.eff.ins ≠ [] ∧ b.2.eff.vb < 0) ∧ (∃ t ∈ mined bs, t.2.body.eff.on ∧ t.2.stamp.isNone) ∧
  (∃ x ∈ r.looks, ∃ a, (a, x.o.pk) ∈ r.pks ∧ a.t = 2 ∧ Sound N.safe a ∧ 0 < x.o.v ∧ x.filed c r ∧ ∃ b ∈ r.ch.bodies, x.hit b.2 ∧ x.e0 + 2 ≤ c.ep b.1) ∧
  (validate c (hist c) all bs).run E = some v ∧ (ready c _ v ss o).run E = some () ∧
  ¬ Pair E ((validate c (hist c) all bs).log E ++ (ready c _ v ss o).log E) ∧ ∃ i ∈ o.items, i.role = .spend
end PrimeDesign
