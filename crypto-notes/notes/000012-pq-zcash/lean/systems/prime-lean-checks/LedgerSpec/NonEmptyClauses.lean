import LedgerSpec.LaterKeys
import LedgerSpec.CoinSet
import LedgerSpec.TickHistory
/-! Statements that keep the others from being vacuous.
Ready: at any valid parameters, if a note is owned (which needs room ≥ 4 and an epoch left), then its sweep meets the hypothesis of pay. So, by Live, it can
be spent through press. The default device refuses this particular sweep, and no scan finds its note; Lands gives one that the default device accepts.
Ready covers one note, one key and a correct signer. Sweepable exhibits an owned note; no statement says that some r leaves the new cm
unpublished (see Unblocked).
Cashed is a run for the default history, whose tests may accept every signature and proof. Shows and the statements after it restate definitions, so
that a change to one of those definitions falsifies the theorem. Other weakenings of the model may go unnoticed. -/
namespace PrimeDesign
/-- A search of a list of words walks the list. -/
instance (priority := high) (p : W → Prop) [DecidablePred p] (l : List W) : Decidable (∃ x ∈ l, p x) := l.decidableBEx p
variable (c : Cfg) (Hi : Hist) (v : View Hi) (s : Seed) (j : W) (o : Note) (e0 : Nat) (R : W → Nat → W)
/-- A note worth 1 or more at address j of a seed: filed in e0, no nullifier shown, room, not held. -/
def owned : Pg Unit := do
  let y := c.ep v.ch.len; let q ← s.acct.addr j; let k ← Held.look (y + 2) ⟨o, q.1, q.2.1, e0⟩
  need (1 ≤ o.v ∧ y < c.emax ∧ 4 ≤ c.room ∧ (∃ b ∈ v.ch.bodies, c.ep b.1 = e0 ∧ k.cm ∈ b.2.words) ∧ v.ch.bodies.all (!k.hit ·.2) ∧ thin c Hi v R k ∧
    (c.hold ≤ v.ch.len % 2 ^ c.lgE ∨ e0 < y))
/-- Its sweep to the same address under ANY rcm r, and any fee, cap and bound in range, is ready, unless the new cm already stands in the window. -/
def sweep (r : W) (fee fm em : Nat) (sg : W → Str) : Pg Unit := do
  let y := c.ep v.ch.len; let f := { o with rcm := r }; let G : Group := ⟨s.acct, [⟨.spend, o, j, r, r, 0, 0⟩, ⟨.fee, f, j, r, r, em, fm⟩], []⟩
  let l ← G.items.mapM G.link; let x : Eff := ⟨[], [], [], 0, true, 0, (l.take 1).map (·.2), (l.getD 1 (true, 0)).2, []⟩
  let t ← x.txid; let n ← (List.range' (y - 1) 2).mapM fun e => do (← (f.at t).change fee e).cm
  if ∃ b ∈ v.ch.bodies, y ≤ c.ep b.1 + 1 ∧ ∃ w ∈ n, w ∈ b.2.words then pure () else
  ready c Hi v [s] ⟨[(G, [(0, sg (← approval s.acct x (← h .c0 []) l))])], x, fee, [], R, fun _ => e0⟩
def Ready (hist : Cfg → Hist) : Prop := ∀ c E bs v s j o e0 R r fee fm em sg, c.Ok → (validate c (hist c) all bs).run E = some v →
  (∀ m, E.vf s.alg s.key.1 m (sg m)) → 1 ≤ fee ∧ fee ≤ fm ∧ fm ≤ o.v ∧ c.ep v.ch.len ≤ em ∧ em < 2 ^ 64 →
  Then E [] (owned c _ v s j o e0 R) (sweep c _ v s j o e0 R r fee fm em sg) (2 ^ 12)
/-- New words and roots exist wherever txid and m do. -/
def Total : Prop := (∀ E (y : Item) (x : Eff) w fee e, (x.txid.run E).isSome → ((y.news x w fee e).run E).isSome) ∧
  ∀ E (b : Body) e, (b.eff.txid.run E).isSome → ((b.roots e).run E).isSome
/-- What validate takes, world (with nothing named) and later (on any schedule whose branches the bytes carry) take; a block keeps the anchors seen. -/
def Stays (hist : Cfg → Hist) : Prop := ∀ c E acc bs v, (validate c (hist c) acc bs).run E = some v →
  ((world c (hist c) acc bs [] ⟨[], [], [], []⟩).run E).isSome ∧ (∀ sch br, (∀ b ∈ v.ch.all, br b.2.eff.rest = (sch b.1).2) →
    ((later c (hist c) sch br (fun _ => acc) bs).run E).map (·.map (·.2)) = some v.owed) ∧
  ∀ s, ∀ u ∈ (block c _ acc v s).run E, (hist c).seen v.st ⊆ (hist c).seen u.st
/-- Real numbers and the switch X; an anchor serves through the next epoch; the last height shown. -/
def Constants : Prop := Cfg.real.emax = 2 ^ 20 - 1 ∧ Cfg.real.room = 8192 ∧ MAX = 21 * 10 ^ 14 ∧ Cfg.real.X ∧ ∀ c : Cfg,
  (∀ t e, c.ep t = e + 1 ∨ c.ep t = e ∧ c.hold ≤ t % 2 ^ c.lgE → c.names t e) ∧
  ∀ (p : Shown) y, p.eff.on → p.grp.items.filter (·.role = .fee) = [y] → y.em < c.emax → p.last c = some ((y.em + 2) * 2 ^ c.lgE - 1)
/-- A press records its own request; a safe seed key makes the seed's account sound. Two forms of one txid (on two forks, say) open alike, but for fee,
epoch, change and inputs' amounts. -/
def Record : Prop := (∀ E s wh G x seen far p, (press s wh G x seen far).run E = some p →
  p.seed = s ∧ p.whole = wh ∧ p.grp = G ∧ p.eff = x ∧ p.seen.map (·.1) = seen ∧ p.far.map (·.1) = far) ∧
  ∀ (s : Seed) safe, (s.alg, s.key.1) ∈ safe → Sound safe s.acct
def Again : Prop := ∀ c E L (g g' : Page), g.t = g'.t → Spelled E L (g.ok c) () → Spelled E L (g'.ok c) () → Pair E L ∨ Slip L ∨
  let f := fun y : Line => (y.spend, y.o, y.au); g.lines.map f = g'.lines.map f ∧ g.cap = g'.cap ∧ g.fm = g'.fm ∧ g.em = g'.em ∧ g.b.eff.outs = g'.b.eff.outs
def CoinsEmpty : Prop := ∀ E iss, ((coins iss [] []).run E).isSome
def CoinsStep : Prop := ∀ E iss bs s safe, (∀ k ∈ safe, k.1 < 256) → ((coins iss (bs ++ [s]) safe).run E).map (·.1) =
  ((coins iss bs []).run E).bind fun u => (take iss u.1 (((parse s).getD []).map (·.body), bs.length)).run E
/-- ONE run at the dials c meets Coined: a coin of a safe key is spent, the id of output 0 of a bundle with no input enters again (that it
pays out is the run's, not forced here). -/
def Cashed (c : Cfg) : Prop := ∃ E acc bs D N r iss s ws, let L := (world c (histFile c) acc bs D N).log E ++ (coins iss bs N.safe).log E
  (world c (histFile c) acc bs D N).run E = some r ∧ Extracted r acc bs ∧ (coins iss bs N.safe).run E = some (s, ws) ∧ ¬ Pair E L ∧ ¬ Slip L ∧
  ¬ Forge L r N.safe ∧ (∃ k ∈ s.2, k.2.1 ∈ ws ∧ k ∉ s.1) ∧
  ∃ b ∈ r.ch.bodies, b.2.eff.ins = [] ∧ ∃ t ∈ b.2.eff.txid.run E, ∃ u ∈ r.ch.bodies, u.2.eff.pick [E.H (.id, [1, t, 0])] ≠ []
/-- At ANY dials world returns what validator, derivation, devices and names return, logs nothing else, and runs whenever they do. -/
def Shows : Prop := ∀ c Hi E acc bs D (N : Named), let w := world c Hi acc bs D N; let v := validate c Hi acc bs; let g := stamps c Hi D
  let p := N.presses.mapM fun p => press p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  let k := fun u : View Hi => N.held.mapM (·.look (c.ep u.ch.len + 2)); let a : Pg _ := N.addrs.mapM fun x => do pure (x.1, (← x.1.addr x.2).2.2)
  (∀ r ∈ w.run E, ∃ u ∈ v.run E, r.ch = u.ch ∧ r.owed = u.owed ∧ g.run E = some r.got ∧ p.run E = some r.shown ∧ (k u).run E = some r.looks ∧
    (∃ q ∈ a.run E, q ⊆ r.pks) ∧ (∀ p ∈ r.shown, ∀ y ∈ p.grp.items, y.own ≠ none → (p.grp.acct, y.o.pk) ∈ r.pks) ∧
    w.log E = v.log E ++ (g.log E ++ (p.log E ++ (a.log E ++ (k u).log E)))) ∧
  ∀ u ∈ v.run E, (g.run E).isSome → (p.run E).isSome → (a.run E).isSome → ((k u).run E).isSome → (w.run E).isSome
/-- A press records the words it computed. Fewer than t keys lost make an account sound. Ids of coins; what a transaction leaves over. -/
def Words : Prop := (∀ E s wh G x (seen : List Act) (far : List Far), ∀ p ∈ (press s wh G x seen far).run E, (G.items.mapM G.link).run E = some p.words ∧
    (seen.mapM Act.rk).run E = some (p.seen.map (·.2)) ∧ (far.mapM Far.link).run E = some (p.far.map (·.2))) ∧
  ∀ (a : Acct) safe (l : List (Str × W)), a.ks.Nodup → l.length < a.t → (∀ k ∈ a.ks, (a.alg, k.1) ∈ safe ∨ k ∈ l) → Sound safe a
def Ids : Prop := (∀ E iss safe, ∀ s ∈ (coins iss [] safe).run E, s.1.2 = []) ∧ ∀ E iss s b, ∀ u ∈
  (take iss s b).run E, u.2 = s.2 ++ b.1.flatMap fun x => x.eff.outs.zipIdx.map fun o => (E.H (.id, [1, (x.eff.txid.run E).getD 0, num o.2]), o.1)
def Surplus : Prop := ∀ E (t : Tx), let b := t.body; ((t.ok.run E).isSome → 0 ≤ b.surplus) ∧
  b.surplus + ((b.eff.outs.map (·.2)).sum : Nat) = ((b.eff.ins.map (·.amt)).sum : Nat) + b.eff.vb + b.fee
end PrimeDesign
