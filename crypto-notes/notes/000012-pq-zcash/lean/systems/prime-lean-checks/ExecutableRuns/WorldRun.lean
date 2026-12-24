import ExecutableRuns.HonestChain
import LedgerSpec.LaterKeys
/-! world is run on the bytes and the derivation; breaks are searched; the claims on funds and authority are decided on the run. -/
namespace RunHarness
open PrimeDesign
variable {Hi : Hist}
instance (priority := high) (p : W → Prop) [DecidablePred p] (o : Option W) : Decidable (∀ j ∈ o, p j) := Option.decidableForallMem o
instance (priority := high) (p : W → Prop) [DecidablePred p] (l : List W) : Decidable (∃ j ∈ l, p j) := l.decidableBEx p
def logTR {α : Type} (E : Env) : Pg α → Array Ev → Option α × Array Ev
  | .done a, l => (some a, l) | .fail, l => (none, l) | .ask c k, l => logTR E (k (E.H c)) (l.push (.call c))
  | .sig a y m g k, l => if E.vf a y m g then logTR E k (l.push (.sig a y m)) else (none, l) | .say x y k, l => logTR E k (l.push (.same x y))
instance {α : Type} [DecidableEq α] (E L) (p : Pg α) (x : α) : Decidable (Spelled E L p x) := by unfold Spelled; infer_instance
instance (g w s o) : Decidable (Page.Has g w s o) := by unfold Page.Has; infer_instance
instance (r a g w) : Decidable (Owns r a g w) := by unfold Owns; infer_instance
instance (s a) : Decidable (Sound s a) := by unfold Sound; infer_instance
def subs {α : Type} : List α → List (List α) | [] => [[]] | x :: l => subs l ++ (subs l).map (x :: ·)
instance (r a b) : Decidable (Extracted r a b) := by unfold Extracted; infer_instance
instance (c : Cfg) : Decidable c.Ok := by unfold Cfg.Ok; infer_instance
def chk {Q P : Prop} [Decidable P] (_ : Q → P) : Bool := decide P
def Sim.named (s : Sim Hi) (safe : List Seed) : IO Named := do
  let hs := ((← s.held.get).filter (·.2.2.v ≤ MAX)).eraseDups; let ch := (← s.view.get).ch
  pure ⟨(← s.presses.get).toList, safe.flatMap fun d => (d.alg, d.key.1) :: d.tks, hs.map fun x => (x.1, x.2.1),
    hs.flatMap fun (a, i, o) => let z := s.e (a.addr i); let cm := s.e o.cm
      ((1 :: (ch.bodies.filter (cm ∈ ·.2.words)).map (s.c.ep ·.1)).eraseDups).map fun e => ⟨o, z.1, z.2.1, e⟩⟩
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Returns the list of (name, holds). -/
def Sim.check (s : Sim Hi) (safe : List Seed) (accts : List Acct) (acc := accToy) : IO (List (String × Bool) × String) := do
  let c := s.c; let E := s.E; let N ← s.named safe; let D := (← s.dag.get).toList; let bs := (← s.blocks.get).toList
  let (r, L) := logTR E (world c Hi acc bs D N) #[]
  let some r := r | return ([("world", false)], "")
  let (nc, nd, ns, coll, zr, slip) := tally E L.toList
  let L := ((L.foldl (fun (m : Std.HashMap Nat Ev) e => m.insert (match e with | .call u => (E.H u).toNat | .sig a y m => val (toySign a y m) | _ => 0) e) {}).toList.map (·.2))
  let forge := L.any fun | .sig a k m => (a, k) ∈ N.safe ∧ ∀ p ∈ r.shown, (a, k, m) ∉ p.signed | _ => false
  let accts := (accts ++ (r.shown.map (·.grp.acct)).filter (Sound N.safe ·)).eraseDups
  let ps ← s.pages.get
  let B := r.ch.bodies.filterMap fun b => (ps.find? fun g => g.b.eff = b.2.eff ∧ g.b.pairs.map asc = b.2.pairs.map asc ∧ g.b.fee = b.2.fee ∧ g.b.chg = b.2.chg).map fun g => { g with ht := b.1, b := b.2 }
  let F := Funds c E L r B; let K := Kept c E r B; let A := Auth c E L r N.safe B; let c0 := s.e (h .c0 [])
  let own := B.flatMap fun g => accts.flatMap fun a => (g.b.eff.links.filter fun w => Owns r a g w).map fun w => (g, a, w)
  let signed := fun (a : Acct) (x : Eff) (l : List Link) => let M := s.e (approval a x c0 l)
    decide (Spelled E L (do approval a x (← h .c0 []) l) M) && (subs a.ks).any fun ks => ks.length = a.t ∧ ks ≠ [] ∧ (ks.map (·.1)).Nodup ∧ ∀ k ∈ ks, .sig a.alg k.1 M ∈ L ∧
      ((a.alg, k.1) ∈ N.safe → ∃ p ∈ r.shown, (a.alg, k.1, M) ∈ p.signed ∧ k = p.seed.key ∧ p.grp.acct = a ∧ p.eff = x ∧ p.words = l)
  -- used: l ranges over pressed lists
  let quorum := B.all fun g => accts.all fun a => let ps := r.shown.filter fun p => p.grp.acct = a ∧ p.eff = g.b.eff
    let al := ps.filter fun p => ∀ w ∈ g.b.eff.links, Owns r a g w → w ∈ p.words
    ((∃ w ∈ g.b.eff.links, Owns r a g w) → al.any fun p => p.words ⊆ g.b.eff.links ∧ signed a g.b.eff p.words) ∧ al.all fun p => lost c r a g p.grp ≤ p.grp.out p.eff
  -- Unblocked over the fees and epochs of this chain; Dated
  let fs := (r.ch.bodies.map (·.2.fee)).eraseDups; let ys := List.range (r.ch.len / 2 ^ c.lgE + 1)
  let unblocked : Bool := r.shown.all fun p => !decide (Sound N.safe p.grp.acct) || (p.words.zip p.grp.items).all fun (u, y) => decide (y.role = .spend) ||
    (if y.role = .fee then fs.flatMap fun f => ys.flatMap fun e => s.e (y.news p.eff u.2 f e) else s.e (y.news p.eff u.2 0 0)).all fun w => r.ch.bodies.all fun b => w ∈ b.2.words →
      ∃ q ∈ r.shown, q.grp.acct = p.grp.acct ∧ q.eff = b.2.eff ∧ u ∈ q.words
  let last := r.shown.all fun p => (p.last c).all fun n => r.ch.all.all fun b => p.eff = b.2.eff → b.1 ≤ n
  pure ([("world", true), ("Ok", decide c.Ok), ("Extracted", decide (Extracted r acc bs)), ("mined", decide (r.ch.all = (mined bs).map fun t => (t.1, t.2.body))), ("noPair", coll + zr == 0), ("noSlip", slip == 0), ("noForge", !forge),
    ("pages", chk fun h : F => h.pagesOk), ("once", chk fun h : F => h.once), ("pool", chk fun h : F => h.pool), ("sup", chk fun h : F => h.sup),
    ("named", chk fun h : F => h.named), ("dbl", chk fun h : F => h.dbl), ("fresh", chk fun h : F => h.fresh),
    ("items", chk fun h : K => h.items), ("txid", chk fun h : K => h.txid), ("apart", chk fun h : K => h.apart),
    ("own", chk fun h : K => h.own), ("single", chk fun h : K => h.single), ("rest", chk fun h : K => h.rest), ("whole", chk fun h : K => h.whole), ("rival", chk fun h : K => h.rival), ("cancel", chk fun h : K => h.cancel), ("Unblocked*", unblocked), ("Dated", last), ("Calm", !c.X || ns == 0), ("change", chk fun h : F => h.change), ("tight", chk fun h : A => h.tight), ("fold", chk fun h : K => h.fold), ("far", chk fun h : K => h.far), ("seen", chk fun h : K => h.seen), ("dated", chk fun h : F => h.dated), ("clear", chk fun h : F => h.clear),
    ("used*", quorum), ("inputs", chk fun h : A => h.inputs)],
    s!"blocks {bs.length} bytes {(bs.map (·.length)).sum} txs {r.ch.all.length} bundles {B.length} stamps {r.owed.length} nodes {D.length} calls {nc} distinct {nd} products {ns} presses {r.shown.length} (whole {(r.shown.filter (·.whole)).length}) looks {r.looks.length} spends {(B.flatMap (·.spent)).length} owned words {own.length} pool {r.ch.pool} live {worth ((r.looks.filter fun x => x.filed c r ∧ r.ch.bodies.all (!x.hit ·.2)).map (·.id)).eraseDups}")
def census (n : Nat) (l : List Nat) : List Nat := (List.range n).map fun i => l.count i
def simBuilder (E : Env) (c : Cfg) : IO (Sim (histBuilder c) × IO.Ref BuilderSvc) := do let st ← IO.mkRef {}; pure (← mkSim E c (histBuilder c) fun p q => svcBuilder E c p q st, st)
def simFile (E : Env) (c : Cfg) : IO (Sim (histFile c)) := do let st ← IO.mkRef {}; mkSim E c (histFile c) fun _ _ => svcFile E c st
end RunHarness
