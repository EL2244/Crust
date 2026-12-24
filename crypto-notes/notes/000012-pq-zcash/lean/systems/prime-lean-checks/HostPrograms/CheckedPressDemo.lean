import HostPrograms.RealDemo
import HostPrograms.BundlePlan
/-! Two payments through the default device, mined: from a coin, then from the change; the tests of Paid, Wished and Landed. -/
namespace PrimeDesign.KernelDemo
deriving instance DecidableEq for Seed, Far, Shown
variable (c : Cfg) {Hi : Hist} (K : HHost Hi)
def kem : Kem := ⟨1, fun _ _ => 0, fun w => (w, w), fun k u => (k ^^^ u, u), fun k x => some (k ^^^ x)⟩
def dev : Dev := ⟨fun w => (Wire.le 32 w.toNat, w), 0, 1, 1, 2, 0, none⟩
/-- The request and the order for a plan with change v, cap 10 and fee 2. -/
def plan (a : Acct) (sp : List Item) (ins : List TIn) (l : List Payee) (v : Nat) (vb : Int) : Pg (Ask × Order) := do
  let ids := ins.map (·.id); let y ← planS 0 kem ⟨a, sp, ids⟩ l v 10 9; let x : Eff := ⟨ins, [], [], 0, true, vb, y.2.1, y.2.2.1, y.2.2.2⟩
  pure (⟨dev, [0], y.1, ids, x, l, 0, none⟩, ⟨[(⟨a, y.1, ids⟩, [(0, [])])], x, 2, ins.map fun _ => [], fun _ _ => 77, fun _ => 0⟩)
/-- The own output of an order, at its txid. -/
def change (o : Order) : Pg Item := do let i ← get (o.items.find? fun i => i.role = .out ∧ i.own ≠ none); pure { i with role := .spend, o := i.o.at (← o.x.txid) }
structure Shop (Hi : Hist) where (bs : List Str) (D : Dag Hi) (as : List Ask) (n : Item) (w : Ask)
def shop : Pg (Shop Hi) := do
  let a := (← load dev).2; let k ← tkey dev a 0; let q ← page kem two 5
  let x : Eff := ⟨[⟨← h .id [2, 0], 100, 1, [9]⟩], [(← owner k, 100)], [], 0, false, 0, [], 0, []⟩
  let bs := ser ⟨⟨x, [], 0, 0⟩, [[]], none⟩ :: .replicate (c.hold - 1) [0]; let i : TIn := ⟨← h .id [1, ← x.txid, 0], 100, k.1, k.2⟩
  let p1 ← plan a [] [i] [⟨5, q.2.1, q.2.2.1, 6, 7, 30, 8⟩] 60 (-100); let y1 ← pay0 c K ser (← validate c Hi all bs) p1.2; let bs := bs ++ [y1.2 []]
  let p2 ← plan a [← change p1.2] [] [⟨5, q.2.1, q.2.2.1, 16, 17, 20, 18⟩] 30 0; let y2 ← pay0 c K ser (← validate c Hi all bs) p2.2
  pure ⟨bs ++ [y2.2 []], glue y1.1 y2.1, [p1.1, p2.1], ← change p2.2, { p2.1 with items := [← change p2.2], ins := [99], x.ins := [⟨99, 5, k.1, k.2⟩] }⟩
def named (l : List Shown) : Named := ⟨l.map fun p => (p.seed, true, p.grp, p.eff, [], []), l.flatMap fun p => (0, p.seed.key.1) :: p.seed.tks, [], []⟩
def has (a : Acct) (b : Nat × Body) (P : Note → Bool) : Bool := (go (scan kem a b.2 (c.ep b.1))).1.any (·.any P)
variable (d : Shop Hi)
set_option synthInstance.maxSize 4096 in
def isPaid : Bool := meets (d.as.mapM (check kem c)) fun ss M => let N := named (ss.map (·.1))
  meets (world c Hi all d.bs d.D N) fun r L => meets (coins iss d.bs N.safe) fun _ Z => meets (page kem two 5) fun k Y =>
  clean (L ++ M ++ Z ++ Y) r N.safe ∧ r.owed ⊆ r.got ∧ r.shown = ss.map (·.1) ∧
  ∃ b ∈ r.ch.bodies, ∃ z ∈ ss, z.1.eff = b.2.eff ∧ (z.1.grp.acct.ks.filter fun k => (z.1.grp.acct.alg, k.1) ∉ N.safe).length < z.1.grp.acct.t ∧
    (∃ i ∈ b.2.eff.ins, 0 < i.amt ∧ (i.alg, i.key) ∈ N.safe) ∧ ∃ b' ∈ r.ch.bodies, ∃ z' ∈ ss, z'.1.eff = b'.2.eff ∧ z'.1.grp.acct = z.1.grp.acct ∧
    has c z.1.grp.acct b (fun o => 0 < o.v ∧ ∃ i ∈ z'.1.grp.items, i.role = .spend ∧ i.o = o) ∧ has c z.1.grp.acct b' (0 < ·.v) ∧
    ∃ y ∈ z'.2.paid, 0 < y.2.1 ∧ two ≠ z.1.grp.acct ∧ k.1 = y.1 ∧ has c two b' fun o => (o.pk, o.v) = (k.2.1, y.2.1)
def isWished : Bool := meets (wish d.w 1 1) fun _ L => tidy L ∧ d.w.x.on ∧ d.w.items ≠ [] ∧ d.w.ins ≠ [] ∧ d.w.l ≠ []
def isLanded : Bool := let j := d.n.own.getD 0; meets (validate c Hi all d.bs) fun v _ => meets (load dev) fun y _ =>
  meets (owned c Hi v y.1 j d.n.o 0 fun _ _ => 0) fun _ L => let M := (go (lands kem c dev Hi v y.1 j d.n.o 0 (fun _ _ => 0) 3 4 2 9 0 fun _ => [])).2
  y.2 = y.1.acct ∧ (2 ≤ d.n.o.v ∧ c.ep v.ch.len ≤ 9 ∧ 9 < c.emax ∧ 6 ≤ c.room) ∧ tidy (L ++ M) ∧ signs y.1.alg y.1.key.1 M
def testShop : Bool := (go (shop c K)).1.any fun d => isPaid c d && isWished d && isLanded c d
end PrimeDesign.KernelDemo
