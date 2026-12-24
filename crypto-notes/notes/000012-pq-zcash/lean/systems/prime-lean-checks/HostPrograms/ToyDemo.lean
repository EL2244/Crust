import HostPrograms.WalletHost
import LedgerSpec.CoinSet
/-! One run at toy parameters, made by the hosts, with a toy hash and a signature test that accepts everything. It is the example for Met. -/
namespace PrimeDesign.KernelDemo
def mix (a : Nat) (w : W) : Nat := let b := (a ^^^ w.toNat) + 12345; (b * b * b + a >>> 9 + 7 * w.toNat) % (2 ^ 254 - 245)
def E : Env := ⟨fun x => num (x.2.foldl mix (mix (2 ^ 200 + x.1.ctorIdx) (num x.2.length))), fun _ _ _ _ => true⟩
variable (c : Cfg)
def seed (i : UInt8) : Seed := ⟨0, (.replicate 32 i, num i.toNat), 5, [(1, [i])]⟩
def two : Acct := ⟨0, 2, [(seed 2).key, (seed 3).key], 6⟩
def item (r : Role) (o : Note) (e : Nat) (own : Option W) (i : W) : Item := ⟨r, o, own, i, i, e, 3⟩
def ord (a : Acct) (l : List Item) (ins : List TIn) (vb : Int) (outs : List (W × Nat) := []) : Pg Order := do
  let G : Group := ⟨a, l, ins.map (·.id)⟩; let y ← planK G
  pure ⟨[({ G with items := y.1 }, (List.range a.t).map (·, []))], ⟨ins, outs, [], 0, true, vb, y.2.1, y.2.2, []⟩, 2, ins.map fun _ => [], fun _ _ => 77, fun _ => 0⟩
def note (o : Order) : Pg Note := do pure (Note.at ((o.items.map (·.o)).headD ⟨0, 0, 0, 0⟩) (← o.x.txid))
def pr (i : UInt8) (o : Order) : List (Seed × Bool × Group × Eff × List Act × List Far) := o.gs.map fun g => (seed i, true, g.1, o.x, [], [])
variable (Hi : Hist)
structure Data where (bs : List Str) (D : Dag Hi) (N : Named) (gs : List (Group × List (Nat × Str))) (x : Eff) (t : W)
variable {Hi}
def Data.o (d : Data Hi) : Order := ⟨d.gs, d.x, 2, [], fun _ _ => 77, fun _ => 0⟩
def glue (D D' : Dag Hi) : Dag Hi := D ++ D'.map fun n => (n.1, n.2.1.map (· + D.length), n.2.2.map (· + D.length))
def demo (K : HHost Hi) : Pg (Data Hi) := do
  let a := (seed 1).acct; let q ← two.addr 0; let w ← owner (1, [1])
  let x : Eff := ⟨[⟨← h .id [2, 0], 100, 1, [9]⟩], [(w, 50), (w, 50)], [], 0, false, 0, [], 0, []⟩; let t ← x.txid; let b := ser ⟨⟨x, [], 0, 0⟩, [[]], none⟩
  let v ← validate c Hi all [b]; let e := K.now v.st; let z := K.tip v.st e
  let o1 ← ord a [item .out ⟨q.2.2, 40, 0, 1⟩ 0 none 1, item .fee ⟨0, 5, 0, 2⟩ 99 (some 1) 2] [⟨← h .id [1, t, 0], 50, 1, [1]⟩] (-45)
  let o2 ← ord a [item .out ⟨0, 30, 0, 3⟩ 0 (some 0) 3, item .fee ⟨0, 5, 0, 4⟩ 99 (some 1) 4] [⟨← h .id [1, t, 1], 50, 1, [1]⟩] (-35)
  let o3 ← ord two [item .spend (← note o1) 0 (some 0) 5, item .fee ⟨0, 30, 0, 6⟩ 99 (some 1) 6] [] 10 [(w, 10)]
  let o4 ← ord a [item .spend (← note o2) 0 (some 0) 7, item .fee ⟨0, 30, 0, 8⟩ 99 (some 1) 8] [] 0
  let y1 ← pay0 c K ser v o1; let y2 ← pay0 c K ser v o2; let D := glue y1.1 y2.1
  let ts := (← get (parse (y1.2 []))) ++ (← get (parse (y2.2 []))); let ws ← ts.mapM (·.body.word c e)
  let D := D ++ (← join0 c K v e D.length (y1.1.length - 1, z, ws.take 1) (D.length - 1, z, ws.drop 1) (sorted ws))
  let bs := b :: (← pack0 c v [⟨e, z, ts, []⟩]) :: .replicate 7 [0]
  let y3 ← pay0 c K ser (← validate c Hi all bs) o3
  pure ⟨bs ++ [y3.2 []], glue D y3.1, ⟨pr 1 o1 ++ pr 1 o2 ++ pr 2 o3 ++ pr 3 o3, (1, [1]) :: [1, 2, 3].map fun i => (0, (seed i).key.1), [], [⟨← note o1, q.1, q.2.1, 0⟩]⟩,
    o4.gs, o4.x, ← o3.x.txid⟩
/-- Split on n, so that f receives a numeral; go uses this to pass each answer on as a numeral while it runs and logs at once. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α := match n with | 0 => f 0 | m + 1 => f (m + 1)
def go {α : Type} : Pg α → Option α × List Ev
  | .done a => (some a, []) | .fail => (none, [])
  | .ask u k => force (E.H u).toNat fun n => let y := go (k (num n)); (y.1, .call u :: y.2)
  | .sig a y m _ k => let z := go k; (z.1, .sig a y m :: z.2) | .say l r k => let z := go k; (z.1, .same l r :: z.2)
inductive Tb | leaf (l : List (Nat × Call)) | node (a b : Tb)
def build : Nat → List (Nat × Call) → Tb
  | 0, l => .leaf l | d + 1, l => .node (build d (l.filter (!·.1.testBit d))) (build d (l.filter (·.1.testBit d)))
def Tb.look : Tb → Nat → Nat → Option Call | .leaf l, _, w => l.lookup w | .node a b, d, w => if w.testBit d then b.look (d - 1) w else a.look (d - 1) w
def clean (L : List Ev) (r : Res) (safe : List (Nat × Str)) : Bool :=
  let t := build 8 (L.filterMap fun | .call x => some ((E.H x).toNat, x) | _ => none)
  L.all fun | .call x => E.H x ≠ 0 ∧ t.look 7 (E.H x).toNat = some x | .same l l' => l.Perm l' | .sig a k m => (a, k) ∈ safe → ∃ p ∈ r.shown, (a, k, m) ∈ p.signed
/-- No pair and no slip. -/
def tidy (L : List Ev) : Bool := clean L ⟨⟨0, []⟩, [], [], [], [], []⟩ []
def test1 (d : Data Hi) : Bool := let y := go (world c Hi all d.bs d.D d.N); y.1.any fun r =>
  clean y.2 r d.N.safe ∧ r.owed ⊆ r.got ∧ 0 < r.ch.pool ∧ (∃ b ∈ r.ch.bodies, b.2.eff.ins ≠ [] ∧ b.2.eff.vb < 0) ∧
  (∃ t ∈ mined d.bs, t.2.body.eff.on ∧ t.2.stamp.isNone) ∧ (two.ks.filter fun k => (two.alg, k.1) ∉ d.N.safe).length < two.t ∧
  ∃ x ∈ r.looks, (two, x.o.pk) ∈ r.pks ∧ 0 < x.o.v ∧ x.filed c r ∧ ∃ b ∈ r.ch.bodies, x.hit b.2 ∧ x.e0 + 2 ≤ c.ep b.1
def test2 (d : Data Hi) : Bool := let y := go (do ready c Hi (← validate c Hi all d.bs) [seed 1] d.o); y.1.isSome ∧ tidy y.2 ∧ ∃ i ∈ d.o.items, i.role = .spend
end PrimeDesign.KernelDemo
