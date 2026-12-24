import HostPrograms.ToyDemo
import LedgerSpec.Witnesses
/-! The runs at the real parameters. A chain is a list of blocks, each with the number of empty blocks after it. -/
namespace PrimeDesign.KernelDemo
variable (c : Cfg) {Hi : Hist} (I : Hi.St → Nat → Nat → Hi.St)
def expand (l : List (Str × Nat)) : List Str := l.flatMap fun x => x.1 :: .replicate x.2 [0]
abbrev fits (v : View Hi) (n : Nat) : Prop := c.ep (v.ch.len + n) = c.ep v.ch.len ∧ v.ch.len + n ≤ 2 ^ 32 ∧ 1 ≤ c.cap ∧
  (v.ch.all.flatMap fun b => b.2.eff.ins.map (·.id)).Nodup ∧ c.ep v.ch.len ≤ c.emax ∧ 2 * 2 ^ c.lgE ≤ 2 ^ c.dj
def after (v : View Hi) (n : Nat) : View Hi := ⟨I v.st (c.ep v.ch.len) n, ⟨v.ch.len + n, v.ch.all⟩, v.owed, v.arch ++ .replicate n []⟩
def skip (v : View Hi) (n : Nat) : Pg (View Hi) := do need (fits c v n); pure (after c I v n)
def fast (acc : W → W → Str → Bool) (l : List (Str × Nat)) : Pg (View Hi) := do
  l.foldlM (fun v x => do skip c I (← block c Hi acc v x.1) x.2) ⟨← Hi.init, ⟨0, []⟩, [], []⟩
/-- world, after the validator. -/
def rest (D : Dag Hi) (N : Named) (v : View Hi) : Pg Res := do
  let obs ← eval c D
  let shown ← N.presses.mapM fun p => press p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  let pks ← N.addrs.mapM fun x => do pure (x.1, (← x.1.addr x.2).2.2)
  pure ⟨v.ch, v.owed, obs.filterMap fun | .stamp a Y => some (a, Y) | _ => none, shown,
    pks ++ shown.flatMap fun p => (p.grp.items.filter (·.own ≠ none)).map fun y => (p.grp.acct, y.o.pk), ← N.held.mapM (·.look (c.ep v.ch.len + 2))⟩
/-- l0, l1, l: the chain before the deposits, before the last block of a short run, and whole. D0, D1, D2: the two deposits, their merged stamp, later payments. -/
structure Run (Hi : Hist) where
  (l0 l1 l : List (Str × Nat)) (D0 D1 D2 : Dag Hi) (N : Named) (o : Order) (t : W) (n : Held) (u : Lot) (p q : Nat × W × List W)
variable (K : HHost Hi)
/-- As demo. far: the payment comes two epochs after the deposits, and the chain goes on to a fourth epoch; otherwise the coin paid out enters again. -/
def real (far : Bool) : Pg (Run Hi) := do
  let a := (seed 1).acct; let q ← two.addr 0; let q' ← a.addr 0; let w ← owner (1, [1]); let n := 2 ^ c.lgE
  let x : Eff := ⟨[⟨← h .id [2, 0], 100, 1, [9]⟩], [(w, 50), (w, 50)], [], 0, false, 0, [], 0, []⟩; let t ← x.txid
  let l0 := [(ser ⟨⟨x, [], 0, 0⟩, [[]], none⟩, c.hold - 1)]
  let v ← fast c I all l0; let e := K.now v.st; let z := K.tip v.st e
  let o1 ← ord a [item .out ⟨q.2.2, 40, 0, 1⟩ 0 none 1, item .fee ⟨0, 5, 0, 2⟩ 99 (some 1) 2] [⟨← h .id [1, t, 0], 50, 1, [1]⟩] (-45)
  let o2 ← ord a [item .out ⟨0, 30, 0, 3⟩ 0 (some 0) 3, item .fee ⟨0, 5, 0, 4⟩ 99 (some 1) 4] [⟨← h .id [1, t, 1], 50, 1, [1]⟩] (-35)
  let o3 ← ord two [item .spend (← note o1) 0 (some 0) 5, item .fee ⟨0, 30, 0, 6⟩ 99 (some 1) 6] [] 10 [(w, 10)]
  let o4 ← ord a [item .spend (← note o2) 0 (some 0) 7, item .fee ⟨0, 30, 0, 8⟩ 99 (some 1) 8] [] 0
  let y1 ← pay0 c K ser v o1; let y2 ← pay0 c K ser v o2; let D0 := glue y1.1 y2.1
  let ts := (← get (parse (y1.2 []))) ++ (← get (parse (y2.2 []))); let ws ← ts.mapM (·.body.word c e)
  let p1 := (y1.1.length - 1, z, ws.take 1); let p2 := (D0.length - 1, z, ws.drop 1)
  let D1 := D0 ++ (← join0 c K v e D0.length p1 p2 (sorted ws)); let s ← pack0 c v [⟨e, z, ts, []⟩]
  let la := l0 ++ if far then [(s, n - c.hold - 2), ([0], n - 1), ([0], c.hold)] else [(s, 0)]
  let y3 ← pay0 c K ser (← fast c I all la) o3; let t3 ← o3.x.txid
  let l1 := la ++ [(y3.2 [], if far then n - c.hold - 2 else 0)]
  let o5 ← ord a [item .out ⟨0, 4, 0, 9⟩ 0 (some 0) 9, item .fee ⟨0, 5, 0, 10⟩ 99 (some 1) 10] [⟨← h .id [1, t3, 0], 10, 1, [1]⟩] (-9)
  let y5 ← (if far then pure ([], fun _ => [0]) else do pay0 c K ser (← fast c I all l1) o5 : Pg _)
  pure ⟨l0, l1, l1 ++ [(y5.2 [], 0)], D0, D1, glue y3.1 y5.1, ⟨pr 1 o1 ++ pr 1 o2 ++ pr 2 o3 ++ pr 3 o3 ++ pr 1 o5,
    (1, [1]) :: [1, 2, 3].map fun i => (0, (seed i).key.1), [], [⟨← note o1, q.1, q.2.1, 0⟩]⟩, o4, t3, ⟨← note o2, q'.1, q'.2.1, 0⟩, ⟨e, z, ts, []⟩, p1, p2⟩
def Run.D (d : Run Hi) : Dag Hi := glue d.D1 d.D2
def iss (_ : Nat) : Nat := 100
/-- p returns, and f holds of its value and log. -/
def meets {α : Type} (p : Pg α) (f : α → List Ev → Bool) : Bool := let y := go p; y.1.any (f · y.2)
variable (d : Run Hi)
def isMet : Bool := meets (fast c I all d.l) fun v Lv => meets (rest c d.D d.N v) fun r Lr =>
  clean (Lv ++ Lr) r d.N.safe ∧ r.owed ⊆ r.got ∧ 0 < r.ch.pool ∧ (∃ b ∈ r.ch.bodies, b.2.eff.ins ≠ [] ∧ b.2.eff.vb < 0) ∧
  (∃ t ∈ mined (expand (d.l.take 2)), t.2.body.eff.on ∧ t.2.stamp.isNone) ∧ (two.ks.filter fun k => (two.alg, k.1) ∉ d.N.safe).length < two.t ∧
  (∃ x ∈ r.looks, (two, x.o.pk) ∈ r.pks ∧ 0 < x.o.v ∧ x.filed c r ∧ ∃ b ∈ r.ch.bodies, x.hit b.2 ∧ x.e0 + 2 ≤ c.ep b.1) ∧
  meets (ready c Hi v [seed 1] d.o) (fun _ Ly => tidy (Lv ++ Ly)) ∧ (∃ i ∈ d.o.items, i.role = .spend) ∧
  meets (stale c v d.o.R d.n) fun _ Ls => 0 < d.n.o.v ∧ tidy (Lv ++ Ls)
def isCashed : Bool := let bs := expand d.l; meets (world c Hi all bs d.D d.N) fun r L => meets (coins iss bs d.N.safe) fun s Z =>
  clean (L ++ Z) r d.N.safe ∧ r.owed ⊆ r.got ∧ (∃ k ∈ s.1.2, k.2.1 ∈ s.2 ∧ k ∉ s.1.1) ∧
  ∃ b ∈ r.ch.bodies, b.2.eff.ins = [] ∧ (go b.2.eff.txid).1 = some d.t ∧ ∃ u ∈ r.ch.bodies, u.2.eff.pick [E.H (.id, [1, d.t, 0])] ≠ []
def isReplayed : Bool := let bs := expand d.l
  meets (forget c Hi all bs) fun v L => meets (stamps c Hi d.D) fun g M => meets (coins iss bs []) fun s Z =>
  v.owed ⊆ g ∧ tidy (L ++ M ++ Z) ∧ v.owed ≠ [] ∧ ∃ k ∈ s.1.2, k ∉ s.1.1
def connect (n : PrunedValidator.Nd) (l : List Str) : Pg PrunedValidator.Nd := l.foldlM (fun n s => do pure (← n.on c all 2 s).1) n
def isStood (m : Nat) : Bool := let bs := expand d.l
  meets (PrunedValidator.start c) fun n0 _ => meets (connect c n0 (bs ++ [[0]])) fun n _ => meets (world c Hi all [] d.D d.N) fun q _ =>
  meets (forget c Hi all bs) fun v L => meets (stamps c Hi d.D) fun _ M => meets (coins iss bs []) fun _ Z => meets (world c Hi all bs d.D d.N) fun r Lw =>
  v.owed ⊆ q.got ∧ tidy (L ++ M ++ Z) ∧ clean Lw r d.N.safe ∧ 2 < bs.length ∧ n.off.log.length + m ≤ bs.length + 1 ∧
    ∃ x ∈ r.looks, 0 < x.o.v ∧ ∃ b ∈ r.ch.bodies, x.hit b.2
def isRekeyed : Bool := let bs := expand d.l; let t := c.hold + 1
  meets (later c Hi (fun h => (if h < t then 0 else 1, 0)) (fun _ => 0) (fun _ => all) bs) fun ow _ => meets ([d.D1, d.D2].mapM (stamps c Hi)) fun g M =>
  meets (world c Hi all bs [] d.N) fun r L => (∀ s ∈ ow, s.2 ∈ g.getD s.1 []) ∧ clean (L ++ M) r d.N.safe ∧
    ∃ x ∈ r.looks, 0 < x.o.v ∧ (∃ b ∈ r.ch.bodies, b.1 < t ∧ x.cm ∈ b.2.words) ∧ ∃ b ∈ r.ch.bodies, t ≤ b.1 ∧ x.hit b.2
def signs (a : Nat) (k : Str) (L : List Ev) : Bool := L.any fun | .sig b y _ => b = a ∧ y = k | _ => false
def isSweepable : Bool := meets (validate c Hi all (expand d.l)) fun v _ => meets (owned c Hi v (seed 1) 0 d.n.o 0 d.o.R) fun _ L =>
  let M := (go (sweep c Hi v (seed 1) 0 d.n.o 0 d.o.R 55 2 3 9 fun _ => [])).2
  3 ≤ d.n.o.v ∧ c.ep v.ch.len ≤ 9 ∧ tidy (L ++ M) ∧ signs (seed 1).alg (seed 1).key.1 M
def isMerged : Bool := let k := sorted (d.p.2.2 ++ d.q.2.2); meets (validate c Hi all (expand d.l0)) fun v L =>
  meets (PrimeDesign.two c v d.D0 d.u.e d.p d.q k) fun _ M => meets (pile c v [d.u]) fun _ Z =>
  d.p.2.2 ≠ [] ∧ d.q.2.2 ≠ [] ∧ k.Perm (d.p.2.2 ++ d.q.2.2) ∧ tidy (L ++ M) ∧ d.u.on.length = 2 ∧ tidy (L ++ Z)
def testFar : Bool := (go (real c I K true)).1.any (isMet c I)
def testNear : Bool := (go (real c I K false)).1.any fun d => isCashed c d && isReplayed c d && isRekeyed c d && isSweepable c d && isMerged c d
def testStood (far : Bool) (m : Nat) : Bool := (go (real c I K far)).1.any (isStood c · m)
def idleFile (s : FileHist.St) (y n : Nat) : FileHist.St := { s with seen := .replicate n (y, s.a) ++ s.seen }
end PrimeDesign.KernelDemo
