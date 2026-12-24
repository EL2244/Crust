import ExecutableRuns.Simulation
/-! The honest chain. -/
namespace RunHarness
open PrimeDesign
variable {Hi : Hist}
structure Cast where (a b c q1 q2 q3 hk : Seed) (A B C Q K : Acct)
namespace Sim
variable (s : Sim Hi)
def e0 (o : Note) : IO Nat := do
  let cm := s.e o.cm
  match (← s.view.get).ch.bodies.reverse.find? (cm ∈ ·.2.words) with | some b => pure (s.c.ep b.1) | none => throw (IO.userError "not filed")
def idx (o : Note) : IO W := do pure (((← s.held.get).find? (·.2.2.pk = o.pk)).map (·.2.1)).get!
def fin (o : Note) : IO Note := do pure (((← s.held.get).find? fun x => x.2.2.pk = o.pk ∧ x.2.2.v = o.v).map (·.2.2)).get!
def sp (o : Note) : IO Item := do let o ← s.fin o; pure ⟨.spend, o, some (← s.idx o), ← s.rand, 0, ← s.e0 o, 0⟩  -- the field em holds the note's epoch
def own (a : Acct) (v : Nat) (r : Role := .out) : IO Item := do let i ← s.rand; pure ⟨r, ← s.note a i v, some i, ← s.rand, ← s.rand, 999, v⟩
def to (a : Acct) (v : Nat) (r : Role := .out) : IO Item := do pure { ← s.own a v r with own := none }
def grp (_ : Sim Hi) (a : Acct) (l : List Item) (ins : List TIn := []) : IO Group := pure ⟨a, l, ins.map (·.id)⟩
def coin (d : Seed) (v : Nat) : IO TIn := do pure ⟨← s.rand, v, d.tks.head!.1, d.tks.head!.2⟩
def cast : IO Cast := do
  let a ← s.seed 1; let b ← s.seed 2; let c ← s.seed 3; let q1 ← s.seed 4; let q2 ← s.seed 5; let q3 ← s.seed 6; let hk ← s.seed 7
  pure ⟨a, b, c, q1, q2, q3, hk, solo a, solo b, solo c, ⟨1, 2, [q1.key, q2.key, q3.key], ← s.rand⟩, solo hk⟩
/-- One spender pays v of note o to account t; the rest is change, cap 5, fee 2. -/
def simple (d : Seed) (o : Note) (t : Acct) (v : Nat) (an : Nat × W) (mode := 0) : IO (Pend × Note × Note) := do
  let x ← s.to t v; let y ← s.own (solo d) (o.v - v - 5); let f ← s.own (solo d) 5 .fee
  pure (← s.pay [{ G := ← s.grp (solo d) [← s.sp o, x, y, f], seeds := [d] }] 2 an mode, x.o, y.o)
def actionFree (k : Cast) (an : Nat × W) : IO Pend := do s.pay [{ G := ← s.grp k.K [← s.to k.K 0 .fee], seeds := [k.hk], dev := false }] 0 an
def tip : IO (Nat × W) := do let t ← s.svc.tip; if s.c.names (← s.ht) t.1 then pure t else pure (t.1 - 1, ← s.svc.lastOf (t.1 - 1))
/-- A payment and an aggregate through every private row. ch > 0: a cheat, in three groups. 1-12: X is an output whose value is not counted; 20-25: X is paid by counting the spend twice; 30-35: no extra output; a bank, an anchor or a merge is wrong. -/
def fused (k : Cast) (d : Seed) (o : Note) (t0 : Nat × W) (ch := 0) (ex := true) : IO Pend := do
  let c := s.c; let a := d.acct; let y ← s.sp o; let o := y.o; let tw := 20 ≤ ch ∧ ch < 30
  let g ← s.grp a ([y, ← s.to k.C 10, ← s.to k.B 10, ← s.own a (o.v - 25), ← s.own a 5 .fee] ++ [← s.to k.K o.v].take (if 0 < ch ∧ ch < 30 then 1 else 0))
  let x := { s.effOf [g] [] [] [] with vb := 0 }; let m := s.e x.m; let tx ← s.on x; let (ak, nk, _) := s.e (a.addr (y.own.getD 0)); let (sec, cm, mq) ← s.secret o ak nk
  let un := fun e => do let (q, w) ← s.svc.look 0 (if ch = 30 ∧ e + 2 = t0.1 then e + 1 else e) (s.e (nf mq e)); s.push (.own w e) sec q
  let (q, w) ← s.svc.has 0 y.em cm; let mut sp ← s.push (.oldOpen w) (← un y.em) q
  for e in List.range' (y.em + 1) (t0.1 - y.em - 1) do sp ← s.push .liveExtend sp (← un e)
  let sf := fun (r : Ref × W × W × W) => do let some n := (← s.dag.get)[r.1.i]? | throw (IO.userError "n")
                                            pure (← s.push (.soft n.1) n.2.1, r.1.ws.head!, r.2)
  let tp ← s.tip; let oa := if ch = 31 then tp.2 else t0.2
  let L ← (← s.spendAct sec (← s.shift sp t0.2) y.theta ak nk) :: (← ([1, 2, 3, 5].take (g.items.length - 2)).mapM fun i => s.outAct g.items[i]!.o (s.blinds g i).1 (s.blinds g i).2.1 oa) |>.mapM sf
  let D := fun i => L[i]!.2.1; let X := fun (n : Nat) => if ch = n then D 4 else 0; let z : Sets := ⟨1, [], [], [], 0⟩; let mg := fun i j => s.push (.merge z) (some i) (some j)
  let pd := fun (l : List W) => l ++ .replicate (c.ch - l.length) 0; let rt := fun e l => s.e (chunks c e l); let v0 := pd []
  let fo := g.items[4]!.o.at tx; let fe := if ch = 31 ∨ ch = 34 then tp.1 else t0.1; let cn := s.e (fo.change 2 fe); let f := s.e (do fRoot x.fcw 2 (← cn.cm) 0 fe tx)
  let b : Body := ⟨x, x.rks.map fun r => ((L.find? (·.2.2.1 = r)).map (·.2.2.2)).getD (0, 0), 2, s.e cn.cm⟩
  s.note' cn
  s.pages.modify (⟨0, b, x.rks.filterMap fun r => ((L.zip [0, 1, 2, 3, 5]).find? (·.1.2.2.1 = r)).map fun (_, i) => let u := g.items[i]!
    ⟨⟨i = 0, if i = 0 then u.o else u.o.at tx, u.theta, (s.blinds g i).2.1⟩, nk, u.em, t0.1, [u.o.rcm, u.o.pk, num u.o.v, r]⟩, fo, (s.blinds g 4).2.1, fe, cn, 999, 5, tx⟩ :: ·)
  let lA := pd [D 0, X 1]; let A ← s.push (.pack ⟨0, 0, 0, lA⟩) (← if ch = 20 then mg L[0]!.1 L[0]!.1 else pure L[0]!.1)
  let A ← if ch = 25 then do s.push (.pack ⟨1, 0, rt 0 lA, []⟩) (← s.push (.loosen (lA ++ lA)) (← s.push (.graft ⟨0, 1, rt 0 lA, []⟩ ⟨0, 0, 0, lA⟩ 1 [rt 0 lA]) (← mg (← s.push (.loosen lA) A) L[0]!.1)))
    else do s.push (.pack ⟨2, 0, rt 0 lA, []⟩) (← s.push (.loosen lA) (← s.push (.pack ⟨0, 2, rt 0 lA, []⟩) (← s.push (.loosen lA) A)))
  let lA' := pd [D 0, X 1 + X 3]; let lB := lA' ++ pd [D 1, X 2]
  let B ← s.push (.graft ⟨0, 1, rt 0 lA', []⟩ ⟨0, 0, 0, pd [D 1, X 2]⟩ 1 [rt 0 lA']) (← mg (← s.push (.loosen lA) A) (← if ch = 21 then mg L[1]!.1 L[0]!.1 else pure L[1]!.1))
  let B ← if ch = 22 then do s.push (.graft ⟨1, 1, rt 1 lB, []⟩ ⟨0, 0, 0, lA⟩ 0 [rt 0 (pd [D 1])]) (← mg (← s.push (.loosen lB) B) L[0]!.1) else pure B
  let lC := lB ++ pd [D 2, X 4] ++ pd [X 5]
  let C ← s.push (.graft ⟨1, 2, rt 1 lB, []⟩ ⟨0, 0, 0, pd [D 2, X 4]⟩ 2 [rt 1 lB, rt 0 (pd [X 5])]) (← mg (← s.push (.loosen lB) B) L[2]!.1)
  let lC' := lC.dropLast ++ [X 6]; let P ← s.push (.pack ⟨2, 3, rt 2 lC', []⟩) (← s.push (.loosen lC) C); let lP := lC' ++ v0 ++ v0 ++ v0 ++ pd [X 7 + X 8]
  let Q ← if ch = 31 then do mg L[3]!.1 (← s.push (.spill lP) P) else do mg (← s.push (if ch = 8 then .loosen lP else .spill lP) P) L[3]!.1
  let Q ← if tw then mg Q L[4]!.1 else pure Q
  let Q ← if ch = 23 ∨ ch = 24 then mg Q L[0]!.1 else pure Q
  let Q ← if ch = 35 then (List.range 14).foldlM (fun q _ => mg q q) Q else pure Q
  let nm := fun kd l => s.e ((olist c kd l).name c); let tie' := fun (_ : Bool) kd l (ds : List (List W)) i => s.push (.exact ⟨2, [], [], fill c l, nm kd l⟩ (ds.map fun u => (nm kd u, fill c u))) (some i)
  let tie := tie' false
  let w1 := f :: D 3 :: nz (lP ++ [X 9, if tw then D 4 else 0])
  let U ← tie' ex .act w1 [if ch = 23 then [D 0] else []] (← s.push (.feeJoin fo (s.blinds g 4).2.1 2 0 fe 999 5 z) Q)
  let op := (List.range g.items.length).map (s.opening g); let c0 := s.e (h .c0 []); let ls := op.map (s.linkOf a); let sg := (← s.approve { G := g, seeds := [d], dev := a ≠ k.K } x).1
  let S ← s.push (.loosen v0) (← s.push (.authSign (s.signW a m (s.e (links c0 ls)) 0 1 0 sg.head!.2)))
  let S1 ← s.push (.authWalk (s.e a.avk) m (some 1) (s.e (links c0 (ls.take 2))) (op.drop 2) z) S; let S ← s.push (.authWalk (s.e a.avk) m none c0 (op.take 2) z) S1
  let w1 := w1 ++ nz [X 10]; let ar := ls.map fun l => s.e (aRoot m l); let w2 := sorted (w1 ++ ar ++ nz [X 11, X 12])
  let J ← mg (← s.push (.loosen (fill c w1)) U) (if ch = 32 then S1 else S)
  let J ← if ch = 33 then mg J S else pure J
  let V ← if ch = 12 then pure J else tie .act w2 [] J
  let st ← s.close ⟨V, oa, w2⟩; let t ← s.tip; let lt ← s.svc.lastOf t0.1; let an := if ch = 34 ∨ ch = 31 then t else (t0.1, lt); let p ← s.actionFree k an
  let gi ← s.grp k.K [← s.to k.K 0 .fee]; let xi := s.effOf [gi] [] [] []; let (bi, ri) ← s.bundle [gi] xi 0 an 0; let ri ← sf (ri, 0, 0, 0)
  let ai ← s.auths k.K (s.e xi.m) [s.opening gi 0] (← s.approve { G := gi, seeds := [k.hk], dev := false } xi).1 9 none; let wi := [s.e (bi.word c an.1)]
  let p ← s.absorb ⟨(bi, []), ⟨← tie .wd wi [] (← s.push (.soft .close) (← tie .act (sorted (ri.2.1 :: ai.ws)) [] (← mg ri.1 (← s.push (.loosen (fill c ai.ws)) ai.i)))), an.2, wi⟩, []⟩ p
  let lf ← (if ch = 34 then pure else (s.liftTo · an.2)) { st with i := ← s.push (.loosen (fill c st.ws)) st.i }
  let dr := s.e (p.guests.head!.1.word c an.1); let w3 := sorted (st.ws ++ p.st.ws.erase dr); let Y ← tie .wd w3 [if ex then [] else [dr]] (← mg (← s.push (if ex then .keep (pthOf s.E c wi.head! (olist c .wd p.st.ws)).get! wi.head! else .loosen (fill c p.st.ws)) p.st.i) lf.i)
  pure ⟨p.tx, ⟨Y, an.2, w3⟩, [(b, [])]⟩
/-- Returns notes that are still unspent at the end: A's (old, new), B's, Q's; and a spent one of A with its payment. -/
def honest (k : Cast) : IO (List Note × Note × Pend) := do
  let E := 2 ^ s.c.lgE
  -- epoch 0
  s.mine []
  let as ← [300, 200, 100, 50, 40, 60, 70, 80, 90, 95, 85, 65].mapM (s.own k.A ·); let f1 := { ← s.own k.A 30 .fee with fm := 4 }; let c1 := { f1.o with v := 26 }; let n := fun i => as[i]!.o
  let c0 ← s.coin k.a 2000
  let m1 ← s.pay [{ G := ← s.grp k.A (as ++ [f1]) [c0], seeds := [k.a], batch := 4 }] 4 (← s.tip) (tin := [c0]) (tout := [(5, 725)]) (memo := [9, 9])
  let bs ← [200, 100, 55].mapM (s.to k.B ·); let qs ← [150, 45].mapM (s.to k.Q ·)
  let m2 ← s.pay [{ G := ← s.grp k.K (bs ++ qs ++ [← s.to k.K 0 .fee]), seeds := [k.hk], dev := false }] 0 (← s.tip) (tin := [← s.coin k.hk 600])
  s.mine [m1, m2]; let t1 ← s.tip
  let (p1, _, a1c) ← s.simple k.a (n 0) k.B 250 (← s.tip) 3
  let ci ← s.coin k.a 77; let x : Eff := ⟨[ci], [(6, 70)], [], 0, false, 0, [], 0, []⟩
  let (_, ts) ← s.approve { G := ← s.grp k.A [] [ci], seeds := [k.a] } x
  s.mine [p1] [⟨⟨x, [], 0, 0⟩, ts.map (·.2), none⟩]
  let (p2, c2, _) ← s.simple k.b bs[0]!.o k.C 120 t1; let (p3, _, _) ← s.simple k.a c1 k.C 10 (← s.tip); let t ← s.tip
  s.mine [← s.absorb (← s.absorb (← s.actionFree k t) (← s.lift p2 t.2)) p3]
  s.skipTo E
  -- epoch 1: an anchor of the epoch before; an old note; an aggregate carried by a payment, with a cut
  let (p4, b4, _) ← s.simple k.a a1c k.B 20 (0, ← s.svc.lastOf 0); s.mine [p4]
  let (p5, _, _) ← s.simple k.a (n 1) k.C 100 (← s.tip) 3; let (p5', _, _) ← s.simple k.b b4 k.A 7 (← s.tip); s.mine [p5, p5']
  let t ← s.tip
  let cb ← s.pay [{ G := ← s.grp k.K [← s.to k.C 33, ← s.to k.K 0 .fee], seeds := [k.hk], dev := false }] 0 t (tin := [← s.coin k.hk 33])
  let (p6, _, _) ← s.simple k.c c2 k.A 30 t 1; let (p7, _, _) ← s.simple k.a (n 5) k.B 30 t; let (p8, _, _) ← s.simple k.b bs[2]!.o k.A 30 t 2
  s.mine [← s.cut (← s.absorb cb (← s.absorb (← s.absorb p6 p7) p8)) p7.tx.1 t.1]; s.mine [← s.lift p7 (← s.tip).2]
  -- epoch 2 is empty
  s.skipTo (3 * E)
  let (p9, _, _) ← s.simple k.a (n 2) k.B 50 (← s.tip); s.mine [p9]
  let gb ← s.grp k.B [← s.sp bs[1]!.o, ← s.own k.B 40]; let (th, au, _) := s.blinds gb 1
  let ga ← s.grp k.A [← s.sp (n 3), ← s.to k.C 60, { ← s.own k.A 50 .fee with fm := 12 }]
  s.mine [← s.pay [{ G := ga, seeds := [k.a], seen := [⟨false, gb.items[1]!.o, th, au⟩], far := [s.farOf gb 0] }, { G := gb, seeds := [k.b], far := [s.farOf ga 2] }] 10 (← s.tip) 1]
  let gq ← s.grp k.Q [← s.sp qs[0]!.o, ← s.to k.C 60, ← s.to k.B 20, ← s.own k.Q 64, ← s.own k.Q 6 .fee, ← s.to k.B 0]
  s.mine [← s.pay [{ G := gq, seeds := [k.q1, k.q3], batch := 2 }] 1 (← s.tip) 2]
  -- approved once in epoch 3, proved again two epochs on with the same Auths, another fee, a lift of the Bun
  let g ← s.grp k.A [← s.sp (n 6), ← s.to k.B 60, { ← s.own k.A 10 .fee with em := 5 }]; let x := s.effOf [g] [] [] []
  let au ← s.auths k.A (s.e x.m) ((List.range 3).map (s.opening g)) (← s.approve { G := g, seeds := [k.a] } x).1 1 none
  let _ ← s.close (← s.merge (← s.bundle [g] x 1 (← s.tip) 0).2 au)
  s.skipTo (4 * E + 1); let t ← s.tip; s.mine [← s.actionFree k t]; s.mine [← s.fused k k.a (n 11) t]
  let g1 ← s.grp k.A [← s.sp (n 4), ← s.own k.A 5 .fee]; let g2 ← s.grp k.Q [← s.sp gq.items[3]!.o, ← s.own k.Q 14]
  s.mine [← s.pay [{ G := g1, seeds := [k.a], batch := 0 }, { G := g2, seeds := [k.q2, k.q3], batch := 0 }] 5 (← s.tip) 2 (tout := [(8, 85)]) (exp := 4 * E + 3)]
  s.skipTo (5 * E + 2)
  let t ← s.tip; let (b, r) ← s.bundle [g] x 3 t 3; s.mine [← s.actionFree k t]
  if (← s.ht) % E = 0 then throw (IO.userError "seam")
  let st ← s.close (← s.merge (← s.liftTo r (← s.tip).2) au); s.mine [⟨(b, []), st, []⟩]
  pure ([n 7, n 8, gb.items[1]!.o, qs[1]!.o, n 9, n 10], n 2, p9)
end Sim
end RunHarness
