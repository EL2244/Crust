import ExecutableRuns.WorldRun
/-! Attacks on the model, each of which must be refused on its way to a block. want = true marks a control (or a stated limit) that must be accepted.
The vectors that call prs test the device alone. -/
open RunHarness PrimeDesign
deriving instance Inhabited for Tx, Page
variable {Hi : Hist}
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
def suite (nm : String) (isBuilder : Bool) (s : Sim Hi) : IO Unit := do
  let k ← s.cast; let (ns, _, _) ← s.honest k; let c := s.c; let e6 : Nat := 6; let e7 := e6 + 1; let e8 := e6 + 2
  let cnt ← IO.mkRef (0, 0, 0)
  let att := fun (n : String) (want : Bool) (act : IO Unit) => do
    let back ← s.save
    let r ← try act; pure "taken" catch e => pure (toString e)
    let ok := if want then r = "taken" else r.startsWith "FAIL"
    let cl ← if r = "taken" ∧ (!want ∨ n.endsWith "!") then do
        let got := (← s.obs.get).toList.filterMap fun | .stamp a Y => some (a, Y) | _ => none
        let l ← s.check [k.a, k.b, k.c, k.q2, k.q3] [k.A, k.B, k.C, k.Q] fun a Y _ => (a, Y) ∈ got; pure s!" failed clauses {(l.1.filter (!·.2)).map (·.1)}" else pure ""
    let ok := ok && (!want || cl = "" || cl.endsWith "[]")
    IO.println s!"{nm} {if ok then "ok " else "BAD"} {if want then "+" else "-"} {n}: {r}{cl}"; (← IO.getStdout).flush
    cnt.modify fun (a, b, d) => (a + (!want).toNat, b + want.toNat, d + (!ok).toNat); back
  let go := fun (p : Pend) => s.mineTx true (s.txsOf p)
  let keys := fun (a : Acct) (o : Note) => do let o ← s.fin o; let z := s.e (a.addr (← s.idx o)); pure (o, z.1, z.2.1, ← s.e0 o)
  let nfs := fun (a : Acct) (o : Note) => do let (o, ak, nk, e0) ← keys a o; let mq := s.e (master o ak nk); let _ := e0; pure fun y => s.e (nf mq y)
  let spendOn := fun (d : Seed) (o : Note) (e0 : Nat) (z : Nat × Nat) (t : Option (Nat × W)) => do
    let .liveHd _ e a ← s.obj z.2 | throw (IO.userError "obj")
    let g ← s.grp d.acct [⟨.spend, o, some (← s.idx o), ← s.rand, 0, e0, 0⟩, ← s.to k.K (o.v - 5), ← s.own d.acct 5 .fee]
    go (← s.pay [{ G := g, seeds := [d] }] 1 (t.getD (e, a)) (ov := z))
  let again := fun (d : Seed) (o : Note) (e mode : Nat) (own : Bool) => do
    let (o, ak, nk, e0) ← keys d.acct o; let l ← s.svc.lastOf e; spendOn d o e0 (← s.liveHd o ak nk e0 e mode) (if own then none else some (e, l))
  -- stage: epoch 6 holds three spends (first, middle, last stamp) and new notes
  let (n7, n8, b4, u1, u2) := (ns[0]!, ns[1]!, ns[2]!, ns[4]!, ns[5]!)
  s.mine [(← s.simple k.b b4 k.C 10 (← s.tip)).1, ← s.actionFree k (← s.tip)]
  let p7 := (← s.simple k.a n7 k.C 10 (← s.tip)).1; s.mine [p7]
  att "respend in the same epoch" false (do again k.a n7 (← s.tip).1 0 false)
  let va ← [500, 300].mapM (s.to k.A ·); let vq ← s.to k.Q 200; let vk ← [100, 60].mapM (s.to k.K ·)
  let gm ← s.grp k.K (va ++ vk ++ [vq, ← s.to k.K 0 .fee])
  let cm0 ← s.coin k.hk 1160; s.mine [← s.pay [{ G := gm, seeds := [k.hk], dev := false }] 0 (← s.tip) (tin := [cm0])]
  s.mine [← s.actionFree k (← s.tip), (← s.simple k.a n8 k.C 10 (← s.tip)).1]; s.mine []
  att "respend on last epoch's anchor" false (again k.a n7 e6 0 false)
  att "old note on last epoch's anchor" true (again k.a u1 e6 0 false)
  s.mine []; s.mine [← s.actionFree k (← s.tip)]; s.skipTo 32; s.mine [← s.actionFree k (← s.tip)]; s.mine []
  let t7 := (e7, ← s.svc.lastOf e7); let t ← s.tip
  -- double spends: window passed, only absence in epoch 6 stands
  for own in [true, false] do att s!"unspent old note own={own}" true (again k.a u1 e7 1 own)
  for (d, o, w) in [(k.b, b4, "first"), (k.a, n7, "middle"), (k.a, n8, "last")] do
    let f ← nfs d.acct o
    for m in if w = "middle" then (if isBuilder then List.range 20 ++ List.range' 23 6 else List.range 13) else if isBuilder then [2, 5] else [1] do
      for own in [true, false] do att s!"respend {w} cheat {m} own={own}" false (do s.svc.cheat m e6 (f e6); again d o e7 0 own)
  att "fused!" true do go (← s.fused k k.hk vk[0]!.o t)
  for m in List.range' 1 12 ++ [20, 21, 22, 23, 24, 25, 32, 33, 35] do att s!"fused, cheat {m}" false do go (← s.fused k k.hk vk[0]!.o t m)
  att "fused, drop for keep!" true do go (← s.fused k k.hk vk[0]!.o t 0 false)
  att "fused respend" false do go (← s.fused k k.a n7 t7)
  att "fused respend, own on the next bank" false do go (← s.fused k k.a n7 t 30)
  for m in [31, 34] do att s!"fused respend, two anchors {m}" false do go (← s.fused k k.a n7 (e6, ← s.svc.lastOf e6) m)
  let (o, ak, nk, e0) ← keys k.A n7; let f ← nfs k.A n7; let y ← s.rand; let f' := fun e => if e = e6 then y else f e
  let at1 := s.liveHd o ak nk e0 (e0 + 1) 0; let at6 := s.liveHd o ak nk e0 e6 0
  let over := fun (z : Nat × Nat) (sg sec : Nat) (t : Nat × W) => do spendOn k.a o e0 (z.1, ← s.push .liveExtend z.2 (← s.push .bind sg sec)) t
  att "join with a free list" false do let z ← at1; over z (← s.push (.clearJoin [f e6]) (← s.segment 0 false f (e0 + 1) e6) (← s.segment 0 false f' e6 e7)) z.1 t7
  att "join with a short list" false do let z ← at1; over z (← s.push (.clearJoin []) (← s.segment 0 false f (e0 + 1) e6) (← s.segment 0 false f' e6 e7)) z.1 t7
  att "bind on other values" false do let z ← at6; over z (← s.segment 0 false f' e6 e7) z.1 t7
  att "bind under another note" false do
    let z ← at6; let (o', a', n', _) ← keys k.A u1; over z (← s.segment 0 false (← nfs k.A u1) e6 e7) (← s.secret o' a' n').1 t7
  att "live extend skips an epoch" false do let z ← at6; over z (← s.segment 0 false f e7 e8) z.1 t
  att "join skips an epoch" false do let z ← at1; over z (← s.push (.clearJoin [f e6, f e7]) (← s.segment 0 false f (e0 + 1) e6) (← s.segment 0 false f e7 e8)) z.1 t
  att "segment extended on the next epoch's bank" false do
    let z ← at1; let (q, w) ← s.svc.look 0 e7 (f e6); over z (← s.push (.clearExtend w (f e6)) (← s.segment 0 false f (e0 + 1) e6) q) z.1 t
  let off := s.svc.cheat (if isBuilder then 6 else 9) e6 (f e6)
  att "made-up epoch, then a clear extend" false do off; let z ← at1; over z (← s.segment 0 false f (e0 + 1) e8) z.1 t
  att "made-up epoch, then a join" false do off; let z ← at1; over z (← s.push (.clearJoin [f e7]) (← s.segment 0 false f (e0 + 1) e7) (← s.segment 0 false f e7 e8)) z.1 t
  att "made-up epoch, then a live extend" false do off; let z ← s.liveHd o ak nk e0 e7 0; over z (← s.segment 0 false f e7 e8) z.1 t
  att "chain with another head" false do let z ← at6; over z (← s.segment 0 false f' e6 e8) z.1 t
  let rg := ranged s.E c s.dag s.obs
  let fakeSeg := do let i ← s.segment 0 false f' e6 e7; match ← s.obj i with
    | .seg lo es en hi _ => pure (i, Obj.seg lo es en hi (s.e (seq es [f e6]))) | _ => throw (IO.userError "seg")
  att "Range: made-up segment" false do let z ← at6; let (i, q) ← fakeSeg; over z (← rg [i] 0 q) z.1 t7
  att "Range: opened from Empty" false do let z ← at6; let (_, q) ← fakeSeg; over z (← s.push (.rangeOpen q 0 []) (← s.push .rangeEmpty)) z.1 t7
  for v in [0, 1] do att s!"Range: Sub to a made-up leaf {v}" false do
    let z ← at6; let (i, q) ← fakeSeg; let top ← if v = 0 then s.push .rangeEmpty else s.push .rangeStart i
    over z (← s.push (.rangeOpen q 0 []) (← s.push (.rangeSub (s.e q.leaf) 0 false) top)) z.1 t7
  att "Range: segment stretched" false do
    let z ← at6; let i ← s.segment 0 false f e7 e8
    let .liveHd _ _ a ← s.obj z.2 | throw (IO.userError "sp")
    let .seg _ _ en hi _ ← s.obj i | throw (IO.userError "seg")
    over z (← rg [i] 0 (some (Obj.seg a e6 en hi (s.e (seq e6 [f e6, f e7]))))) z.1 t
  att "Range: a stamp as a leaf" false do let _ ← s.push .rangeStart (← s.actionFree k t).st.i
  att "Range: a live header opened" false do
    let z ← at6
    let .liveHd id _ _ ← s.obj z.2 | throw (IO.userError "sp")
    spendOn k.a o e0 (z.1, ← s.push (.rangeOpen (.liveHd id e8 t.2) 0 []) (← s.push .rangeEmpty)) t
  att "shift and cross" true (again k.a u1 e7 3 false)
  let crs := fun (z : Nat × Nat) (sg sec : Nat) (t : Nat × W) => do spendOn k.a o e0 (z.1, ← s.push .cross z.2 (← s.push .bind sg sec)) t
  let end6 := do let z ← at6; pure (z.1, ← s.shutAt (← s.shift z.2 (← s.svc.lastOf e6)) e6)
  att "cross on the next epoch's segment" false do let z ← end6; crs z (← s.segment 0 false f e7 e8) z.1 t
  att "cross on a late-starting bank" false do let z ← end6; s.svc.cheat 18 e6 (f e6); crs z (← s.segment 0 false f e6 e7) z.1 t7
  att "cross under another note" false do let z ← end6; let (o', a', n', _) ← keys k.A u1; crs z (← s.segment 0 false (← nfs k.A u1) e6 e7) (← s.secret o' a' n').1 t7
  att "cross from a made-up birth" false do
    s.svc.cheat 20 0 0; let z ← s.liveHd o ak nk e7 e7 0
    let .secret _ _ _ mq ← s.obj z.1 | throw (IO.userError "sec")
    spendOn k.a o e7 (z.1, ← s.push .cross (← s.shutAt z.2 e7) (← s.push .bind (← s.segment 0 false (fun y => s.e (nf mq y)) e7 e8) z.1)) t
  for m in [30, 31, 34] do att s!"shift over a seam {m}" false do let z ← end6; s.svc.cheat m 0 0; spendOn k.a o e0 (z.1, ← s.shift z.2 t.2) t
  if !isBuilder then
    att "shut of the next epoch from this epoch's end" false do let z ← at6; crs (z.1, ← s.shutAt (← s.shift z.2 (← s.svc.lastOf e6)) e7) (← s.segment 0 false f e7 e8) z.1 t
    att "next epoch's file under this entry, lift on" false do s.svc.cheat 11 e6 0; let z ← at6; let (q, w) ← s.svc.look 0 e6 (f e7); over z (← s.push (.clearOpen w (f e7)) q) z.1 t
    att "spend on the shut word" false do spendOn k.a o e0 (← end6) none
    att "stamp on the shut word" false do
      let p ← s.actionFree k t7; let i ← s.shutAt p.st.i e7
      let .stamp a _ ← s.obj i | throw (IO.userError "st")
      go { p with st := { p.st with i := i, a := a } }
    att "shut twice" false do let z ← end6; crs (z.1, ← s.shutAt z.2 e7) (← s.segment 0 false f e7 e8) z.1 t
    att "shut before the end" false do
      let (o, ak, nk, e0) ← keys k.A u1; let z ← s.liveHd o ak nk e0 e6 0
      spendOn k.a o e0 (z.1, ← s.push .cross (← s.shutAt z.2 e6) (← s.push .bind (← s.segment 0 false (← nfs k.A u1) e6 e7) z.1)) t7
    att "lift from the empty word" false do go (← s.lift (← s.actionFree k (t.1, s.e (h .em []))) t.2)
    att "lift from an inner node" false do
      let en := ((Hi.seen (← s.view.get).st).reverse.lookup e8).getD 0; let n := ((← s.view.get).arch.flatten.getLast!).1
      let p ← s.actionFree k (t.1, s.e do h .ys [en, ← h .st [en, num e8, n]]); s.svc.cheat 29 0 0; go (← s.lift p t.2)
  att "anchor two epochs old" false (again k.a n7 e6 0 false)
  for m in [30, 31, 32, 33, 34, 35, 36] do
    att s!"lift over two seams {m}" false do s.svc.cheat m 0 0; spendOn k.a o e0 (← at6) t
    att s!"stamp lift over two seams {m}" false do
      let p ← s.simple k.a n7 k.K 9 (e6, ← s.svc.lastOf e6); s.svc.cheat m 0 0; go (← s.lift p.1 t.2)
  att "gather on two anchors" false do go (← s.absorb (← s.actionFree k t) (← s.simple k.a n7 k.K 9 (e6, ← s.svc.lastOf e6)).1)
  att "merge on two anchors" false do s.svc.cheat 37 0 0; spendOn k.a o e0 (← at6) t
  for own in [none, some t] do
    att s!"reborn at a late epoch {own.isSome}" false do s.svc.cheat 20 0 0; spendOn k.a o e8 (← s.liveHd o ak nk e8 e8 0) own
    att s!"reborn, true e0, late anchor {own.isSome}" false do
      let sec ← s.secret o ak nk; spendOn k.a o e0 (sec.1, ← s.push (.liveOpen (← s.svc.born sec.2.1 e0 e8) e0) sec.1) own
  for e' in [e0, e7] do att s!"old open on a late segment {e'}" false do
    let (sec, cm, mq) ← s.secret o ak nk; let (q, w) ← s.svc.has 0 e0 cm
    spendOn k.a o e' (sec, ← s.push (.oldOpen w) (← s.push .bind (← s.segment 0 false (fun y => s.e (nf mq y)) e7 e8) sec) q) t
  att "one note twice in a block, two epochs" false do s.mineTx true (s.txsOf (← s.simple k.a u1 k.K 9 t7).1 ++ s.txsOf (← s.simple k.a u1 k.K 8 t).1)
  att "one note twice under a stamp" false do go (← s.absorb (← s.simple k.a u1 k.K 9 t).1 (← s.simple k.a u1 k.K 8 t).1)
  -- inflation by the holder of K
  let c0 := s.e (h .c0 [])
  let sign := fun (a : Acct) (d : Seed) (m : W) (op : List (Bool × W × W)) => toySign d.alg d.key.1 (s.e do h .msg [m, ← links c0 (op.map (s.linkOf a)), ← a.avk])
  let ops := fun (g : Group) => (List.range g.items.length).map (s.opening g)
  let kau := fun (x : Eff) (op : List (Bool × W × W)) => let m := s.e x.m; s.auths k.K m op [(0, sign k.K k.hk m op)] 9 none
  let done := fun (b : Body) (r : Ref) (au : List Ref) => do go ⟨(b, b.eff.ins.map fun i => toySign i.alg i.key (s.e do h .tsig [← b.eff.m, i.id])), ← s.close (← (au.mergeSort (swap ·.a ≤ swap ·.a)).foldlM s.merge r), []⟩
  let kg := fun (v : Nat) => do s.grp k.K [← s.sp vk[0]!.o, ← s.to k.K v, ← s.to k.K 5 .fee]
  let kp := fun (g : Group) (x : Eff) (fee : Nat) (ov : Option (Nat × Nat)) => do let (b, r) ← s.bundle [g] x fee t 0 ov; done b r [← kau x (ops g)]
  let flat := fun (g : Group) => { s.effOf [g] [] [] [] with vb := 0 }
  att "pays 95 of 95" true do let g ← kg 95; kp g (flat g) 5 none
  att "pays 96 of 95" false do let g ← kg 96; kp g (flat g) 5 none
  att "fee above cap" false do let g ← kg 95; kp g (flat g) 6 none
  att "output above MAX wraps" false do let g ← s.grp k.K [← s.to k.K (2 ^ 72 - 51), ← s.to k.K 50, ← s.to k.K 1 .fee]; kp g (flat g) 1 none
  att "cap above MAX wraps" false do let g ← s.grp k.K [← s.to k.K 0, ← s.to k.K (2 ^ 72) .fee]; kp g (flat g) 50 none
  let parts := fun (g : Group) (x : Eff) => do
    let tx ← s.on x; let (o, ak, nk, e0) ← keys k.K vk[0]!.o; let z ← s.liveHd o ak nk e0 t.1 0; let a ← s.spendAct z.1 z.2 (s.blinds g 0).1 ak nk
    let u ← s.outAct g.items[1]!.o (s.blinds g 1).1 (s.blinds g 1).2.1 t.2; let fo := g.items[2]!.o.at tx; let cn := s.e (fo.change 1 t.1); let chg := s.e cn.cm
    let b : Body := ⟨x, x.rks.map fun r => if r = a.2.1 then a.2.2 else u.2.2, 1, chg⟩
    s.pages.modify (⟨0, b, x.rks.map fun r => if r = a.2.1 then ⟨⟨true, o, (s.blinds g 0).1, ak⟩, nk, e0, t.1, []⟩ else
      let y := g.items[1]!.o; ⟨⟨false, y.at tx, (s.blinds g 1).1, (s.blinds g 1).2.1⟩, 0, 0, 0, [y.rcm, y.pk, num y.v, r]⟩, fo, (s.blinds g 2).2.1, t.1, cn, 999, fo.v, tx⟩ :: ·)
    pure (b, ← s.liftTo a.1 t.2, u.1, s.e (fRoot x.fcw 1 chg x.vb t.1 tx))
  let with_ := fun (l r o : List W) => ({ (s.sets .act o []).1 with l := fill c l, r := fill c r } : Sets)
  let joinParts := fun (g : Group) (x : Eff) (a : Ref) (l o : List W) => do
    pure (⟨← s.push (.feeJoin (g.items[2]!.o.at (s.e x.txid)) (s.blinds g 2).2.1 1 x.vb t.1 999 5 (with_ l [] o)) a.i, t.2, sorted o⟩ : Ref)
  att "by parts" true do let g ← kg 95; let x := flat g; let (b, a, u, f) ← parts g x; let m ← s.merge a u; done b (← joinParts g x m m.ws (f :: m.ws)) [← kau x (ops g)]
  att "spend counted twice, root kept" false do
    let g ← kg 195; let x := flat g; let (b, a, u, f) ← parts g x; let m ← s.merge (← s.merge a a) u; done b (← joinParts g x m m.ws (f :: m.ws)) [← kau x (ops g)]
  for v in [0, 1, 2] do att s!"spend counted twice, root dropped {v}" false do
    let g ← kg 195; let x := flat g; let (b, a, u, f) ← parts g x
    let m ← if v = 2 then s.merge (← s.merge a a) u else do s.merge ⟨← s.push (.merge (with_ a.ws (if v = 0 then a.ws else []) a.ws)) a.i a.i, t.2, a.ws⟩ u
    done b (← joinParts g x m m.ws (f :: m.ws.eraseDups)) [← kau x (ops g)]
  for v in [0, 1, 2, 3, 4] do att s!"output root slipped in {v}" false do
    let g ← kg 500; let x := { flat g with vb := 95 }; let (b, a, u, f) ← parts g x; let au ← kau x (ops g)
    if v < 2 then done b (← joinParts g x a (if v = 0 then a.ws else sorted (a.ws ++ u.ws)) (f :: a.ws ++ u.ws)) [au]
    else let r ← joinParts g x a a.ws (f :: a.ws)
         if v = 2 then done b r [u, au] else if v = 3 then done b r [au] else
         done b ⟨← s.push (.merge (with_ r.ws au.ws (r.ws ++ au.ws ++ u.ws))) r.i au.i, t.2, sorted (r.ws ++ au.ws ++ u.ws)⟩ []
  att "close on Act" false do let g ← kg 500; let x := flat g; let (b, a, u, _) ← parts g x; done b (← s.merge a u) []
  att "fee step twice" false do let g ← kg 95; let x := flat g; let (b, a, u, f) ← parts g x; let m ← s.merge a u; let r ← joinParts g x m m.ws (f :: m.ws); done b (← joinParts g x r r.ws (f :: r.ws)) []
  att "no approval at all" false do let g ← kg 95; let (b, r) ← s.bundle [g] (flat g) 5 t 0; done b r []
  let ph ← s.to k.K 1000000; let pz := s.e (k.K.addr (← s.idx ph.o)); let pg := fun e => do s.grp k.K [⟨.spend, ph.o, some (← s.idx ph.o), 3, 0, e, 0⟩, ← s.to k.K 999995, ← s.to k.K 5 .fee]
  att "phantom: another word's path" false do
    let w := ((← s.view.get).ch.bodies.getLast!).2.chg; s.svc.cheat 21 0 w; let g ← pg e8; kp g (flat g) 5 none
  att "phantom: old open" false do let g ← pg e6; kp g (flat g) 5 none
  att "phantom: attached to a real live header" false do
    let (o, ak, nk, e0) ← keys k.K vk[0]!.o; let g ← pg e0; kp g (flat g) 5 (some ((← s.secret ph.o pz.1 pz.2.1).1, (← s.liveHd o ak nk e0 t.1 0).2))
  for e in [e6, e8] do att s!"phantom: made-up list {e}" false do s.svc.cheat 22 e (s.e ph.o.cm); let g ← pg e; kp g (flat g) 5 none
  let raw := fun (z : Nat × Nat) (o : Note) (e0 : Nat) (ak nk be : W) => do
    let .liveHd id _ _ ← s.obj z.2 | throw (IO.userError "sp")
    let gk ← s.grp k.K [← s.to k.K 0 .fee]; let x := { flat gk with vb := o.v, rks := [s.e (rkIn 1 id ak)], outs := [(1, o.v)] }; let tx ← s.on x; let fo := gk.items[0]!.o.at tx; let cn := s.e (fo.change 0 t.1)
    let a ← s.spendAct z.1 z.2 1 ak nk; let j ← s.liftTo a.1 t.2; let (y, l) := s.sets .act j.ws [s.e do fRoot x.fcw 0 (← cn.cm) o.v t.1 tx]
    let b : Body := ⟨x, [a.2.2], 0, s.e cn.cm⟩; s.pages.modify (⟨0, b, [⟨⟨true, o, 1, ak⟩, nk, e0, t.1, []⟩], fo, (s.blinds gk 0).2.1, t.1, cn, 999, fo.v, tx⟩ :: ·)
    done b ⟨← s.push (.feeJoin fo (s.blinds gk 0).2.1 0 o.v t.1 999 fo.v y) j.i, t.2, l⟩ [← kau x ((false, s.e (h .sp [1, id]), be) :: ops gk)]
  let (ko, kak, knk, ke) ← keys k.K vk[0]!.o; let kbe := s.e (h .prf [k.K.vr, ← s.idx ko, 0])
  att "raw withdrawal!" true do raw (← s.liveHd ko kak knk ke t.1 0) ko ke kak knk kbe
  att "secret of a larger note on a true live header" false do let o := { ko with v := 999 }; raw ((← s.secret o kak knk).1, (← s.liveHd ko kak knk ke t.1 0).2) o ke kak knk kbe
  att "value raised" false do let o := { ko with v := 999 }; raw (← s.liveHd o kak knk ke t.1 0) o ke kak knk kbe
  for v in [0, 1] do att s!"respend with another trapdoor {v}" false do
    raw (← s.liveHd ko kak knk ke t.1 0) ko ke kak knk kbe; let o := if v = 0 then { ko with rcm := 5 } else { ko with psi := 5 }; raw (← s.liveHd o kak knk ke t.1 0) o ke kak knk kbe
  let (vo, vak, vnk, ve) ← keys k.A va[0]!.o
  att "victim's note under the thief's pk" false do let o := { vo with pk := ko.pk }; raw (← s.liveHd o kak knk ve t.1 0) o ve kak knk kbe
  for v in [0, 1] do att s!"victim's note under the thief's ak {v}" false do raw (← s.liveHd vo (if v = 0 then vak else kak) vnk ve t.1 0) vo ve kak vnk kbe
  att "equal rcm and nk under another pk give other nullifiers!" true do
    let y ← s.to k.K 7; let g ← s.grp k.K [{ y with o := { y.o with pk := s.e (h .pk [kak, vnk]), rcm := vo.rcm + 0 } }, ← s.to k.K 0 .fee]
    go (← s.pay [{ G := g, seeds := [k.hk], dev := false }] 0 t (tin := [← s.coin k.hk 7]))
    let o := g.items[0]!.o.at (← s.cur.get); let t' ← s.tip; let z ← s.liveHd o kak vnk e8 t'.1 0; let a ← s.spendAct z.1 z.2 1 kak vnk
    if a.2.2 = asc ((← nfs k.A vo) t'.1, (← nfs k.A vo) (t'.1 + 1)) then throw (IO.userError "equal nullifiers")
  att "respend with another nk" false do raw (← s.liveHd ko kak knk ke t.1 0) ko ke kak knk kbe; raw (← s.liveHd ko kak 5 ke t.1 0) ko ke kak 5 kbe
  att "withdrawal larger than proved" false do let g ← kg 0; let x := { flat g with vb := 95 }; let x' := { x with vb := 500, outs := [(1, 500)] }; let (b, r) ← s.bundle [g] x 5 t 0 none t.1 (7, s.e x'.txid); done { b with eff := x' } r [← kau x' (ops g)]
  att "gather from a stale anchor, new fee epoch" false do
    let g ← s.grp k.A [← s.sp n7, ← s.to k.K 75, ← s.own k.A 5 .fee]; let x := flat g; let (b, r) ← s.bundle [g] x 5 (e6, ← s.svc.lastOf e6) 0 none t.1
    go (← s.absorb (← s.actionFree k t) ⟨(b, []), ← s.close (← s.merge r (← s.auths k.A (s.e x.m) (ops g) (← s.approve { G := g, seeds := [k.a] } x).1 9 none)), []⟩)
  att "new note respent under a later birth" false do
    let (p, o, _) ← s.simple k.a u1 k.B 50 t; go p; let t' ← s.tip; let (o, ak, nk, _) ← keys k.B o; let q ← s.simple k.b o k.K 9 t'; s.svc.cheat 20 0 0
    let (sec, cm, _) ← s.secret o ak nk; let g ← s.grp k.B [⟨.spend, o, some (← s.idx o), 4, 0, e8 + 2, 0⟩, ← s.to k.K 45, ← s.own k.B 5 .fee]
    s.mineTx true (s.txsOf q.1 ++ s.txsOf (← s.pay [{ G := g, seeds := [k.b] }] 1 t' (ov := (sec, ← s.push (.liveOpen (← s.svc.born cm (e8 + 2) t'.1) (e8 + 2)) sec))))
  for v in [0, 1] do att s!"Range: made-up child {v}" false do let z ← at6; let (i, q) ← fakeSeg; over z (← rg [i, i] v q) z.1 t7
  let bogus := do let g ← s.grp k.K [← s.to k.K 700, ← s.to k.K 1 .fee]; let (b, _) ← s.bundle [g] (s.effOf [g] [] [] []) 1 t 0; pure { b with eff := flat g }
  for v in [0, 1, 2] do att s!"gather adds a word {v}" false do
    let b ← bogus; let w := s.e (b.word c t.1); let p ← s.actionFree k t; let o := sorted (w :: p.st.ws); let nmo := fun l => s.e ((olist c .wd l).name c)
    let i ← s.push (.gather ⟨0, fill c (if v = 1 then o else p.st.ws), fill c [w], fill c o, nmo o⟩ (nmo []) (fill c [])) p.st.i (if v = 2 then some p.st.i else none)
    go ⟨p.tx, ⟨i, t.2, o⟩, [(b, [])]⟩
  for v in [0, 1, 2] do att s!"keep a word that is not there {v}" false do
    let b ← bogus; let w := s.e (b.word c t.1); let p ← s.actionFree k t; let q := (pthOf s.E c (if v = 0 then w else p.st.ws.head!) (olist c .wd (if v = 0 then [w] else p.st.ws))).get!
    let i ← s.push (.keep q (if v = 2 then p.st.ws.head! else w)) p.st.i
    go ⟨(b, []), ⟨← s.push (.exact ⟨0, [], [], fill c (if v = 2 then p.st.ws else [w]), s.e (name c .wd [w])⟩ []) i, t.2, [w]⟩, []⟩
  for (n, w) in [(36, false), (37, true)] do att s!"hold: own epoch's anchor at block {n}" w do s.skipTo n; go (← s.actionFree k (← s.svc.tip))
  att "gather under a name that its list does not open" false do
    let b ← bogus; let w := s.e (b.word c t.1); let p ← s.actionFree k t; let l := fill c p.st.ws
    go ⟨(b, []), ⟨← s.push (.gather ⟨0, l, [], l, s.e (name c .wd [w])⟩ (s.e (name c .wd [])) (fill c [])) p.st.i, t.2, [w]⟩, []⟩
  att "spent in the block that makes it" false do
    let v ← s.view.get; let (p, o, _) ← s.simple k.a u1 k.B 50 t; go p; let q ← s.simple k.b o k.K 9 (← s.tip)
    s.view.set v; s.blocks.modify (·.pop); s.mineTx true (s.txsOf p ++ s.txsOf q.1)
  -- thefts by a host that holds notes, K and q1
  let tg := fun (a : Acct) (o : Note) => do s.grp a [← s.sp o, ← s.to k.K (o.v - 5), ← s.to k.K 5 .fee]
  let steal := fun (a : Acct) (o : Note) (au : Group → Eff → W → IO (List Ref)) => do
    let g ← tg a o; let x := flat g; let (b, r) ← s.bundle [g] x 5 t 0; done b r (← au g x (s.e x.m))
  let a0 := va[0]!.o; let a1 := va[1]!.o; let avq := s.e k.Q.avk
  let pr := fun (d : Seed) (g : Group) (x : Eff) => do pure (← s.approve { G := g, seeds := [d] } x).1
  att "pressed payment!" true (steal k.A a0 fun g x m => do pure [← s.auths k.A m (ops g) (← pr k.a g x) 9 none])
  att "approved under the thief's policy" false (steal k.A a0 fun g x _ => do pure [← kau x (ops g)])
  att "bad signature" false (steal k.A a0 fun g _ m => do pure [← s.auths k.A m (ops g) [(0, sign k.A k.hk m (ops g))] 9 none])
  let walk := fun (a : Acct) (m : W) (op : List (Bool × W × W)) (first : Option W) (i : Option Nat) => do
    let (z, o) := s.sets .act [] (op.map fun y => s.e (aRoot m (s.linkOf a y))); pure [(⟨← s.push (.authWalk (s.e a.avk) m first c0 op z) i, s.e (do h .on [← a.avk, m]), o⟩ : Ref)]
  let cl := fun (a : Acct) (op : List (Bool × W × W)) => s.e (links c0 (op.map (s.linkOf a)))
  att "thief's key at the victim's place" false (steal k.A a0 fun g _ m => do
    walk k.A m (ops g) (some 1) (← s.push (.authSign { s.signW k.A m (cl k.A (ops g)) 0 1 0 (sign k.A k.hk m (ops g)) with key := k.hk.key })))
  for fs in [none, some 0] do
    att s!"walk with no child {fs.isSome}" false (steal k.A a0 fun g _ m => walk k.A m (ops g) fs none)
    att s!"walk on a closed Auths {fs.isSome}" false (steal k.A a0 fun g x m => do
      let z ← kau x [(false, 1, 2)]; let (y, o) := s.sets .act z.ws ((ops g).map fun y => s.e (aRoot m (s.linkOf k.A y)))
      pure [⟨← s.push (.authWalk (s.e k.A.avk) m fs c0 (ops g) y) z.i, 0, o⟩])
  att "walk under another avk" false (steal k.A a0 fun g _ m => do
    let q := cl k.A (ops g); walk k.A m (ops g) (some 1) (← s.push (.authSign (s.signW k.K m q 0 1 0 (toySign 1 k.hk.key.1 (s.e do h .msg [m, q, ← k.K.avk]))))))
  att "walk adds foreign roots" false (steal k.A a0 fun g x m => do
    let y := (false, 1, 2); let q := cl k.K [y]; let (z, o) := s.sets .act [] ((ops g).map fun y => s.e (aRoot m (s.linkOf k.A y))); let _ := x
    pure [⟨← s.push (.authWalk (s.e k.K.avk) m (some 1) c0 [y] z) (← s.push (.authSign (s.signW k.K m q 0 1 0 (sign k.K k.hk m [y])))), 1, o⟩])
  att "thief's key in the victim's leaf" false (steal k.A a0 fun g _ m => do
    walk k.A m (ops g) (some 1) (← s.push (.authSign { s.signW k.A m (cl k.A (ops g)) 0 1 0 (sign k.A k.hk m (ops g)) with key := (k.hk.key.1, k.a.key.2) })))
  att "thief's key beside the victim's" false (steal k.A a0 fun g _ m => do
    let w := s.signW k.A m (cl k.A (ops g)) 0 1 0 (sign k.A k.hk m (ops g))
    walk k.A m (ops g) (some 2) (← s.push (.authSign { w with key := k.hk.key, place := 1, sibs := w.sibs.set 3 (s.e (leaf k.a.key)) })))
  att "thief's key tree under the victim's hv" false (steal k.A a0 fun g _ m => do
    let a := { k.K with vr := k.A.vr }; pure [← s.auths a m (ops g) [(0, sign a k.hk m (ops g))] 9 none])
  for v in [0, 1] do att s!"walk taken over midway {v}" false (steal k.A a0 fun g x m => do
    let g0 := if v = 0 then ops g else (ops g).take 1 ++ [(false, 1, 2)]; let _ := x; let ls := g0.map (s.linkOf k.A); let top := (false, 3, 4); let bl := s.e (links c0 ls)
    let q := s.e (links bl [s.linkOf k.K top]); let i ← s.push (.authSign (s.signW k.K m q 0 1 0 (toySign 1 k.hk.key.1 (s.e do h .msg [m, q, ← k.K.avk]))))
    let (z, o) := s.sets .act [] [s.e (aRoot m (s.linkOf k.K top))]; let i ← s.push (.authWalk (s.e k.K.avk) m (some 1) bl [top] z) i
    let (z, o) := s.sets .act o ((ops g).map fun y => s.e (aRoot m (s.linkOf k.A y))); pure [⟨← s.push (.authWalk (s.e k.A.avk) m none c0 (ops g) z) i, 1, o⟩])
  let q1 := fun (g : Group) (m : W) (nx lf : Nat) (i : Option Nat) => s.push (.authSign (s.signW k.Q m (cl k.Q (ops g)) nx lf 0 (sign k.Q k.q1 m (ops g)))) i
  att "quorum with one lost key and one press!" true (steal k.Q vq.o fun g x m => do pure [← s.auths k.Q m (ops g) ((0, sign k.Q k.q1 m (ops g)) :: (← pr k.q2 g x)) 9 none])
  for nx in [0, 1] do att s!"one key twice {nx}" false (steal k.Q vq.o fun g _ m => do walk k.Q m (ops g) (some 1) (← q1 g m nx 1 (← q1 g m 0 2 none)))
  att "absent child, left = 1" false (steal k.Q vq.o fun g _ m => do walk k.Q m (ops g) (some 1) (← q1 g m 0 1 none))
  att "left = 0 at the start" false (steal k.Q vq.o fun g _ m => do walk k.Q m (ops g) (some 1) (← q1 g m 0 0 none))
  att "walk before the count ends" false (steal k.Q vq.o fun g _ m => do walk k.Q m (ops g) (some 1) (← q1 g m 0 2 none))
  att "place 16 for place 0" false (steal k.Q vq.o fun g _ m => do
    walk k.Q m (ops g) (some 17) (← s.push (.authSign { s.signW k.Q m (cl k.Q (ops g)) 1 1 0 (sign k.Q k.q1 m (ops g)) with place := 16 }) (← q1 g m 0 2 none)))
  att "policy read with t = 1" false (steal k.Q vq.o fun g _ m => do
    let a := { k.Q with t := 1 }; let q := cl k.Q (ops g)
    walk k.Q m (ops g) (some 1) (← s.push (.authSign (s.signW a m q 0 1 0 (toySign 1 k.q1.key.1 (s.e do h .msg [m, q, ← a.avk]))))))
  for v in [0, 1] do att s!"press on a harmless list {v}" false (steal k.Q vq.o fun g x m => do
    let z ← pr k.q2 ⟨k.Q, [], []⟩ x
    walk k.Q m (ops g) (some 2) (← s.push (.authSign (s.signW k.Q m (if v = 0 then cl k.Q (ops g) else c0) 1 1 1 z.head!.2)) (← q1 g m 0 2 none)))
  let lst1 := fun (a : Acct) (m : W) (w : Sign) (op : List (Bool × W × W)) (i : Option Nat) => do
    let (z, o) := s.sets .act [] (op.map fun y => s.e (aRoot m (s.linkOf a y))); pure [(⟨← s.push (.exact z []) (← s.push (.last w op) i), 1, o⟩ : Ref)]
  for v in List.range 5 do att s!"last: one key of two {v}" false (steal k.Q vq.o fun g x m => do
    let i ← if v < 2 then pure none else if v < 4 then do pure (some (← q1 g m 0 2 none)) else do pure (some (← kau x [(false, 1, 2)]).i)
    lst1 k.Q m (s.signW k.Q m (cl k.Q (ops g)) (if v = 3 then 1 else 0) (if v = 1 then 2 else 1) 0 (sign k.Q k.q1 m (ops g))) (ops g) i)
  att "last: press on an empty list" false (steal k.A a0 fun g x m => do lst1 k.A m (s.signW k.A m c0 0 1 0 (← pr k.a ⟨k.A, [], []⟩ x).head!.2) (ops g) none)
  att "last: true quorum!" true (steal k.Q vq.o fun g x m => do pure [← s.auths k.Q m (ops g) ((0, sign k.Q k.q1 m (ops g)) :: (← pr k.q3 g x)) 0 none])
  let _ := avq
  let hon := do let g ← s.grp k.A [← s.sp a0, ← s.to k.B 95, ← s.own k.A 400, ← s.own k.A 5 .fee]; let x := flat g; pure (g, x, ← pr k.a g x)
  att "early join" false do
    let (g, x, sg) ← hon; let (b, r) ← s.bundle [g] x 5 t 0; let au ← s.auths k.A (s.e x.m) (ops g) sg 2 none
    done b r [{ au with i := au.i - 1, ws := sorted (((ops g).drop 2).map fun y => s.e (aRoot (s.e x.m) (s.linkOf k.A y))) }]
  for v in [0, 1, 2] do att s!"approval moved to another payment {v}" false do
    let (g, x, sg) ← hon; let gk ← s.grp k.K [← s.to k.K 495, ← s.to k.K 5 .fee]; let m := s.e x.m
    let x' := { s.effOf [gk] [] [] [] with vb := 0 }; let x' := { x' with rks := sorted ((s.linkOf k.A (s.opening g 0)).2 :: x'.rks) }; let m' := s.e x'.m
    let tx ← s.on x'; let (o, ak, nk, e0) ← keys k.A a0; let z ← s.liveHd o ak nk e0 t.1 0; let a ← s.spendAct z.1 z.2 (s.blinds g 0).1 ak nk
    let u ← s.outAct gk.items[0]!.o (s.blinds gk 0).1 (s.blinds gk 0).2.1 t.2; let j ← s.merge (← s.liftTo a.1 t.2) u.1; let fo := gk.items[1]!.o.at tx
    let (y, l) := s.sets .act j.ws [s.e do fRoot x'.fcw 1 (← (← fo.change 1 t.1).cm) 0 t.1 tx]
    let sn := fun mm => s.push (.authSign (s.signW k.A mm (cl k.A (ops g)) 0 1 0 sg.head!.2))
    let au ← if v = 0 then do walk k.A m (ops g) (some 1) (← sn m) else do walk k.A m' ((ops g).take 1) (some 1) (← sn (if v = 1 then m else m'))
    done ⟨x', x'.rks.map fun r => if r = a.2.1 then a.2.2 else u.2.2, 1, s.e (s.e (fo.change 1 t.1)).cm⟩ ⟨← s.push (.feeJoin fo (s.blinds gk 1).2.1 1 0 t.1 999 fo.v y) j.i, t.2, l⟩ (au ++ [← kau x' (ops gk)])
  for v in List.range 4 do att s!"whole approval on another memo {v}" false do
    let (g, x, sg) ← hon; let x' := { x with memo := [7] }; let m := s.e x.m; let m' := s.e x'.m; let (b, r) ← s.bundle [g] x' 5 t 0
    if v = 3 then
      let u ← s.auths k.A m (ops g) sg 1 none; let top := [s.e (aRoot m (s.linkOf k.A (s.opening g 3)))]; let (z, o) := s.sets .act top (((ops g).take 3).map fun y => s.e (aRoot m' (s.linkOf k.A y)))
      done b r [⟨← s.push (.authWalk (s.e k.A.avk) m' none c0 ((ops g).take 3) z) (some (u.i - 3)), 1, o⟩]
    else done b r (← walk k.A (if v = 0 then m else m') (ops g) (some 1) (← s.push (.authSign (s.signW k.A (if v = 2 then m' else m) (cl k.A (ops g)) 0 1 0 sg.head!.2))))
  for (i, v) in [(1, 0), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2)] do att s!"approved note {i} altered in field {v}" false do
    let (g, x, sg) ← hon; let f := fun (y : Item) => { y with o := if v = 0 then { y.o with pk := ko.pk } else if v = 1 then { y.o with rcm := 5 } else if v = 2 then { y.o with v := y.o.v + 1 } else { y.o with psi := 5 } }
    let g' := { g with items := (g.items.modify i f).modify 2 fun y => { y with o := { y.o with v := y.o.v - if v = 2 then 1 else 0 } } }
    let (b, r) ← s.bundle [g'] x 2 t 0; done b r [← s.auths k.A (s.e x.m) (ops g) sg 9 none]
  for v in List.range 5 do att s!"joint approval in another bundle {v}" false do
    let fee : Bool := v = 4; let g ← s.grp k.A [[← s.sp a1, ← s.own k.A 0 .fee][fee.toNat]!]; let y ← s.to k.K 299; let z ← s.to k.K 1 .fee; let mk := fun l => s.grp k.K (if fee then [] else l)
    let gk ← mk [y, z]; let x := s.effOf [g, gk] [] [] []; let sg ← pr k.a g x
    let gk' ← if v = 1 then do mk [← s.to k.K 299, z] else if v = 2 then do mk [y, ← s.to k.K 1 .fee] else pure gk
    let x' := s.effOf [g, gk'] ([← s.coin k.hk 0].take (if v = 3 then 1 else 0)) [] (if v = 0 ∨ fee then [1] else []); let (b, r) ← s.bundle [g, gk'] x' (!fee).toNat t 0
    let ka ← if fee then pure [] else do pure [← kau x' (ops gk')]
    done b r ((← s.auths k.A (s.e x.m) (ops g) sg 9 none) :: ka)
  let joint := do
    let g ← s.grp k.A [← s.sp a0, ← s.to k.B 495, ← s.own k.A 5 .fee]; let g2 ← s.grp k.A [← s.sp a1]; let gk ← s.grp k.K [← s.to k.K 300]
    pure (g, g2, gk, s.effOf [g, g2, gk] [] [] [])
  for v in [0, 1, 2] do att s!"own note as a co-payer's {v}" false do
    let (g, g2, gk, x) ← joint; let m := s.e x.m; let (b, r) ← s.bundle [g, g2, gk] x 5 t 0; let sg ← pr k.a g x
    let au ← if v = 1 then do walk k.A m (ops g ++ ops g2) (some 1) (← s.push (.authSign (s.signW k.A m (cl k.A (ops g)) 0 1 0 sg.head!.2))) else do pure [← s.auths k.A m (ops g) sg 9 none]
    done b r (au ++ [← kau x (ops gk ++ if v = 2 then ops g2 else [])])
  for v in [0, 1, 2] do att s!"list grown below or midway {v}" false do
    let (g, g2, gk, x) ← joint; let m := s.e x.m; let (b, r) ← s.bundle [g, g2, gk] x 5 t 0; let rt := fun (a : Acct) (l : List (Bool × W × W)) => l.map fun y => s.e (aRoot m (s.linkOf a y))
    if v = 0 then done b r ((← kau x (ops gk)) :: (← walk k.A m (ops g2 ++ ops g) (some 1) (← s.push (.authSign (s.signW k.A m (cl k.A (ops g)) 0 1 0 (← pr k.a g x).head!.2)))))
    else if v = 1 then
      let u ← s.auths k.A m (ops g) (← pr k.a g x) 1 none; let l := ops g2 ++ (ops g).take 2; let (z, o) := s.sets .act (rt k.A ((ops g).drop 2)) (rt k.A l)
      done b r [← kau x (ops gk), ⟨← s.push (.authWalk (s.e k.A.avk) m none c0 l z) (some (u.i - 2)), u.a, o⟩]
    else
      let l := ops g ++ ops g2; let bl := cl k.A l; let q := s.e (links bl ((ops gk).map (s.linkOf k.K))); let (z, o) := s.sets .act [] (rt k.K (ops gk))
      let i ← s.push (.authWalk (s.e k.K.avk) m (some 1) bl (ops gk) z) (← s.push (.authSign (s.signW k.K m q 0 1 0 (toySign 1 k.hk.key.1 (s.e do h .msg [m, q, ← k.K.avk])))))
      let (z, o) := s.sets .act o (rt k.A l); done b r [⟨← s.push (.authWalk (s.e k.A.avk) m none c0 l z) i, 1, o⟩]
  att "Once on loose rows" false do
    let (g, g2, _, _) ← joint; let x := s.effOf [g, g2] [] [(1, 300)] []; let m := s.e x.m; let (b, r) ← s.bundle [g, g2] x 5 t 0; let lo := fun (y : Ref) => s.push (.loosen (fill c y.ws)) y.i
    let u ← s.auths k.A m (ops g) (← pr k.a g x) 9 none; let u2 ← s.auths k.A m (ops g2) (← pr k.a g2 x) 9 none; let (z, o) := s.sets .act r.ws (u.ws ++ u2.ws)
    done b ⟨← s.push (.exact z []) (← s.push (.merge z) (← s.push (.merge z) (← lo r) (← lo u)) (← lo u2)), t.2, o⟩ []
  att "thief's fee note under the victim's fcw" false do
    let (g, x, sg) ← hon; let gk ← s.grp k.K [← s.to k.K 5 .fee]; let (b, r) ← s.bundle [{ g with items := g.items.take 3 }, gk] x 1 t 0; done b r [← s.auths k.A (s.e x.m) (ops g) sg 9 none]
  att "Once: two presses of one account" false do
    let (g, g2, gk, x) ← joint; let m := s.e x.m; let (b, r) ← s.bundle [g, g2, gk] x 5 t 0
    done b r [← s.auths k.A m (ops g) (← pr k.a g x) 9 none, ← s.auths k.A m (ops g2) (← pr k.a g2 x) 9 none, ← kau x (ops gk)]
  att "Once: a closed Auths grown" false do
    let (g, g2, gk, x) ← joint; let m := s.e x.m; let (b, r) ← s.bundle [g, g2, gk] x 5 t 0
    done b r [← s.auths k.A m (ops g2) (← pr k.a g2 x) 9 (← s.auths k.A m (ops g) (← pr k.a g x) 9 none), ← kau x (ops gk)]
  att "Once: second press under the thief's word" false do
    let (g, g2, gk, x) ← joint; let m := s.e x.m; let (b, r) ← s.bundle [g, g2, gk] x 5 t 0; let z ← kau x (ops gk)
    done b r [{ ← s.auths k.A m (ops g2) (← pr k.a g2 x) 9 z with a := z.a }, ← s.auths k.A m (ops g) (← pr k.a g x) 9 none]
  for v in [0, 1] do att s!"Once: Id or lift between two joins {v}" false do
    let (g, g2, _, _) ← joint; let x := s.effOf [g, g2] [] [(1, 300)] []; let m := s.e x.m; let (b, r) ← s.bundle [g, g2] x 5 t 0
    let r ← s.merge r (← s.auths k.A m (ops g) (← pr k.a g x) 9 none); s.mine [← s.actionFree k t]
    done b (← if v = 0 then do pure { r with i := ← s.push .id r.i } else do s.liftTo r (← s.tip).2) [← s.auths k.A m (ops g2) (← pr k.a g2 x) 9 none]
  att "joint press gives its rest away (limit)!" true do
    let (_, g2, _, _) ← joint; let gk ← s.grp k.K [← s.to k.K 299, ← s.to k.K 1 .fee]; let x := s.effOf [g2, gk] [] [] []; let (b, r) ← s.bundle [g2, gk] x 1 t 0
    done b r [← s.auths k.A (s.e x.m) (ops g2) (← pr k.a g2 x) 9 none, ← kau x (ops gk)]
  let now ← s.ht
  for (d, w) in [(now, true), (now - 1, false), (1, false)] do att s!"expiry {d} at {now}" w do let (g, _, _) ← hon; go (← s.pay [{ G := g, seeds := [k.a] }] 5 t (exp := d))
  att "expiry dropped after approval" false do
    let (g, _, _) ← hon; let p ← s.pay [{ G := g, seeds := [k.a] }] 5 t (exp := 1); go { p with tx := ({ p.tx.1 with eff := { p.tx.1.eff with exp := 0 } }, []) }
  for fe in [e7, e8 + 1] do att s!"fee root of epoch {fe}" false do let g ← kg 95; let x := flat g; let (b, r) ← s.bundle [g] x 5 t 0 none fe; done b r [← kau x (ops g)]
  for nw in [true, false] do att s!"value-free bundle again, new epoch word {nw}!" nw do
    let g ← s.grp k.K [← s.to k.K 0 .fee]; let x := flat g; let au ← kau x (ops g); let (b, r) ← s.bundle [g] x 0 t 0; done b r [au]; s.skipTo 46
    let t' ← s.tip; let (b, r) ← s.bundle [g] x 0 t' 0 none (if nw then t'.1 else t.1); done b r [au]
  let fr ← IO.mkRef ([] : List Far)
  let rest ← IO.mkRef ([] : List Group)
  let jk := do let g ← s.grp k.A [← s.sp a0, ← s.to k.B 495, ← s.own k.A 5 .fee]; let gk ← s.grp k.K [← s.sp ko, ← s.to k.K 100]; rest.set [gk]; pure (g, gk, gk, s.effOf [g, gk] [] [] [])
  -- prs fails only if the device refuses. It then tries to mine the payment and ignores a later failure, so an attack cannot pass
  -- as refused for some other reason, and a control shows only that the device accepts.
  let prs := fun (wh : Bool) (g : Group) (x : Eff) (seen : List Act) => do
    let far ← fr.get
    let sh ← must s.E "press" (press k.a wh g x seen far); s.presses.modify (·.push (k.a, wh, g, x, seen, far)); let os ← rest.get; let m := s.e x.m
    try
      let (b, r) ← s.bundle (g :: os) x (((g :: os).flatMap (·.items)).any fun y => y.role = .fee ∧ 0 < y.fm).toNat t 0; let u ← s.auths g.acct m (ops g) ((List.range g.acct.t).map (·, toySign 1 k.a.key.1 sh.signed.head!.2.2)) 9 none
      done b r (u :: (← (os.filter (·.acct = k.K)).mapM fun o => kau x (ops o)))
    catch _ => pure ()
  att "whole mode, foreign words" false do let (g, _, _, x) ← jk; prs true g x []
  att "joint mode, foreign words" true do let (g, _, _, x) ← jk; prs false g x []
  att "foreign spend opened" false do let (g, g2, _, x) ← jk; let y := g2.items[0]!; prs false g x [⟨true, y.o, (s.blinds g2 0).1, (s.blinds g2 0).2.1⟩]
  att "own output opened as foreign too" false do let (g, _, _, x) ← jk; prs false g x [⟨false, g.items[1]!.o, (s.blinds g 1).1, (s.blinds g 1).2.1⟩]
  for v in [0, 1, 2] do att s!"two presses, one payee word {v}" false do
    let g ← s.grp k.A [← s.to k.B 300, ← s.sp a0, ← s.own k.A 195, ← s.own k.A 5 .fee]; let g2 ← s.grp k.A [← s.sp a1]; let gk ← s.grp k.K [← s.to k.K 300]
    let x := s.effOf [g, g2, gk] [] [] []; let m := s.e x.m; let (b, r) ← s.bundle [g, g2, gk] x 5 t 0; let g3 := { g2 with items := g.items[0]! :: g2.items }
    let u ← s.auths k.A m (ops g3) (← pr k.a g3 x) 1 none; let one := [s.e (aRoot m (s.linkOf k.A (s.opening g2 0)))]
    let r ← ([← kau x (ops gk), ← s.auths k.A m (ops g) (← pr k.a g x) 9 none].mergeSort (swap ·.a ≤ swap ·.a)).foldlM s.merge r
    if v = 0 then done b r [u] else if v = 1 then done b r [{ u with i := u.i - 1, ws := one }]
    else done b ⟨← s.push (.merge (with_ r.ws u.ws (r.ws ++ one))) r.i u.i, t.2, sorted (r.ws ++ one)⟩ []
  att "two presses on one word, one used!" true do
    let (g, x, sg) ← hon; let _ ← pr k.a { g with items := g.items.take 2 } x; let (b, r) ← s.bundle [g] x 5 t 0; done b r [← s.auths k.A (s.e x.m) (ops g) sg 9 none]
  rest.set []
  att "far: all opened!" true do let (g, gk, _, x) ← jk; fr.set [s.farOf gk 0]; prs false g x [⟨false, gk.items[1]!.o, (s.blinds gk 1).1, (s.blinds gk 1).2.1⟩]
  att "far: an output shown as a spend" false do let (g, gk, _, x) ← jk; fr.set [s.farOf gk 0, s.farOf gk 1]; prs false g x []
  att "far: own word again" false do let (g, _, _, x) ← jk; fr.set [s.farOf g 0]; prs false g x []
  att "far: cap understated" false do
    let g ← s.grp k.A [← s.sp a1, ← s.to k.B 200]; let gk ← s.grp k.K [← s.to k.K 100 .fee]; rest.set [gk]; let y := s.farOf gk 0; fr.set [{ y with fm := 1 }]; prs false g (s.effOf [g, gk] [] [] []) []
  att "far: bound understated" false do
    let g ← s.grp k.A [← s.sp a1, ← s.to k.B 200]; let gk ← s.grp k.K [← s.to k.K 100 .fee]; rest.set [gk]; let y := s.farOf gk 0; fr.set [{ y with em := 1 }]; prs false g (s.effOf [g, gk] [] [] []) []
  for v in List.range 4 do att s!"Fold: opened foreign fcw, field {v}!" (v = 0) do
    let g ← s.grp k.A [← s.sp a1, ← s.to k.B 200]; let gk ← s.grp k.K [{ ← s.own k.K 100 .fee with fm := 3 }]; rest.set [gk]; let y := s.farOf gk 0
    fr.set [if v = 1 then { y with w := 3 } else if v = 2 then { y with a := g.items[1]!.o.pk } else if v = 3 then { y with b := 1 } else y]; prs false g (s.effOf [g, gk] [] [] []) []
  fr.set []; rest.set []
  let fold := fun (y : Item) => do s.grp k.A [← s.sp a0, ← s.to k.B 95, { y with fm := 5 }]
  att "Fold: change spent!" true do let y ← s.own k.A 405 .fee; go (← s.pay [{ G := ← fold y, seeds := [k.a] }] 5 t); go (← s.simple k.a { y.o with v := 400 } k.B 9 (← s.tip)).1
  for v in [0, 1, 2] do att s!"Fold: fee above the cap, under the worth {v}" false do
    let g ← fold (← s.own k.A 405 .fee); let x := flat g; let au ← s.auths k.A (s.e x.m) (ops g) (← pr k.a g x) 9 none
    let (b, r) ← s.bundle [if v = 2 then { g with items := g.items.modify 2 fun y => { y with fm := 405 } } else g] x (if v = 0 then 6 else 405) t 0; done b r [au]
  att "Fold: cap above the worth" false do let g ← kg 95; let g ← s.grp k.K (g.items.modify 2 fun y => { y with fm := 50 }); kp g (flat g) 50 none
  att "Fold: foreign pk shown as kept" false do let g ← fold { ← s.to k.K 405 .fee with own := some 1 }; prs true g (flat g) []
  att "Fold: worth to a foreign pk!" false do let g ← fold (← s.to k.K 405 .fee); prs true g (flat g) []
  att "kept output on a foreign pk" false do let y ← s.to k.K 495; let g ← s.grp k.A [← s.sp a0, { y with own := some 1 }, ← s.own k.A 5 .fee]; prs true g (flat g) []
  att "word missing from the body" false do let (g, x, _) ← hon; prs false g { x with rks := x.rks.tail } []
  att "one key at two places" false do let a := { k.A with ks := [k.a.key, (k.a.key.1, 5)], t := 2 }; let g ← s.grp a [← s.to k.K 0 .fee]; prs false g (flat g) []
  att "key not in the roster" false do let g ← kg 95; prs true g (flat g) []
  let ci ← s.coin k.a 500; let cj ← s.coin k.a 400
  let sh := fun (a : Acct) (fee : Bool) => do s.grp a ([← s.own a 495, ← s.own a 5 .fee].take (if fee then 2 else 1)) [ci]
  att "deposit!" true do go (← s.pay [{ G := ← sh k.A true, seeds := [k.a] }] 5 t (tin := [ci]))
  att "host roster with an input" false do let g ← sh ⟨1, 1, [k.a.key, k.hk.key], 9⟩ true; prs true g (s.effOf [g] [ci] [] []) []
  att "own input under another viewing root" false do let g ← sh { k.A with vr := 9 } true; prs true g (s.effOf [g] [ci] [] []) []
  att "own input without fcw" false do let g ← sh k.A false; let gk ← s.grp k.K [← s.to k.K 0 .fee]; rest.set [gk]; prs false g (s.effOf [g, gk] [ci] [] []) []
  rest.set []
  att "foreign key's input as own" false do let g ← sh k.A true; prs true g (s.effOf [g] [{ ci with key := k.b.tks.head!.2 }] [] []) []
  att "whole mode, foreign input shown" true do let g ← sh k.A true; prs true g (s.effOf [g] [ci, cj] [] []) []
  att "two presses, two inputs, one output" false do
    let g ← sh k.A true; let gk ← s.grp k.K [← s.to k.K 400]; let x := s.effOf [g, gk] [ci, cj] [] []; let (b, r) ← s.bundle [g, gk] x 5 t 0
    let (sg, t1) ← s.approve { G := g, seeds := [k.a] } x; let (_, t2) ← s.approve { G := { g with ins := [cj.id] }, seeds := [k.a] } x
    go ⟨(b, (t1 ++ t2).map (·.2)), ← s.close (← ([← s.auths k.A (s.e x.m) (ops g) sg 9 none, ← kau x (ops gk)].mergeSort (swap ·.a ≤ swap ·.a)).foldlM s.merge r), []⟩
  att "clear input signed on words that are not in the body" false do
    let gk ← s.grp k.K [← s.to k.K 500, ← s.to k.K 0 .fee]; let x := s.effOf [gk] [ci] [] []; let _ ← s.approve { G := ← sh k.A true, seeds := [k.a] } x; kp gk x 0 none
  att "second coin on the first signature, with a bundle" false do
    let p ← s.pay [{ G := ← sh k.A true, seeds := [k.a] }] 5 t (tin := [ci, cj]) (tout := [(1, 400)]); go { p with tx := (p.tx.1, [p.tx.2.head!, p.tx.2.head!]) }
  let bare := fun (x : Eff) (sg : List Str) => s.mineTx true [⟨⟨x, [], 0, 0⟩, sg, none⟩]
  let tx := fun (i : List TIn) (v : Nat) => (⟨i, [(1, v)], [], 0, false, 0, [], 0, []⟩ : Eff)
  let tsg := fun (x : Eff) => do pure ((← s.approve { G := ← s.grp k.A [] [ci], seeds := [k.a] } x).2.map (·.2))
  att "clear payment" true do bare (tx [ci] 500) (← tsg (tx [ci] 500))
  att "amount understated" false do bare (tx [ci] 10) (← tsg (tx [{ ci with amt := 10 }] 10))
  att "second coin on the first signature" false do let g ← tsg (tx [ci, cj] 900); bare (tx [ci, cj] 900) (g ++ g)
  att "signature missing" false do bare (tx [ci, cj] 900) (← tsg (tx [ci, cj] 900))
  att "no bundle, two presses, one output" false do
    let x := tx [ci, cj] 400; bare x ((← tsg x) ++ (← s.approve { G := ← s.grp k.A [] [cj], seeds := [k.a] } x).2.map (·.2))
  att "clear overspend" false do bare (tx [ci] 501) (← tsg (tx [ci] 501))
  att "input twice on the chain" false do bare (tx [ci] 500) (← tsg (tx [ci] 500)); bare (tx [ci] 499) (← tsg (tx [ci] 499))
  att "input twice in a transaction" false do let g ← tsg (tx [ci, ci] 900); bare (tx [ci, ci] 900) g
  att "outputs from nothing" false do bare (tx [] 0) []; bare (tx [] 0) []
  att "approved output in an unapproved transaction" false do
    let (g, _, _) ← hon; let gk ← s.grp k.K [← s.to k.K 0 .fee]
    let x := { s.effOf [gk] [← s.coin k.hk 95] [] [] with vb := -95, rks := [(s.linkOf k.A (s.opening g 1)).2] }; let tx ← s.on x; let fo := gk.items[0]!.o.at tx
    let u ← s.outAct g.items[1]!.o (s.blinds g 1).1 (s.blinds g 1).2.1 t.2; let (y, l) := s.sets .act u.1.ws [s.e do fRoot x.fcw 0 (← (← fo.change 0 t.1).cm) (-95) t.1 tx]
    done ⟨x, [u.2.2], 0, s.e (s.e (fo.change 0 t.1)).cm⟩ ⟨← s.push (.feeJoin fo (s.blinds gk 0).2.1 0 (-95) t.1 999 fo.v y) u.1.i, t.2, l⟩ [← kau x (s.opening g 1 :: ops gk)]
  for v in [0, 1] do att s!"pad of another output {v}" false do
    let (g, _, _) ← hon; let y := g.items[1]!.o; let pd := [y.rcm, y.pk, num y.v, (s.linkOf k.A (s.opening g 1)).2]; let gk ← s.grp k.K [← s.to k.K 0, ← s.to k.K 0 .fee]; let x := s.effOf [gk] [← s.coin k.hk 0] [] []
    let tx ← s.on x; let o := gk.items[0]!.o.at tx
    let u ← if v = 0 then s.outAct o (s.blinds gk 0).1 (s.blinds gk 0).2.1 t.2 pd else do
      let q := asc (s.e o.cm, s.e (h .pad pd)); let w := [s.e (dRoot x.rks.head! tx q)]
      pure (⟨← s.push (.pack ⟨0, 0, 0, fill c w⟩) (← s.push (.soft (.outputRoot (s.blinds gk 0).1 (s.blinds gk 0).2.1 tx t.2 (q.2 = s.e o.cm))) (← s.push (.outputAttach o.rcm o.pk 0))), t.2, w⟩, o.psi, q)
    let fo := gk.items[1]!.o.at tx; let cn := s.e (fo.change 0 t.1); let (z, l) := s.sets .act u.1.ws [s.e do fRoot x.fcw 0 (← cn.cm) 0 t.1 tx]; let b : Body := ⟨x, [u.2.2], 0, s.e cn.cm⟩
    s.pages.modify (⟨0, b, [⟨⟨false, o, (s.blinds gk 0).1, (s.blinds gk 0).2.1⟩, 0, 0, 0, pd⟩], fo, (s.blinds gk 1).2.1, t.1, cn, 999, fo.v, tx⟩ :: ·)
    done b ⟨← s.push (.feeJoin fo (s.blinds gk 1).2.1 0 0 t.1 999 fo.v z) u.1.i, t.2, l⟩ [← kau x (ops gk)]
  att "one (rcm, pk, v) under another rk makes another note!" true do
    let (g, _, _) ← hon; let h0 ← s.held.get; let gk ← s.grp k.K [{ g.items[1]! with theta := 1 }, ← s.to k.K 0 .fee]; s.held.modify (· ++ h0)
    go (← s.pay [{ G := gk, seeds := [k.hk], dev := false }] 0 t (tin := [← s.coin k.hk 95]))
  let refile := fun (i : TIn) (tw : Nat × W) => do let x := s.effOf [gm] [i] [] []; let (b, r) ← s.bundle [gm] x 0 (← s.tip) 0 none (← s.tip).1 tw; done b r [← kau x (ops gm)]
  att "the payer's words in a new transaction make new notes!" true do refile (← s.coin k.hk 1160) (0, 0)
  att "a funding mined again on its old input" false (refile cm0 (0, 0))
  att "the old input id with another amount" false (refile { cm0 with amt := 2000 } (0, 0))
  for m in [1, 4, 5] do att s!"notes filed again under the old txid word {m}" false do refile (← s.coin k.hk 1160) (m, vo.psi)
  for m in [1, 2, 4, 7] do att s!"approved payment under a false txid word {m}" false do let (g, x, sg) ← hon; let (b, r) ← s.bundle [g] x 2 t 0 none t.1 (m, 9); done b r [← s.auths k.A (s.e x.m) (ops g) sg 9 none]
  for m in [0, 1] do att s!"old approval after the payer files again {m}" false do
    let (g, x, sg) ← hon; let au ← s.auths k.A (s.e x.m) (ops g) sg 9 none; let (b, r) ← s.bundle [g] x 5 t 0; done b r [au]; s.skipTo 42; refile (← s.coin k.hk 1160) (m, vo.psi); s.skipTo 46
    let (b, r) ← s.bundle [{ g with items := g.items.modify 0 fun y => { y with em := e8 + 2 } }] x 5 (← s.tip) 0; done b r [au]
  for v in [0, 7] do att s!"action with no input and nothing leaving, twice, cap {v}" false do
    let g ← s.grp k.K [← s.to k.K 0, ← s.to k.K v .fee]; let x := s.effOf [g] [] [] []; let au ← kau x (ops g); let (b, r) ← s.bundle [g] x v t 0; done b r [au]; s.skipTo 46
    let (b, r) ← s.bundle [g] x v (← s.tip) 0; done b r [au]
  att "approval on one note spends another at the same address" false do
    let y ← s.to k.K 0; let gk ← s.grp k.K [{ y with o := { vo with rcm := 77 } }, ← s.to k.K 0 .fee]; let (g, x, sg) ← hon; go (← s.pay [{ G := gk, seeds := [k.hk], dev := false }] 0 t (tin := [← s.coin k.hk 500]))
    let o := ({ vo with rcm := 77 }).at (← s.cur.get); let (b, r) ← s.bundle [{ g with items := g.items.modify 0 fun u => { u with o := o, em := e8 } }] x 2 (← s.tip) 0; done b r [← s.auths k.A (s.e x.m) (ops g) sg 9 none]
  att "spend at fee 0" false do let g ← kg 95; kp g (flat g) 0 none
  for v in [0, 1] do att s!"held press, kept output approved again {v}" false do
    let g0 ← s.grp k.A [← s.sp a0, ← s.to k.C 390, ← s.own k.A 105, ← s.own k.A 5 .fee]; go (← s.pay [{ G := g0, seeds := [k.a] }] 2 t)
    let kept := g0.items[2]!; let sp ← s.sp kept.o; let g1 ← s.grp k.A [{ sp with em := sp.em + 2 }, ← s.to k.B 100, ← s.own k.A 5 .fee]; let x1 := flat g1; let sg ← pr k.a g1 x1
    go (← s.pay [{ G := ← s.grp k.A [sp, ← s.to k.B 100, ← s.own k.A 5 .fee], seeds := [k.a] }] 2 (← s.tip)); s.skipTo 42
    let g3 ← s.grp k.A [← s.sp a1, kept, ← s.own k.A 190, ← s.own k.A 5 .fee]; let x3 := flat g3; let (b, r) ← s.bundle [g3] x3 2 (← s.tip) 0 none (← s.tip).1 (v, sp.o.psi)
    done b r [← s.auths k.A (s.e x3.m) (ops g3) (← pr k.a g3 x3) 9 none]; s.skipTo 46
    let (b, r) ← s.bundle [g1] x1 2 (← s.tip) 0; done b r [← s.auths k.A (s.e x1.m) (ops g1) sg 9 none]
  for v in List.range 5 do att s!"press on a note its payer files later, {["undated (limit)", "dated", "dated, old fee epoch", "dated, bound raised", "dated, at its bound"][v]!}!" (v = 0 ∨ v = 4) do
    let y ← s.to k.A 500; let gk ← s.grp k.K [y, ← s.to k.K 0 .fee]; let i ← s.coin k.hk 500; let o := y.o.at (s.e (s.effOf [gk] [i] [] []).txid)
    let g1 ← s.grp k.A [⟨.spend, o, some (← s.idx o), 1, 0, e8 + 2, 0⟩, ← s.to k.K 495, { ← s.own k.A 5 .fee with em := if v = 0 then 999 else if v = 4 then e8 + 3 else e8 }]; let x1 := flat g1; let sg ← pr k.a g1 x1
    s.skipTo 42; go (← s.pay [{ G := gk, seeds := [k.hk], dev := false }] 0 (← s.tip) (tin := [i])); s.skipTo 46; let t' ← s.tip
    let (b, r) ← s.bundle [if v = 3 then { g1 with items := g1.items.modify 2 fun y => { y with em := 999 } } else g1] x1 2 t' 0 none (if v = 2 then e8 else t'.1); s.skipTo 49
    done b r [← s.auths k.A (s.e x1.m) (ops g1) sg 9 none]
  -- altered bodies under a true stamp
  let (p, _, _) ← s.simple k.a u1 k.B 50 t; let (q, _, _) ← s.simple k.a u2 k.B 50 t; let ag ← s.absorb p q; let b := p.tx.1
  let alt := fun (real : Bool) (n : String) (want : Bool) (f : Body → Body) => att n want (s.mineTx real (s.txsOf { p with tx := (f b, []) }))
  alt true "unchanged" true id
  alt true "pairs turned!" true fun b => { b with pairs := b.pairs.map (·.swap) }
  alt true "fee" false fun b => { b with fee := 3 }
  alt true "change" false fun b => { b with chg := 77 }
  alt true "pairs moved" false fun b => { b with pairs := b.pairs.rotateLeft 1 }
  alt true "first word" false fun b => { b with pairs := b.pairs.map fun x => (x.1 + 1, x.2) }
  alt true "second word" false fun b => { b with pairs := b.pairs.map fun x => (x.1, x.2 + 1) }
  alt true "memo" false fun b => { b with eff := { b.eff with memo := [0] } }
  alt true "rest" false fun b => { b with eff := { b.eff with rest := [1, 2, 3, 0] } }
  alt true "expiry" false fun b => { b with eff := { b.eff with exp := 999 } }
  alt true "vBal" false fun b => { b with eff := { b.eff with vb := 1 } }
  alt true "clear output added" false fun b => { b with eff := { b.eff with outs := [(1, 1)] } }
  alt true "fcw" false fun b => { b with eff := { b.eff with fcw := 5 } }
  alt true "action dropped" false fun b => { b with eff := { b.eff with rks := b.eff.rks.tail }, pairs := b.pairs.tail }
  att "aggregate" true (go ag)
  att "guest in another fee form" false (go { ag with guests := [({ q.tx.1 with fee := 1 }, [])] })
  att "unlisted bundle" false do s.mineTx true (s.txsOf p ++ [⟨← bogus, [], none⟩])
  att "guest not covered" false do go { p with guests := [(← s.actionFree k t).tx] }
  -- native rules, every proof taken
  let nat := fun (n : String) (want : Bool) (l : List Tx) => att n want (s.mineTx false l)
  let P := (s.txsOf p).head!; let Q := (s.txsOf q).head!; let G := s.txsOf ag; let strip := fun (x : Tx) => { x with stamp := none }
  let tr := fun (x : Tx) (f : StampPart → StampPart) => { x with stamp := x.stamp.map f }
  for (n, f) in [("trailing byte", fun x => x ++ [0]), ("cut", List.dropLast), ("long size field", fun x => [253, 1, 0] ++ x.tail), ("state 3", fun x => x.set 11 3),
      ("size 255", fun x => [255, 1, 0, 0, 0] ++ x.tail)] do att n false (s.mineTx false [P] f)
  alt false "junk words, proof taken" true fun b => { b with chg := 77 }
  alt false "rk order" false fun b => { b with eff := { b.eff with rks := b.eff.rks.reverse } }
  alt false "zero word" false fun b => { b with chg := 0 }
  alt false "n = 0, vBal 1" false fun b => { b with eff := { b.eff with rks := [], vb := 1 }, pairs := [] }
  alt false "vBal above MAX" false fun b => { b with eff := { b.eff with vb := MAX + 1 } }
  alt false "fee above MAX" false fun b => { b with fee := MAX + 1 }
  alt false "vBal unfunded" false fun b => { b with eff := { b.eff with vb := -3 } }
  alt false "word twice" false fun b => { b with chg := b.pairs.head!.1 }
  let ch := (← s.view.get).ch; let wd := fun e => ((ch.bodies.filter (c.ep ·.1 = e)).head!).2.chg
  alt false "word of epoch y" false fun b => { b with chg := wd e8 }
  alt false "word of epoch y - 1" false fun b => { b with chg := wd e7 }
  alt false "word of epoch y - 2" true fun b => { b with chg := wd e6 }
  let big := fun n => fun (b : Body) => { b with eff := { b.eff with rks := (List.range n).map fun i => num (i + 1) }, pairs := (List.range n).map fun i => (num (2 * i + 1), num (2 * i + 2)) }
  if c.room > 64 then return
  alt false "largest bundle" true (big (c.room / 2 - 1))
  alt false "one action more" false (big (c.room / 2))
  nat "2N + B = room" false (s.txsOf { ag with tx := (big (c.room / 2 - 4) b, []) })
  for n in [2 ^ (c.dj - c.lgE) - 2, 2 ^ (c.dj - c.lgE) - 1] do
    nat s!"{n} stamps" (n % 2 = 0) ((List.range n).flatMap fun i => s.txsOf { p with tx := ({ big 0 b with chg := num (i + 1), eff := { (big 0 b).eff with memo := le 2 i } }, []) })
  nat "two stamps" true [P, Q]
  nat "listed txid absent" false [G.head!]
  nat "listed txid stamped" false [G.head!, Q]
  nat "stripped txid unlisted" false [P, strip Q]
  let i ← s.actionFree k t
  nat "listed twice" false (G ++ [(s.txsOf { i with guests := [q.tx] }).head!])
  nat "one txid twice" false [P, (s.txsOf { p with tx := ({ big 3 b with eff := b.eff, chg := 99 }, []) }).head!]
  let three := s.txsOf { i with guests := [p.tx, q.tx] }
  nat "three" true three
  nat "list order" false (tr three.head! (fun x => { x with guests := x.guests.reverse }) :: three.tail)
  nat "word under two stamps" false [P, (s.txsOf { q with tx := ({ q.tx.1 with chg := b.chg }, []) }).head!]
  nat "rk twice under a stamp" false (s.txsOf { ag with guests := [({ q.tx.1 with eff := { q.tx.1.eff with rks := b.eff.rks } }, [])] })
  nat "(fcw, fee) twice" false (s.txsOf { ag with guests := [({ q.tx.1 with eff := { q.tx.1.eff with fcw := b.eff.fcw } }, [])] })
  nat "wrong name" false [tr P fun x => { x with cT := 5 }]
  nat "unknown anchor" false [tr P fun x => { x with anchor := 5 }]
  let a6 ← s.svc.lastOf e6
  nat "old anchor" false [tr P fun x => { x with anchor := a6 }]
  nat "anchor of y - 1" true [tr P fun x => { x with anchor := t7.2 }]
  att "anchor inside a block" false do
    s.mineTx false [Q, (s.txsOf i).head!]; s.mineTx false [tr P fun x => { x with anchor := s.e (h .st [t.2, num e8, (Q.stamp.map (·.cT)).getD 0]) }]
  nat "block above 2 MB" false [tr P fun x => { x with proof := .replicate 2000000 0 }]
  let (a, b, d) ← cnt.get; IO.println s!"{nm} TOTAL negative {a} controls {b} BAD {d}"
-- arguments: file (else builder); optional b3 or a seed, exact
def main (a : List String) : IO Unit := do
  let E := if a.contains "b3" then envB3 else envToy (.ofNat ((a.filterMap (·.toNat?)).headD 0))
  let c := { Cfg.toy with X := a.contains "exact" }
  if a.contains "file" then suite "file" false (← simFile E c) else
  suite "builder" true (← simBuilder E c).1
