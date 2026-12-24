import PaymentGames.World
/-! The safety and liveness games. Each is a predicate on the world reached by any fair list of moves (no Replay); A's advantage is
    the largest chance, over honest small coins, that the flag is raised. -/
namespace Pay
variable {P : Proto T}

abbrev Val := List (String × Float × List Move)
def vmax (a b : Val) : Val := b.foldl (fun a (s, p, t) => match a.find? (·.1 == s) with
  | none => (s, p, t) :: a
  | some (_, q, u) => if p > q + 1e-9 || (p > q - 1e-9 && t.length < u.length) then (s, p, t) :: a.filter (·.1 != s) else a) a
infixl:60 " ⊻ " => vmax
def sup (l : List α) (f : α → Val) : Val := l.foldl (fun v x => v ⊻ f x) []
def vadd (a b : Val) : Val := b.foldl (fun a (s, p, t) => match a.find? (·.1 == s) with
  | none => (s, p, t) :: a
  | some (_, q, u) => (s, p + q, u) :: a.filter (·.1 != s)) a
partial def Tr.val (f : α → Val) : Tr α → Val
  | .leaf a => f a
  | .max l => l.foldl (fun v t => v ⊻ t.val f) []
  | .avg l => (l.foldl (fun v t => vadd v (t.val f)) []).map fun (s, p, t) => (s, p / l.length.toFloat, t)
def World.raise (w : World P) (l : List String) : Val := l.eraseDups.map (·, 1, w.moves)

def World.mined (w : World P) : List (Ver × Appr × Nat) := w.top.vs.map fun (v, h) => (w.vers[v]!, w.apprs[w.vers[v]!.ap]!, h)
def made (V : Ver) (a : Appr) : List (Note T) := a.d.eff.outs.map (·.note) ++ [feeNote a.d.eff V.u.fee]
def World.spentBy (w : World P) (cm : T) (lo hi : Nat) : List Nat :=
  (w.top.sp.filter fun (c, _, _, h) => c == cm && lo ≤ h && h ≤ hi).map (·.2.2.1)
def good (P : Proto T) (p : Nat) (c : Credit T) : Bool := owns P p c.own && c.note.pk == mkPk c.own.ak c.own.nk c.own.bl
/-- What a press owes wallet p: displayed values to its fingerprints, and, to the signer, all that was not displayed. -/
def World.due (w : World P) (p : Nat) (V : Ver) (a : Appr) : List (T × Nat) × Nat :=
  if a.w == 0 then ([], 0) else
  (a.disp.filter fun (fp, _) => w.addrs.any fun x => x.w == p && x.a.fp == fp,
   if a.w != p then 0 else ((a.d.eff.ins.filter (owns P p ·.own)).map (·.note.v)).sum + (if a.d.eff.ext.all (ownCoin (seed p)) then a.d.eff.vin else 0)
     - (a.disp.map (·.2)).sum - V.u.fee - a.d.eff.vout)
/-- Value owed at heights passing recv (receipts, by address) or own (own outputs) that record r lacks. -/
def World.short (w : World P) (p : Nat) (r : Record T) (recv own : Nat → Bool) : Nat :=
  (w.mined.map fun (V, a, h) => let (x, y) := w.due p V a
    if x.isEmpty && y == 0 then 0 else
    let ns := made V a
    let gone := ns.filter fun n => (w.spentBy n.cm (h + 1) w.ht).contains p
    let has := fun (f : Option T) => ((ns.filter fun n => !gone.contains n && r.live.any fun c => c.note == n && c.ht == h && c.addr == f && good P p c).map (·.v)).sum
    (if recv h then ((x.map (·.1)).eraseDups.map fun fp => ((x.filter (·.1 == fp)).map (·.2)).sum - has (some fp)).sum else 0) +
      (if own h then y - has none else 0) - (gone.map (·.v)).sum).sum
def World.gifts (w : World P) (p : Nat) : Nat := (w.mined.map fun (V, a, h) => if a.w != 0 then 0 else
  (((made V a).filter fun n => (w.spentBy n.cm h w.ht).contains p && !w.acked.any (·.2.1 == n.cm)).map (·.v)).sum).sum
/-- distinct nullifier keys, none shown by a spend mined in or after the note's epoch -/
def World.canSpend (w : World P) (cs : List (Credit T)) : Bool :=
  let ks := cs.map fun c => ((c.toIn nil0).mk', c.ht / w.cfg.E)
  nodup (ks.map (·.1)) && ks.all fun (k, b) => w.top.sp.all fun (_, k', _, h) => k != k' || h / w.cfg.E < b
/-- SOUND, for a record made under true servers from advice with no lie in its history. -/
def World.sound (w : World P) (p : Nat) (r : Record T) (recv : Nat → Bool) : List String :=
  let old := r.live.filter fun c => (w.spentBy c.note.cm c.ht w.ht).isEmpty
  (if nodup (r.got.map fun c => (c.note.cm, c.ht)) && r.got.all fun c => c.note.v == 0 || (good P p c && (w.top.bs.getD c.ht default).holds c.note.cm) then [] else ["sound: phantom credit"]) ++
  (if r.live.all fun c => (w.spentBy c.note.cm (c.ht + 1) (w.ht - P.lag)).isEmpty then [] else ["sound: spend unseen"]) ++
  (if w.canSpend old then [] else ["sound: credits not jointly spendable"]) ++
  (if r.got.all fun c => !r.spent.contains c.note.cm || c.note.v == 0 || !(w.spentBy c.note.cm 0 w.ht).isEmpty then [] else ["sound: false spent mark"]) ++
  (if w.acked.all fun (q, cm, b) => q != p || w.top.bs.all fun k => k.hash != b || !recv k.ht ||
      r.got.any (·.note.cm == cm) || !(w.spentBy cm k.ht w.ht).isEmpty then [] else ["sound: a credit of one copy is lost"]) ++
  (if w.mined.all fun (V, a, _) => a.w == 0 || r.got.all fun c => !V.x.words.contains c.note.cm || c.note.v == 0 ||
      (match c.addr with
        | some fp => !a.host || a.to.any fun (x, v, t) => w.addrs[x]!.w == 0 || (w.addrs[x]!.a.fp == fp && v == c.note.v && txt t == c.text)
        | none => a.w == p) then [] else ["sound: credit under a wrong address or text"])
def World.advs (w : World P) (p : Nat) (mem : Bool) : List Adv :=
  let n := (w.snaps.filter (·.w == p)).size
  if !mem then [some 0] else if n == 0 then [none] else ([some 0, none] ++ ([1, 2, 3].filter (· < n)).map some).eraseDups
def World.lastRec (w : World P) (p : Nat) : Record T := (w.snap p (some 0)).last
/-- NO MISS, NO STRAND, SOUND, THEFT for one copy (p, k): lag empty blocks follow, then one true Sync. -/
def World.close (w : World P) (p : Nat) (k : Adv) (deep : Bool) (suffix := "") : Val :=
    let g := if w.hostile then "strand" else "miss"
    let w1 := w.idle P.lag
    let sn := w.snap p k
    let cls := if deep then "deeply restored" else if k == none && !sn.intact then "restored" else if sn.lied.isSome then "lied-to" else if sn.intact then "intact" else "stale"
    let lo := fun h => sn.lied.all (· ≤ w1.top.ids.getD h 0) && w.cfg.birth ≤ h
    (w1.step (.sync p k { deep })).val fun w2 =>
      if w2.res.isSome then w.raise [s!"cap: sync fails under true servers{suffix}"] else
      let r := w2.lastRec p
      let s := w1.short p r lo lo
      w.raise ((if s == 0 then [] else [if w.hostile && s ≤ w.gifts p && w1.short p r lo (fun _ => false) == 0 then "count: own change short by at most A's gifts" else s!"{g}: {cls} copy{suffix}"]) ++
        (if s == 0 && w1.short p r (w.cfg.birth ≤ ·) (w.cfg.birth ≤ ·) > 0 then ["extra miss: until a rescan after a lie"] else []) ++
        (if sn.lied.isNone then w1.sound p r lo else
          if r.live.all fun c => w1.top.sp.all fun (x, _, _, h) => x != c.note.cm || !lo h || h + P.lag > w1.ht then [] else ["sound: spend unseen after a lie"]) ++
        (if w.fr.any (·.1 == .adv) && deep && (let K := w.K; r.live.any fun c => K.forge (P.ask (seed p) c.own.path)) then ["theft"] else []))
/-- the copies that the search closes -/
def World.credit (w : World P) (mem : Bool) (suffix := "") (all := true) : Val :=
  let ps := [1, 2, 3, 4].filter fun p => w.addrs.any (·.w == p) || (w.apprs.filter (·.w == p)).size > (if p == 3 then 1 else 0)
  sup ps fun p => (if mem && (all || w.burnt.contains p) then w.close p none true suffix else []) ⊻
    sup ((w.advs p mem).filter fun k => (k.isSome || !w.burnt.contains p) && (all || (k != some 1 && k != some 2))) fun k =>
      w.close p k false suffix
/-- NO REPEAT: two mined transactions of honest hosts share a box of b bits in the chain's view; weight 1 - 2^-b. -/
def World.norep (w : World P) : Val :=
  let ms := w.mined.filter fun (_, a, _) => a.host && a.w != 0
  if ms.length < 2 then [] else
  let K := know (ms.map (·.1.x.toW))
  let (ps, st) := ((ms.map (·.1.x.toW)).mapM (pat K)).run {}
  let bx : List (Std.HashMap Nat Nat × Ver × Appr × Nat) := (ps.map (boxes ·)).zip ms
  let mine : Thunk (List Nat) := Thunk.mk fun _ => let KA := know (w.frame [.adv, .reg])      -- words that a payee A derives off chain
    (st.ids.toList.filter fun (t, _) => KA.ded t || (t.f == .h "xof of" && KA.cuts.contains t.a.head!)).map (·.2)
  let hs := bx; let toA := fun (a : Appr) => a.to.any fun t => w.addrs[t.1]!.w == 0
  sup hs.zipIdx fun ((b1, V1, a1, _), i) => sup (hs.drop (i + 1)) fun (b2, V2, a2, _) =>
    let n := b1.fold (fun n j b => if b2.contains j && (toA a1 || toA a2) && mine.get.contains j then n else max n (min b (b2.getD j 0))) 0
    if n == 0 || (toA a1 && toA a2) then [] else
    let name := if a1.w != a2.w && a1.to.any (fun t => a2.to.any (·.1 == t.1)) then "extra repeat: one address given to two payers"
      else if V1.raw || V2.raw then "repeat: after a hostile prover" else if n < 64 then s!"repeat: {n} bits" else "repeat"
    [(name, 1 - Float.pow 2 (-(min n 60).toFloat), w.moves)]
def World.big (w : World P) (p : Nat) (k : Adv) (v : Nat := 14) : List Nat :=
  let l := (w.snap p k).last.live.zipIdx.filter (·.1.note.v ≥ v)
  let fresh := l.filter fun (c, _) => w.apprs.all fun a => a.d.eff.ins.all (·.note != c.note)
  ((fresh.take 1 ++ l.take (if w.cfg.calm then 0 else 1)).map (·.2)).eraseDups
/-- drafts of p to address a, pressed or not, with no version yet, under two epochs old, inputs unspent -/
def World.open' (w : World P) (p a : Nat) : List (Option Nat) := (w.drafts.filter fun (q, to, ins, h, ap) => q == p && to.contains a &&
  w.ht / w.cfg.E ≤ h / w.cfg.E + 1 && ins.all (fun c => (w.spentBy c 0 w.ht).isEmpty) && ap.all fun i => w.vers.all (·.ap != i)).map (·.2.2.2.2)
/-- One more payment on address a by its payer: after waiting d blocks, is it mined in the next block? -/
def World.again1 (w : World P) (p a : Nat) (k : Adv) (d : Nat) (deep := false) : Tr (Bool × World P) := do
  let w ← (w.idle d).step (.sync p k { deep })
  let n := w.vers.size
  let w ← w.step (match w.big p (some 0) with | i :: _ => .pay p (some 0) [(a, 11, 0)] [i] 0 { deep } | [] => .pay p (some 0) [(a, 11, 0)] [] 40 { deep })
  let w ← w.step (.mine ((if w.cfg.calm then List.range n else []) ++ [n]))
  pure (w.top.vs.any (·.1 == n), w)
/-- NO CAP for one copy k of the payer of address a; what is then mined is closed again (HEAL). -/
def World.send1 (w : World P) (mem : Bool) (a : Nat) (k : Adv) : Val :=
    let w := w.idle (w.now - w.ht)      -- a shorter branch first catches up with the clock
    let E := w.cfg.E; let x := w.addrs[a]!
    let sfx := if w.hostile then ", not healed by a new payment" else ""
    let mine := w.apprs.toList.zipIdx.filter fun (y, _) => y.w == x.asker && y.disp.any (·.1 == x.a.fp)
    let paid := mine.any fun (_, i) => w.mined.any (·.1.ap == i)
    let held := ((mine.filter fun (y, i) => !w.mined.any (·.1.ap == i) && y.d.eff.ins.all (fun n => (w.spentBy n.note.cm 0 w.ht).isEmpty) && w.vers.any fun V => V.ap == i && w.ht / E ≤ V.x.epoch + 1).flatMap fun (y, _) => y.disp.filter (·.1 == x.a.fp)).length      -- records
    let lock := !paid && w.mined.any fun (_, y, _) => if y.w == 0 then x.held || mine.any (·.1.job) || w.moves.any (fun m => match m with
      | .reveal p l => p == x.w && l != .outview | .corrupt p => p == x.w || p == x.asker | _ => false) else y.disp.any (·.1 == x.a.fp)
    let draft := !(w.open' x.asker a).isEmpty
    let voided := !draft && w.vers.all fun V => !mine.any (·.2 == V.ap) || V.x.epoch + 1 < w.ht / E || w.mined.any fun (O, _) => O.x.words.any V.x.words.contains
    let refused := fun (w1 : World P) => if w1.apprs.size == w.apprs.size then "count: a holder locks an unpaid address" else "cap: a locked address is not refused before the press"
    let old := fun (w1 : World P) => !(mine.any fun (y, i) => y.host && w.mined.any (·.1.ap == i)) && P.life > 0 && x.ht / E + P.life ≤ w1.ht / E && w1.vers.size == w.vers.size
    let fin := fun (w1 : World P) => w1.credit mem sfx ⊻ w1.norep
    let n := w.vers.size; let e := Move.pay x.asker (some 0) [(a, 11, 0)] [] 40
    (if !paid || held > 0 || w.hostile || w.moves.any (· matches .wipe) then [] else ((w.idle P.lag).steps [.sync x.asker k, e, e, .mine [n + 1, n]]).val fun w1 =>
      if [n, n + 1].all fun v => w1.top.vs.any (·.1 == v) then fin w1 else w.raise ["cap: two payments in flight are not both mined"]) ⊻
    (w.again1 x.asker a k 0).val fun (ok, w1) => if ok then fin w1 else
      w.raise ["extra cap: a send waits or is void"] ⊻ (w.again1 x.asker a k P.lag).val fun (ok, w1) => if ok then fin w1 else
        if w.moves.any (· matches .wipe) && !(paid && (w.snap x.asker k).intact) then w.raise ["extra cap: a send needs the registry"] else
        if old w1 && !w.burnt.contains x.asker then w.raise ["count: an address expires that no honest host has paid"] else
        if lock && voided then w.raise [refused w1] else
        w.raise [if held ≥ P.flight || ((held > 0 || draft) && !paid) then "count: a send waits behind held versions"
          else if w.hostile || old w1 then "extra cap: a past hostile host delays a send" else "cap: a send waits past lag"] ⊻
        (w.again1 x.asker a k (2 * E + P.lag + 1) (w.burnt.contains x.asker)).val fun (ok, w1) => if ok then fin w1 else
          w.raise [if old w1 then "count: an address expires that no honest host has paid"
            else if lock then refused w1 else if paid then "cap: a send on a paid address is blocked" else "cap: a send on an unpaid address is blocked"]
/-- NO CAP for any covered request, when nothing is held and no address is in other hands, spent by age or named too often. -/
def World.anySend (w : World P) (p : Nat) (k : Adv) (to : List (Nat × Nat × Nat)) (ins : List Nat) (vin : Nat) : Val :=
  let w := w.idle (w.now - w.ht)
  let ok := fun (a : Nat) => let x := w.addrs[a]!; let l := w.apprs.toList.filter (·.disp.any (·.1 == x.a.fp))
    let paid := w.mined.any (·.2.1.disp.any (·.1 == x.a.fp))
    x.host && !x.held && x.asker == p && l.all (·.w == p) && (paid || (w.open' p a).isEmpty) && (to.map (·.1)).count a ≤ (if paid then P.flight else 1) &&
    (paid || P.life == 0 || (w.ht + P.lag + 1) / w.cfg.E < x.ht / w.cfg.E + P.life)
  if w.hostile || w.vers.size > w.top.vs.length || (w.snap p k).lied.isSome || w.moves.any (· matches .wipe) || !to.all (ok ·.1) then [] else
  ((w.idle P.lag).steps [.sync p k, .pay p (some 0) to ins vin]).val fun w1 => if w1.res == some "void move" then [] else
    w.raise (if (w1.block w1.tip [w.vers.size] true).top.vs.any (·.1 == w.vers.size) then [] else ["cap: a batch is refused"])
/-- NO CAP, LIFE and FORM as the search closes them. -/
def World.live (w : World P) (mem : Bool) : Val :=
  let E := w.cfg.E
  let pays := (w.addrs.toList.zipIdx.filter fun (x, _) => x.w != 0 && x.asker != 0 && x.host).take 2
  let sfx := if w.hostile then ", not healed by a new payment" else ""
  (sup pays fun (x, a) => sup (w.advs x.asker mem) (w.send1 mem a)) ⊻
  (match w.moves.head?, w.vers.back? with       -- LIFE: the newest version crosses a boundary, and is re-proved there
    | some (.pay p _ _ _ _ s), some V =>
      let n := w.vers.size - 1; let w1 := w.idle (E - 1 - w.ht % E)
      if p == 0 || w.res.isSome || s.cold || w.now > w.ht || s.tip.isSome || !s.add.isEmpty || !s.drop.isEmpty || !(w.block w.tip [n] true).top.vs.any (·.1 == n) then [] else
      w.raise (if (let w2 := w.idle (((w.ht - P.lag - P.L) / E + 2) * E - 2 - w.ht); (w2.block w2.tip [n] true).top.vs.any (·.1 == n)) then [] else ["life: a version dies before the next epoch ends"]) ⊻
      sup (if mem then [some 0, none] else [some 0]) fun k => sup [1, E + 1 + P.L, 3 * E + 1 + P.L] fun d =>
        ((w1.idle d).steps [.prove k V.ap 2, .mine [n + 1]]).val fun w2 => if w2.top.vs.any (·.1 == n + 1) then w2.credit mem sfx else
          w.raise [if d ≤ 2 * E then "life: no re-proof within two epochs" else "extra life: no re-proof four epochs on"]
    | _, _ => []) ⊻
  (match (match w.moves.head? with | some (.pay ..) => some (w.apprs.size - 1) | some (.prove (some 0) ap ..) => some ap | _ => none) with
    | some ap =>       -- LIFE: a press on intact state is not wasted
      let a := w.apprs[ap]!; let all := Move.mine (List.range (w.vers.size + w.apprs.size)); let op := a.to.flatMap (w.open' a.w ·.1)
      let try' := fun (ms : List Move) => ((w.steps (ms ++ [.sync a.w (some 0), .prove (some 0) ap, all])).flat 1).all fun (_, x) =>
        x.mined.any (·.1.ap == ap) || a.d.eff.ins.any fun i => !(x.spentBy i.note.cm 0 x.ht).isEmpty
      if !w.res.any (·.startsWith "prove") || a.w == 0 || !a.intact || !(w.snap a.w (some 0)).intact || w.hostile || w.now > w.ht || w.blks.size > w.top.ids.length ||
        !op.contains (some ap) || op.contains none || (w.drafts.any fun (q, to, _, h, x) => if x == some ap then h + P.lag + 1 < w.ht else      -- or a draft over two epochs old came late
          q == a.w && a.to.any (to.contains ·.1) && h / E + 1 < w.ht / E && w.mined.any fun (V, _, t) => some V.ap == x && t + P.lag + 1 ≥ w.ht) ||
        a.to.any (fun t => w.addrs[t.1]!.held || w.addrs[t.1]!.asker != a.w || w.apprs.any fun y => y.w != a.w && y.to.any (·.1 == t.1)) then [] else
      w.raise (if try' (((op.filterMap id).filter (· < ap)).eraseDups.reverse.map (Move.prove (some 0) ·) ++ [all, .idle P.lag]) || try' [.idle (2 * E + P.lag + 1)] then []
        else ["life: a pressed approval is never provable"])
    | none => []) ⊻
  (let a := w.addrs.size; let n := w.vers.size         -- four payees and two inputs; one address twice; new notes of three addresses as inputs
   if w.t > 16 || !(w.open' 1 0).isEmpty || w.now > 2 + 2 * P.lag + E || w.now > w.ht || w.hostile || (w.snap 1 (some 0)).lied.isSome then [] else (w.steps ((List.replicate 3 (.issue 4 (some 0) 1)) ++ [.idle P.lag, .sync 1 (some 0),
      .pay 1 (some 0) [(0, 5, 0), (a, 6, 1), (a + 1, 7, 0), (a + 2, 8, 0)] [1001, 1002]])).val fun w0 =>
      if w0.res == some "void move" then [] else (w0.steps ([.mine (List.range (n + 1)), .idle P.lag, .sync 1 (some 0),
      .pay 1 (some 0) [(a, 5, 0), (a, 6, 1)] [999], .mine [n + 1], .idle P.lag, .sync 4 (some 0), .pay 4 (some 0) [] [0, 1, 2], .mine [n + 2]])).val fun w1 =>
      if [n, n + 1, n + 2].all fun v => w1.top.vs.any (·.1 == v) then w1.credit mem ⊻ w1.norep else w.raise (if w.apprs.size > 5 || w.vers.size > w.top.vs.length || w.moves.any (· matches .wipe | .file .. | .give _ | .idle (_ + 3)) then [] else ["cap: a batch is refused"])) ⊻
  w.raise ((if P.lag ≥ E || P.depth > P.lag || P.flight < 2 || P.names < 32 || (0 < P.life && P.life < 4) then ["form: lag, flight, names or life out of range"] else []) ++ (if P.tv then ["box: true or void"] else []) ++
    (if P.loose.isNone && w.sess.any (·.2.2.flatten.any fun (q : Q) => P.loc q.db) then ["note: paths are taken to prove filed rows only"] else [])) ⊻
  (sup (w.advs 2 mem) fun k => ((w.step (.issue 2 k 3 (some 0) { failAt := some 0 })).val fun w1 =>
    w.raise ((if w1.res.isNone then [] else ["cap: issue refuses offline"]) ++ w1.flags)).map fun (s, p, t) =>
      (if s == "count: reissue by a blind copy" && p > 0.99 && !w.flags.contains s && (w.addrs.filter (·.w == 2)).size == 1 then "repeat: a blind copy reissues for sure" else s, p, t)) ⊻
  sup [1, 2] fun p => ((w.idle (w.now - w.ht + 2 * E)).step (.sync p (some 0))).val fun w1 =>
    sup (List.range (min 4 (w1.lastRec p).live.length)) fun i => (w1.step (.pay p (some 0) [] [i] 2)).val fun w2 =>
      w.raise (if w2.res.isSome && (w1.snap p (some 0)).lied.isNone then ["cap: a credited note is refused as input"] else [])
/-- KEYS (reported): view-level sync, outgoing recovery, history. -/
def World.keys (w : World P) : Val :=
  let w := w.idle P.lag
  let sy := fun (l : Level) (p : Nat) => w.call "view" p {} 0 (P.sync l (P.key l (seed p)) (w.view w.tip p) P.nil) true
  let a := (sy .inview 2).val fun (x, _, _) => w.raise (match x with
    | .ok (r, _) => if w.mined.all fun (V, a, _) => ((w.due 2 V a).1.map (·.2)).sum ≤ ((r.got.filter (V.x.words.contains ·.note.cm)).map (·.note.v)).sum then [] else ["keys: incoming view misses"]
    | _ => ["keys: no incoming view"])
  let b := (sy .outview 1).val fun (x, _, _) => w.raise (match x with
    | .ok (r, _) => if w.mined.all fun (_, a, h) => a.w != 1 || a.disp.all fun (fp, v) => r.sent.any fun s => s.fp == fp && s.v == v && s.ht == h then [] else ["keys: outgoing view misses"]
    | _ => ["keys: no outgoing view"])
  let c := sup (w.mined.filter fun (_, a, _) => a.w ≤ 1) fun (V, a, h) => sup (w.addrs.toList.filter (·.w == 2)) fun x =>
    if a.w == 1 && !a.disp.contains (x.a.fp, 11) then [] else
    (w.call "" 0 {} 0 (do P.verify (w.view w.tip) (← P.tell (P.key .outview (seed a.w)) (w.view w.tip a.w) ⟨x.a.fp, 11, txt 0, h, (a.d.eff.outs.find? (·.note.v == 11)).map (·.note.cm)⟩ P.nil))).val fun (y, _, _) =>
      if y.toOption != some (x.a.fp, 11) then w.raise (if a.w == 1 then ["keys: no disclosure"] else []) else
      (w.step (.sync 2 none { deep := true })).val fun w1 =>
        w.raise (if (w1.lastRec 2).got.any (fun c => c.ht == h && c.addr == some x.a.fp) || V.ab > 999999 then [] else ["keys: disclosure of an uncredited payment"])
  let d := w.raise (if (know [P.key .issue (seed 2), P.key .inview (seed 2), P.key .outview (seed 2)]).ded (P.key .host (seed 2)) then ["keys: lower keys give the host key"] else [])
  a ⊻ b ⊻ c ⊻ d
def World.assess (w : World P) (mem : Bool) (all := true) : Val := w.raise w.flags ⊻ w.norep ⊻ w.credit mem "" all

/-- Base verdict: no flag but those marked extra, count, note or keys. -/
def verdict (v : Val) : Bool := v.all fun (s, _) => ["extra", "count", "note", "keys"].any (s.startsWith ·)
/-- The same verdict, given a true-or-void read box. -/
def verdictTV (v : Val) : Bool := verdict (v.filter (!·.1.startsWith "box"))
/-- lost / pass given the read box / pass under notes (declared assumptions) / pass -/
def outcome (v : Val) : String := if !verdictTV v then "LOST" else if !verdict v then "PASS GIVEN TV" else
  if v.any (·.1.startsWith "note") then "PASS UNDER NOTES" else "PASS"
/-- The games, quantified: every world that a list of moves without Replay reaches, every wallet, copy and address. -/
def Move.fair : Move → Bool
  | .replay _ => false
  | .issue p _ q _ s => p < 100 && q < 100 && s.fast ≤ 2
  | .pay p _ to _ v s => p < 100 && s.fast ≤ 2 && v < 2 ^ 40 && to.length ≤ 64 && to.all (·.2.2 < 2 ^ 64)
  | .sync p _ s => p < 100 && s.fast ≤ 2 | .prove _ _ _ s => s.fast ≤ 2 | .build p .. | .alien p _ | .askAs p .. => p < 100
  | _ => true
def Reach (P : Proto T) (w : World P) : Prop := ∃ (E : Nat) (ms : List Move) (x : Float),
  P.lag + P.L < E ∧ 2 + P.L ≤ E ∧ ms.all Move.fair ∧ (x, w) ∈ ((World.init P { E }).steps ms).flat 1
def Safe (P : Proto T) : Prop := ∀ w, Reach P w → verdict (w.raise w.flags ⊻ w.norep ⊻ w.live true) ∧
  (∀ p k deep, 0 < p → p < 100 → (deep = true → k = none) → ((w.snapIx p k).isNone → w.burnt.contains p → deep = true) →
    verdict (w.close p k deep)) ∧
  (∀ a k, a < w.addrs.size → w.addrs[a]!.w ≠ 0 → w.addrs[a]!.asker ≠ 0 → w.addrs[a]!.host → verdict (w.send1 true a k)) ∧
  (∀ p k to ins vin, 0 < p → (Move.pay p k to ins vin {}).fair → verdict (w.anySend p k to ins vin))

end Pay
