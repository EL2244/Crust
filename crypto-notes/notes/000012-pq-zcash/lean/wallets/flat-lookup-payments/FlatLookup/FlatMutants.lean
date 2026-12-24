import FlatLookup.FlatSceneNonVacuity
/-! Tests run in the interpreter. Each switches off one check of FL, or drops one clause, on a run that the node mines with all its own checks on.
    The device refuses nine malicious plans. Five of these cases also show a lost note (checks 90, 189, 193, 195 and 197).
    The other four (checks 196 and 187) show no loss, although their lines also print "loss true". -/
namespace LedgerRules.Safe.Flat
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.ChainCircuits.PS LedgerRules.Safe.Demo List LookupSessions
/-- a hostile host's plan: no check, any edit of the memo -/
def evil (s : Sc) (u : Nat) (r : PS.Ask Nat) (em : List Nat → List Nat := id) (F := F0) (P := Pk) : Option (Plan Nat × List (ChainCircuits.Payee Nat)) := do
  let (ck, j, ys, q) ← Vs.req O Pk (.inl F.X) (av u) (vw u) (Pk.x s.ch.length) r
  let p ← ChainCircuits.build O Pk box .ofNat (fun _ => true) (fun a => pakV O (av u) (vw u) a.2) (Pk.x s.ch.length) q r.z [] r.lane
  pure (p.withMemo (em (← F.memo O P (kd u) (vw u) j r.chg (fun i k => O.H DomainTagNumber.sco [ck, O.num i, O.num k]) ys p.q)), ys)
def dev (F : FL Nat) (n u : Nat) (p : Plan Nat × List (ChainCircuits.Payee Nat)) := (ChainCircuits.press O (Po n) 1 (sd u) (F.chk O (Po n) (kd u) p.2) (cd (sd u)) ((cd (sd u)).tag O 1 (sd u)) none p.1.q).isSome
def hv (s : Sc) (u : Nat) (P := Pk) (F := F0) := (held s u P F).map (·.nt.v.toNat)
def all (_ : Bool × Nat) := true
/-- names on all heights, then Gets -/
def once (u : Nat) (bs : List (Rwb Nat)) (P : Par) (w : Wal := {}) (x : Box := (sy u).ideal bs []) := (nm u bs P 4 0 4 all w x).map (gt u bs P)
def light (s : Sc) (u : Nat) := ((once u (rows s.ch) Pk).map fun w => (bal u Pk w).1).getD []
/-- Prints whether the device passes a plan with check `n` off and on, and whether the node mines it.
    The field "loss" is the value of the predicate given, whatever that predicate tests. -/
def say (n : Nat) (what : String) (r : PS.Ask Nat) (em : List Nat → List Nat) (loss : Sc → Bool) (F := F0) (xs : List (ChainCircuits.Payee Nat) := []) : String :=
  match (evil s0 1 r em F).map fun p => (p.1, p.2 ++ xs), (evil s0 1 r em F).bind (s0.run 1 · 1) with
  | some p, some t => s!"{n} off passes {dev F n 1 p}, on passes {dev F 0 1 p}, mined {bareOk kS t.toScn}, loss {loss t}: {what}"
  | _, _ => s!"{n} NO RUN {what}"
def rd {α} [ToString α] (n : Nat) (what : String) (f : Par → Option α) : String := s!"{n} off {f (Po n)}, on {f Pk}: {what}"
def no (u v : Nat) (s : Sc) := !(hv s u).contains v && !(light s u).contains v
def toB := ask s0 1 90 [(ad 2 5, 30, [42])] 5 78
def sweep := ask s0 1 90 [] 5 78
def flip (i b : Nat) (l : List Nat) := l.modify i (· ^^^ 2 ^ b)
def tags (l : List Nat) := flip 8 200 (flip 16 200 l)
def mined (r : PS.Ask Nat) (em : List Nat → List Nat) (u := 1) (P := Pk) := (evil s0 u r em F0 P).bind (s0.run u · 1)
def byM (a : Adr Nat) : PS.Ask Nat := ⟨[], [(a, 9, [1])], -50, 10, 31, { coin := 3 }, 0, 91⟩
def j0 := F0.issue O 0 (F0.ik O (vw 2)) 5
def a0 := F0.adr O Pk 1 (av 2) (vw 2) j0
/-- M tags the entry of an index of kind 0 under B's key -/
def forge : Option Sc := do
  let p ← evil s0 4 (byM a0); let t (a : Nat) (l : List Nat) := l.modify (8 + 8 * a) (· % 2 ^ 192 + 2 ^ 192 * F0.tg O false (F0.tk O a0.ek.tail) p.1.q.hd a)
  s0.run 4 (p.1.withMemo (t 0 p.1.q.hd.memo), p.2) 1
/-- the one entry moved to a = 1 = c, with the tag of that place -/
def past : Option Sc := do
  let p ← evil s0 4 (byM (ad 2 5)); let m := p.1.q.hd.memo
  s0.run 4 (p.1.withMemo (m.take 3 ++ .replicate 8 0 ++ (m.drop 3).modify 5 (· % 2 ^ 192 + 2 ^ 192 * F0.tg O false (F0.tk O (ad 2 5).ek.tail) p.1.q.hd 1)), p.2) 1
def wide (P : Par) : Option (Bool × Bool) := let y : ChainCircuits.Payee Nat := ⟨ad 2 5, [1], 7, false⟩; let n := note O y.a.pk 5 7 (F0.X.fp O y.a) (2 ^ 51) [1] (hr O y.a.ek y.a.pk)
  let h : Hd Nat := ⟨2, [3], 0, Pk.branch, 0, 0, 0, []⟩; let e := F0.entry O Pk (vw 1) h y n 0 0; let h := { h with memo := F0.w0 O 0 :: 0 :: 0 :: e }
  some ((F0.line O P 1 (av 1) (vw 1) [y] h (n, 0)).isSome, (F0.out O Pk (F0.ovk O (vw 1)) [(n.cm O, n.psi)] e).isSome)
def bs := rows tale.ch
def done (P : Par) (w : Wal) := (range 4).all (fun i => w.read.any (·.at i none)) && w.debts.all ((sy 2 P).paid w)
/-- reads what is still unread, pays, asks words -/
def finish (P : Par) (w : Wal) (l := bs) : Option (Bool × List Nat × List Nat) := do
  let w ← [0, 2].foldlM (fun w i => if w.read.any (·.at i none) then some w else nm 2 l P 4 i (i + 2) all w) w
  let w := gt 2 l P w; pure (done P w, bal 2 P w)
def row (i h : Nat) (r : Nat) : List (Job (Fl Nat) (Rwb Nat) Nat) := bs[0]?.toList.map fun b => .row i (h, b.2) (.inl r)
def branch2 := rows ((send s0 1 (ask s0 1 90 [(ad 2 5, 25, [42])] 5 81) 1).getD {}).ch
def edge (w : Wal) (P : Par) (ps : List LookupSessions.Tab) (x : Box := (sy 2).ideal bs []) := wd 2 bs P 4 [((0, 4), ps)] w x
def mutants : List String := [
  say 0 "control" toB id (no 2 30),
  say 90 "the payee's tag is under k_1" toB (fun l => ((evil s0 1 toB).map fun p => [0, 1].foldl (fun l a =>
    l.modify (8 + 8 * a) (· % 2 ^ 192 + 2 ^ 192 * F0.pt O Pk (vw 1) p.1.q.hd a)) l).getD l) (no 2 30),
  say 193 "a 3-word memo on a sweep: never listed" sweep (·.take 3) (no 1 85),
  say 195 "no mark: change and fee note lost" sweep (flip 0 70) (no 1 85),
  -- No loss in the next case: its predicate says that the change still arrives.
  say 196 "a filler's tag is the host's: 8 B of channel in clear" sweep (flip 8 200) (fun s => (hv s 1).contains 85),
  say 197 "a kind that is not live: no reader takes it" (ask s0 1 90 [(F0.adr O Pk 1 (av 2) (vw 2) (F0.issue O 5 (F0.ik O (vw 2)) 5), 30, [42])] 5 78) id (no 2 30),
  -- No loss in the next two cases: their predicates say that the change, or the payment, still arrives.
  say 196 "a filler tagged under a stranger's key (listed, no page)" sweep (fun l => ((evil s0 1 sweep).map fun p => l.take 3 ++ ((p.1.q.outsAt Pk).take 1).flatMap fun x =>
    F0.entry O Pk (vw 1) p.1.q.hd ⟨ad 2 5, [1], 7, false⟩ x.1 x.2 0).getD l) (fun s => (hv s 1).contains 85) F0 [⟨ad 2 5, [1], 7, false⟩],
  say 196 "the payee's entry twice" toB (fun l => ((evil s0 1 toB).map fun p => l.take 3 ++ ((p.1.q.outsAt Pk).filter (·.1.v == 30)).flatMap fun x => p.2.flatMap fun y =>
    [0, 1].flatMap (F0.entry O Pk (vw 1) p.1.q.hd y x.1 x.2)).getD l) (fun s => (hv s 2).contains 30),
  -- The next case does not test for a loss: its predicate is the constant `true`.
  say 187 "the card's kind is not live (refusal only; the loss is at readers that lack the kind)" sweep id (fun _ => true) { F0 with kn := fun _ => 1 },
  rd 189 "version not in the branch row: read" fun P => (mined sweep id).map (hv · 1 P { F0 with kn := fun _ => 0 }),
  rd 217 "a floor outlives the cut: (ended, notes)" fun P => (once 2 (fake bs) P).bind fun w => let w := (sy 2 P).cutF ((sy 2 P).gcF (tidy 2 P w) 4 4) 2
    if w.floor.isEmpty then finish P w else some (true, bal 2 P w),
  say 189 "more cells than the cap" toB id (fun s => !(hv s 2 Pk { F0 with shp := fun c _ => c ≤ 1 }).contains 30) { F0 with shp := fun c _ => c ≤ 1 },
  rd 190 "a range of kind 1 without the fee note, record not its own: check passes (not mined)" fun P => some ((range 9).any fun z =>
    (evil s0 1 (ask s0 1 90 [(F0.X.self O Pk (av 1) (vw 1) 9, 10, [0]), (ad 3 6, 9, [0])] 5 z) (flip 1 9)).any fun p =>
      (F0.chk O P 1 p.2 (av 1) (vw 1) { p.1.q with cells := p.1.q.cells.take 1 }).any (·.any (·.kept))),
  rd 188 "marked without the record" fun P => (mined (ask s0 1 90 [(F0.X.self O Pk (av 1) (vw 1) 9, 10, [0])] 5 78) (flip 1 9)).map (hv · 1 P),
  rd 194 "v = 2^51: (line passes, box opens)" wide,
  rd 198 "SHOW of an index of kind 0 by a card of kind 1: (shown, an honest payment to it is lost)" fun P =>
    (send s0 1 (ask s0 1 90 [(a0, 30, [42])] 5 78) 1).map fun s => ((F0.shw O P 1 tE 1 (sd 2) (cd (sd 2)) ((cd (sd 2)).tag O 1 (sd 2)) j0).isSome, no 2 30 s),
  rd 199 "tag not tested: (scan, lookup) part" fun P => (mined (byM (ad 2 5)) (flip 8 200) 4).map fun s => (hv s 2 P, light s 2),
  rd 200 "kind not tested" fun P => forge.map (hv · 2 P),
  rd 201 "record tried on an unmarked body: (scan, lookup) part" fun P => (mined sweep (flip 0 70)).map fun s => (hv s 1 P, light s 1),
  rd 189 "entry a >= c credited" fun P => past.map (hv · 2 P),
  rd 191 "kind not in the seed: a string of kind 0 is a tag key of kind 1" fun P =>
    some (F0.X.dk O (F0.ik O (vr (seedK O P 0 2))) 0 == F0.X.dk O (F0.ik O (vr (seedK O P 1 2))) 0),
  rd 192 "pads on nu under one own key: mark = tag of entry 0 shows the kind; (sweep, pays kind 1)" fun P => [sweep, byM (ad 2 5)].mapM fun r =>
    (evil s0 1 r id { F0 with pd := fun k b A a => F0.tag true k (F0.nu b A a) } P).map fun p => F0.fld O Pk p.1.q.hd 0 == F0.fld O Pk p.1.q.hd 1,
  rd 0 "control: (ended, notes, fundable)" (finish · {}),
  rd 204 "a fake row above the header pays a debt" (finish · { met := [1, 2, 3].flatMap (row 1 9) }),
  rd 205 "met by row, not by job" (finish · { met := row 1 0 7 }),
  rd 207 "a true row that does not file the word pays its debt; 30 is spent" fun P => do
    let w ← edge (← once 2 bs P) P [(2, 4)] { (sy 2).ideal bs [] with look := fun _ _ _ _ => .out fun _ => [(2, 0, 0)] }; finish P w,
  rd 209 "one page a run (a junk row with the same nonce first)" (finish · {} (bs.take 1 ++ bs[1]?.toList.map (fun b => (1, { b.2 with memo := flip 24 200 (tags b.2.memo) })) ++ bs.drop 1)),
  rd 211 "a void N releases the need" fun P => finish P ((nm 2 bs P 4 0 2 all {} ((sy 2).ideal bs [] fun _ _ _ => true)).getD {}),
  rd 213 "rows outlive a fork: false credit" fun P => (once 2 branch2 P).bind fun w => finish P ((sy 2 P).cutF w 1),
  rd 214 "asked counts as clean: a spent input passes" fun P => do bal 2 P <$> edge (← once 2 bs P) P [(0, 2), (2, 4)],
  rd 215 "unmet hits are not kept" (finish · {}),
  rd 216 "Send rests on marks: a spent input passes" (finish · {}),
  rd 218 "needs released outlive the cut" fun P => (nm 2 (fake bs) P 4 2 4 all {}).bind fun w => finish P ((sy 2 P).cutF w 2),
  rd 219 "'no hit' outlives the cut: a spent input passes" fun P => (afterFake 2 bs P).bind fun w => finish P { (sy 2 P).cutF w 2 with read := [] },
  rd 220 "debts outlive the cut: never paid" fun P => (nm 2 (bs ++ bs[1]?.toList.map ((4, ·.2))) P 6 4 6 all {}).bind fun w => finish P ((sy 2 P).cutF w 4),
  s!"PREMISE one word on a table across an edge: {(once 2 bs Pk).bind (edge · Pk [(0, 4)]) |>.map (bal 2 Pk)}, both words {(once 2 bs Pk).bind (edge · Pk [(0, 2), (2, 4)]) |>.map (bal 2 Pk)}",
  s!"PREMISE F_LK: a box that denies {(once 2 bs Pk {} (deny ((sy 2).ideal bs []))).bind (finish Pk)}, healed {(once 2 bs Pk {} (deny ((sy 2).ideal bs []))).bind fun w => finish Pk { met := w.met }}"]
#eval mutants.forM IO.println
def cnt (p : String) := mutants.countP fun l => (l.splitOn p).length > 1
def same (l : String) := match (l.splitOn " off ").getD 1 "" |>.splitOn ", on " with | [a, b] => b.startsWith a | _ => false
-- The 9 counts refusals, of which five come with a loss.
#guard cnt "NO RUN" == 0 && cnt "none" == 0 && cnt "off passes true, on passes false, mined true, loss true" == 9 && mutants.countP same == 2
end LedgerRules.Safe.Flat
