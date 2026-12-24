import WalletProgram.WalletProgram
import WalletGames.Syntax
/-! The shell as a function: program, prover and engine as one HushGames.Prog. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore
variable (N : HushGames.Net) (E : Env)
abbrev Gp := Option (N.I × Nat × Nat)
inductive Msg (Em : Type) | tip | blocks (f : Nat) (bs : List (E.Hx × E.Raw)) (top : Nat) | proved (j : E.I) (b : ByteArray) | aux (b : ByteArray) | eng (m : Em)
inductive Req | one (i : Nat) | leaf | share (r : E.Ro) | enrol (r : E.Ro) | shw (c : E.Cd) (x : E.Sh) | press (rid : E.I) (x : E.Rq)
inductive Rep | part (b : Bool) (x : E.Pt) | card (c : E.Cd) | shown | pressed (rid : E.I) (g : E.G)
/-- what a host's settings (group, birthday) change -/
structure Fn where
  (tag : E.K → E.I) (read : E.Hx → E.Raw → List E.B → Option E.B) (ok : E.Act → Nat → E.N → Nat → Bool) (fits : E.Act → Nat → List (E.N × Nat) → Bool)
  (key : E.Act → Nat → List (E.N × Nat) → E.N × Nat → Option Nat) (build : E.A → E.K → List E.B → E.Act → List E.N → List Nat → E.I → Option E.P)
  (prove : E.A → E.K → List E.B → E.P → List (Nat × E.G) → Nat → Nat → Option E.F)
  (ros1 : List E.Pt → Option E.Ro) (fit : E.Ro → E.Cd → Bool) (keysR : E.Ro → E.K) (cdAcct : E.Cd → Nat) (keys1 : List E.Cd → Option E.K)
structure Link : Type 1 where
  (up : E.I → N.I) (dn : N.I → E.I) (hx : E.Hx → N.Hdr) (ro : Gp N → E.Ro → N.Ro) (unro : N.Ro → E.Ro)
  (fn0 : Gp N → Nat → Fn E) (kid : E.K → E.I)      -- kid: the disk key
  (act : E.K → Nat → HushGames.Pay N.I → Bool → Bool → Bool → Option E.Act) (choice : E.K → N.I → Nat → Option Nat) (aid : Nat → E.I) (unaid : E.I → Nat)
  (held : E.K → List E.N → List (N.I × List (N.I × Nat))) (sent : E.K → List E.B → List N.I) (lines : E.K → List E.N → List E.B → List (N.I × List (HushGames.To N.I))) (form : E.Wi → N.Form) (serv : ByteArray → Option N.Ask)
  make : E.A → E.K → E.Q → E.F → Option ByteArray → Option E.Rd → E.I → Option E.Wi × List ByteArray      -- the own prover
  -- the keyless engine and the advice files
  (Eg Adv Em Get : Type) [dG : DecidableEq Get] [dM : DecidableEq (Msg E Em)]
  (adv0 : Adv) (boot : Nat → Adv → Eg) (disk : Eg → Adv) (start : Eg → Nat → Array E.I → Eg) (hint : Eg → ByteArray → Eg)
  lane : Eg → Nat → Option (List N.Hdr × Em) → Eg × List Get × List (Nat × E.Hx × E.Raw × Bool)
  (loc : Array E.I → Get) (ora : Eg → List N.Hdr → HushGames.Sigs N.I → List N.Pf → E.A)
  (serve : List N.Blk → Get → List N.Hdr × List N.Pf × Msg E Em) (bound : Nat × Nat)
  -- the device: every output has pages
  dev : N.I → Gp N × Req E → N.I → Option (N.Pages × Rep E × HushGames.Sigs N.I)
  (about : E.Rq → N.I) (ins : E.Rq → List N.I) (reqW : Gp N × Req E → List N.I) (tags : Gp N × Req E → List (List N.I × N.I)) (repW gave : Rep E → List N.I)
attribute [instance] Link.dG Link.dM
variable {N E} (L : Link N E)
@[reducible] def Link.fn (g : HushGames.Cfg N) : Fn E := L.fn0 g.grp g.born
@[reducible] def Link.env (g : HushGames.Cfg N) : Env := { E with
  me := g.me, known := fun l => g.upto = 0 || l < g.upto, n := (g.grp.map (·.2.2)).getD 1, t := fun _ => (g.grp.map (·.2.1)).getD 1, tag := (L.fn g).tag, read := (L.fn g).read, ok := (L.fn g).ok, fits := (L.fn g).fits, key := (L.fn g).key
  build := (L.fn g).build, prove := (L.fn g).prove, ros1 := (L.fn g).ros1, fit := (L.fn g).fit, keysR := (L.fn g).keysR, cdAcct := (L.fn g).cdAcct, keys1 := (L.fn g).keys1 }
abbrev Link.File := Σ g : Gp N × Nat, E.K × Disk (L.env ⟨g.1, g.2, 0, 0⟩)
/-- the MAC opens under the disk key; a View of other settings is dropped, plan files stay -/
def Link.load (g) (fs : List L.File) (k : E.K) : Option (Disk (L.env g)) := (fs.find? (L.kid ·.2.1 = L.kid k)).map fun f => (if e : f.1 = (g.grp, g.born) then (e ▸ f.2.2.1 : View (L.env ⟨(g.grp, g.born).1, (g.grp, g.born).2, 0, 0⟩).sys) else .new k, f.2.2.2)
abbrev GOut := HushGames.Out N L.Get (Gp N × Req E) (E.I × E.J × E.I)      -- a job's last word, the txid, is the game's
def Why.num : Why → Nat | .oldTip => 0 | .plan => 1 | .press => 2 | .doubt => 3 | .redo => 4 | .update => 5
/-- a kept file is open until it is paid; an act with no file is dead or paid for good -/
def fate (m : List (E.I × Nat)) (l : List E.Q) (a : E.I) : HushGames.Fate := if l.any fun q => q.aid = a && m.any (·.1 = E.txid q.plan) then .paid else .open
def nm (s : Nat) : String := String.ofList (.replicate (s + 1) 's')
structure Host (g : HushGames.Cfg N) where (s : State (L.env g)) (e : L.Eg) (fs : List L.File) (via : List (E.I × Nat) := []) (id : Nat := 0) (hs : List N.Hdr := []) (out : List (GOut L) := [])
variable {L} {g : HushGames.Cfg N} (h : Host L g) (now : Nat) (co : E.I) (a : L.Eg → E.A)
def Host.put (l : List (GOut L)) : Host L g := { h with out := h.out ++ l }
/-- one output of the program: to the world, to the engine, or to the prover and back -/
def Host.emit : Out (L.env g) → Host L g
  | .ones => h.put ((List.range E.accts).map (fun i => .ask 0 0 (g.grp, .one i))) | .leaf m => h.put [.ask m 0 (g.grp, .leaf)] | .share m r => h.put [.ask m 0 (g.grp, .share r)] | .enrol m r => h.put [.ask m 0 (g.grp, .enrol r)]
  | .shw m d x => h.put [.ask m h.id (g.grp, .shw d x)] | .press m i x _ => h.put ((h.s.file i).toList.map fun q => .ask m (L.unaid q.aid) (g.grp, .press i x))
  | .sync s ids => if E.stream then let y := L.lane (L.start h.e now ids) now none; { h with e := y.1 }.put (y.2.1.map (.get (s.length - 1))) else h.put [.get (s.length - 1) (L.loc ids)]
  | .pack s w _ _ => h.put [.send s (L.form w)] | .job j x => h.put (((h.s.held.lookup j).filter fun y => (h.s.file y.q.rid).any fun q => !q.stop && h.s.core.any (·.v.due q)).bind fun y => (h.via.lookup y.q.aid).map (.job · (j, x, E.txid y.q.plan))).toList
  | .aux w b => if w = "" then { h with e := L.hint h.e b } else h.put ((L.serv b).toList.map (.serv (w.length - 1)))
  | .make j q _ f b rd => match h.s.core with
    | some k => let y := L.make (a h.e) k.k q f b rd co; { h with s := (step (E := L.env g) ⟨now, now, co, a h.e⟩ h.s (.made j y.1 y.2)).1 } | none => h
  | .bal _ (some v) l => h.put (h.s.core.toList.map fun k => .show (L.up v.tip) (L.held k.k (v.held.map (·.x))) (L.sent k.k v.chain) ((l.map (·.aid)).eraseDups.map fun x => (L.unaid x, fate (E := E) v.mined l x)) (L.lines k.k (v.held.map (·.x)) v.chain))
  | .ask w _ => h.put [.say w.num] | .roster r => h.put [.keep (L.ro g.grp r)] | .note _ => h.put [.say 9] | _ => h
def Host.run (i : In (L.env g)) : Host L g := let r := step (E := L.env g) ⟨now, now, co, a h.e⟩ h.s i; r.2.foldl (Host.emit · now co a) { h with s := r.1 }
/-- work holds of headers heard in this life -/
def Host.lane (m : Option (List N.Hdr × L.Em)) : Host L g := let y := L.lane h.e now m
  y.2.2.zipIdx.foldl (fun h (x, n) => h.run now co (L.ora · h.hs [] []) (.feed x.1 x.2.1 x.2.2.1 (x.2.2.2 && n + 1 = y.2.2.length))) ({ h with e := y.1, hs := (m.map Prod.fst).getD [] ++ h.hs }.put (y.2.1.map (.get (h.s.srv.length - 1))))
def Host.step : HushGames.In N (Msg E L.Em) (Gp N × Req E) (Rep E) → Host L g := let a := (L.ora · [] [] []); let u (x : User (L.env g)) := h.run now co a (.user x); fun
  | .act i (.pay x ln lg v) again hand => match h.s.core.bind (L.act ·.k i x ln lg v.isSome) with
    | some y => let h := { h with via := v.toList.map (L.aid i, ·) ++ h.via }
      let h := (h.s.cards.filter fun d => !hand.isEmpty && !hand.contains d.1).foldl (fun h d => h.run now co a (.user (.lost d.1))) h
      let h := h.run now co a (.user (((h.s.pend.find? fun q => q.aid = L.aid i && !q.stop && h.s.told.contains q.rid && h.s.core.any (·.v.due q)).map fun q => .go .redo q.rid).getD (.pay y)))      -- a bump that was put to her is taken by asking again
      if !again && h.s.pend.all (·.aid ≠ L.aid i) && h.s.sureOf.head? = some (L.aid i) then (h.run now co a (.user (.go .doubt (L.aid i)))).run now co a (.user (.pay y)) else h      -- she is sure that the act is new
    | none => h.put [.say 9]
  | .act i (.addr s j) .. => ((h.s.core.bind (L.choice ·.k s j)).map fun x => { h with id := i }.run now co a (.user (.issue x))).getD (h.put [.say 9])
  | .act _ (.serv s) .. => u (.opt (nm s).toUTF8)
  | .drop i => (h.s.pend.filter (·.aid = L.aid i)).foldl (fun h q => h.run now co a (.user (.drop q.rid))) h
  | .look => u .look | .stale => (h.s.core.map fun k => u (.go .oldTip k.v.tip)).getD h
  | .rep m _ (some (.part b x, _)) => h.run now co a (.part m b x) | .rep m _ (some (.card d, _)) => h.run now co a (.card m d) | .rep _ _ (some (.shown, _)) => h
  | .rep m _ (some (.pressed i x, sg)) => h.run now co (L.ora · [] sg []) (.pressed m i x)
  | .rep m (_, .press i _) none => h.run now co a (.pressed m i none) | .rep _ _ none => h
  | .net s _ _ .tip => h.run now co a (.tip (nm s)) | .net _ hs _ (.blocks f bs t) => h.run now co (L.ora · hs [] []) (.blocks f bs t)
  | .net _ _ pf (.proved j b) => h.run now co (L.ora · [] [] pf) (.proved j b) | .net s _ pf (.aux b) => h.run now co (L.ora · [] [] pf) (.aux (nm s) b)
  | .net _ hs _ (.eng m) => h.lane now co (hs, m)
  | .tick => (h.lane now co none).run now co a .wake
variable (L)
def Link.prog : HushGames.Prog N where
  St := Σ g, Host L g; File := L.File; Adv := L.Adv; Msg := Msg E L.Em; Get := L.Get; Req := Gp N × Req E; Rep := Rep E; Job := E.I × E.J × E.I
  boot g fs a r := let x := ConsentProgram.start (E := L.env g) (L.load g fs) ((r.filter fun x => L.ro g.grp (L.unro x.1) = x.1).map (L.unro ·.1)); let o := (L.ora · [] [] [])
    let h := x.2.foldl (Host.emit · 0 E.gen o) { s := x.1, e := L.boot g.born a, fs }; let h := if r.isNone && g.grp.isSome then h.run 0 E.gen o (.user .found) else h; (⟨g, h⟩, h.out)
  step x t co i := let h := { x.2 with out := [] }.step (1000 * t) (L.dn co) i; (⟨x.1, h⟩, h.out)
  disk x := ((x.2.s.disk.map fun y => [⟨(x.1.grp, x.1.born), y⟩]).getD x.2.fs, L.disk x.2.e); adv0 := L.adv0
  tip x := L.up ((x.2.s.core.map (·.v.tip)).getD E.gen)
  dev := L.dev
  about | (_, .press _ x) => L.about x | _ => N.gen
  ins | (_, .press _ x) => L.ins x | _ => []
  ros | (g, .enrol r) => some (L.ro g r) | _ => none
  tags := L.tags; repW := L.repW; gave := L.gave; reqW := L.reqW; jobTx x := L.up x.2.2; serve := L.serve; news _ := ([], .tip); bound := L.bound
end LedgerRules.ConsentProgram
