import BranchLedger.Defs
/-! The safety events, and the lists of calls that the finders search. -/
namespace BranchLedgers.Par
variable {W : Type} {P : Par W}

/-- Approve's log: the public word Y of the key, and the request. -/
abbrev Log (P : Par W) := List (P.Yt × P.Req)
def Live (len : ℕ) (ch : List P.Mined) (ms : List P.Mint) (o : P.Opening) : Prop :=
  ∃ β, Leaf ch ms len o.cm β ∧ ∀ f, β ≤ f → f < 2 ^ P.dE → o.nf f ∉ F ch f
/-- Slot i of the form shows a name of o. -/
def Shows (f : P.Form) (i : ℕ) (o : P.Opening) : Prop :=
  i < f.sd.n ∧ ∃ g < 2 ^ P.dE, f.nf0 i = o.nf g ∨ f.nf1 i = o.nf g
/-- Slot i shows the names of o at their dates. -/
def ShowsAll (f : P.Form) (i : ℕ) (o : P.Opening) : Prop :=
  f.nf0 i = o.nf (P.ix f.sd.br f.l) ∧ (P.pb f.sd.br f.l = true → f.nf1 i = o.nf (P.ix f.sd.br f.l + 1))

def Dbl (ch : List P.Mined) (ms : List P.Mint) (named : List P.Opening) : Prop :=
  (∃ o ∈ named, ∃ k k' : Fin ch.length, ∃ i i', (k, i) ≠ (k', i') ∧ Shows ch[k].f i o ∧ Shows ch[k'].f i' o) ∨
  (∃ k k' : Fin ch.length, k ≠ k' ∧ P.tid ch[k].f.sd = P.tid ch[k'].f.sd) ∨
  ¬ (ms.map (·.cm) ++ ch.flatMap (·.f.cms)).Nodup

/-! Calls -/
def Opening.calls (o : P.Opening) : List P.Cl :=
  [.ak o.bl o.kd, .nk o.nk, .pk (P.h (.ak o.bl o.kd)) (P.h (.nk o.nk)), .ow o.rcm (P.pk o.kd o.bl o.nk), .cm o.ow o.a o.j o.v]
def Opening.wide (o : P.Opening) : List P.Cl := o.calls ++ (List.range (2 ^ P.dE)).map fun f => .nf o.kx o.cm f
def Opening.short (o : P.Opening) : List P.Cl := (List.range (2 ^ P.dE)).map fun f => .nm (o.y f)
def Plan.calls (q : P.Plan) : List P.Cl :=
  [.B q.θ q.sm q.acc q.rem (P.h (.Dk q.D2 q.kd)) q.n q.g, .Dk q.D2 q.kd, .D (P.h (.D q.D0 q.c0 false)) q.c1 true,
   .D q.D0 q.c0 false, .fe1 (P.h (.fe0 q.ow q.w q.cap q.lmax)) q.id, .fe0 q.ow q.w q.cap q.lmax]
variable (P) in
def tcalls (tr : Fin 3) (lf : ℕ → W) : ℕ → ℕ → List P.Cl
  | 0, _ => []
  | d+1, p => .nd tr (d+1) (P.tn tr lf d (2*p)) (P.tn tr lf d (2*p+1)) :: (tcalls tr lf d (2*p) ++ tcalls tr lf d (2*p+1))
variable (P) in
def pcalls (tr : Fin 3) : ℕ → W → List (Bool × W) → List P.Cl
  | _, _, [] => []
  | ht, x, z :: zs => P.up tr ht x z :: pcalls tr (ht+1) (P.h (P.up tr ht x z)) zs
variable (P) in
def fileCalls (l : List ℕ) : List P.Cl :=
  (List.range (P.ntop l)).flatMap (P.tcalls 1 (fun j => P.h (P.fcall l j)) P.dF) ++
  (List.range (P.ntop l * 2 ^ P.dF)).map (P.fcall l)
def File.calls (φ : P.File) : List P.Cl := .po φ.rt φ.hv (2 ^ φ.t - 1) :: (P.tcalls 2 φ.lf 4 0 ++
  (List.range 16).flatMap fun p => [φ.lc p, .vk (φ.Y p)])
variable (P) in
def scalls (s : P.Sd) (ps : List P.Ent) : List P.Cl := [P.txc s, .fr s.rest] ++ ps.map .fm
def Wit.inCalls (w : P.Wit) (f : P.Form) (g j : ℕ) : List P.Cl :=
  (w.op j).calls ++ [w.ycall j (P.ix f.sd.br f.l), w.ycall j (P.ix f.sd.br f.l + 1), .cm (w.ow j) (P.al f.sd.as g) j (w.v' j)] ++
  P.pcalls 0 0 (P.leaf (w.op j).cm (w.ins j).β) (w.ins j).path ++
  (List.range (P.ix f.sd.br f.l)).flatMap fun e => P.rcall ((w.ins j).read e) ::
    P.pcalls 1 0 (P.h (P.rcall ((w.ins j).read e))) ((w.ins j).read e).path
def Wit.seatCalls (w : P.Wit) (f : P.Form) (g : ℕ) : List P.Cl :=
  [w.Bc f.sd g, .Dk w.Ds w.kd, .po w.seat.rt w.seat.hv w.seat.tm, .kd (P.h (.vk w.seat.Y)) w.seat.uw, .vk w.seat.Y] ++
  P.pcalls 2 0 (P.kdp w.seat.Y w.seat.uw) w.seat.path
def Wit.calls (w : P.Wit) (f : P.Form) (g : ℕ) : List P.Cl :=
  w.seatCalls f g ++ (w.plan f.sd g).calls ++ (List.range 2).flatMap (w.inCalls f g)
/-- The validator's tree and files at the anchor, and what it fills in at an off action. -/
def vcalls (ch : List P.Mined) (ms : List P.Mint) (f : P.Form) : List P.Cl :=
  P.tcalls 0 (nleaf ch ms f.l) (P.dT f.sd.br + P.dP) 0 ++ ((List.range (P.ix f.sd.br f.l)).flatMap (fun g => P.fileCalls (F (pre ch f.l) g)) ++
  [.dm P.k0 (P.ix f.sd.br f.l), .cm P.zero (P.al f.sd.as (f.sd.n / 2)) 1 0])
/-- The calls under tx, fm, bn and nm of validator and Tie. -/
def tieCalls (f : P.Form) (q : ℕ → Ports W) : List P.Cl :=
  P.scalls f.sd f.parts ++ ([.bA f.sd.as, .nm (P.h (.dm P.k0 (P.ix f.sd.br f.l)))] ++ (List.range (groups f.sd.n)).flatMap fun g =>
    [P.alc f.sd.as g, .nm (q g).B, .nm (q g).B', .nm ((q g).y0 0), .nm ((q g).y0 1), .nm ((q g).y1 0), .nm ((q g).y1 1)])
def Req.wide (r : P.Req) : List P.Cl := (List.range (groups r.n)).flatMap fun g => (r.plan g).calls
def Req.short (r : P.Req) : List P.Cl := P.scalls r.sd r.parts ++ (List.range (groups r.n)).map fun g => .nm (r.plan g).B

/-- What a clean run shows: chain with the ports of all groups, mints, log, named openings and files. -/
structure View (P : Par W) where
  len : ℕ
  items : List (P.Mined × (ℕ → Ports W))
  ms : List P.Mint
  lg : Log P
  named : List P.Opening
  files : List P.File
namespace View
variable (V : View P)
def ch : List P.Mined := V.items.map (·.1)
/-- Live openings of sum above the pool less mints in flight. -/
def Sup (cl : List P.Opening) : Prop :=
  cl.Nodup ∧ (∀ o ∈ cl, Live V.len V.ch V.ms o) ∧ pool V.ch (V.ms.filter (·.t + P.mat < V.len)) < ((cl.map (·.v)).sum : ℕ)
def Dbl : Prop := Par.Dbl V.ch V.ms V.named
def Dev : Prop := ∃ x ∈ V.ch, ∃ z ∈ V.lg, P.tid x.f.sd = P.tid z.2.sd ∧
  ((x.f.sd ≠ z.2.sd ∨ x.f.parts ≠ z.2.parts) ∨ z.2.cap < x.f.fee ∨ z.2.lmax < x.f.l ∨ x.f.cm0 ≠ z.2.out x.f.fee 0 ∨
    ∃ o ∈ V.named, ∃ i < x.f.sd.n, (z.2.c i = some o.cm ∧ (¬ ShowsAll x.f i o ∨ Live V.len V.ch V.ms o)) ∨
      (Shows x.f i o ∧ z.2.c i ≠ some o.cm))
/-- Place p of the file is unopened, foreign or revealed (not Hon), or its key has an entry with this m and this input. -/
def Moved (Hon : P.Yt → Prop) (φ : P.File) (f : P.Form) (i : ℕ) (o : P.Opening) (p : ℕ) : Prop :=
  ¬ (φ.raw p = none ∧ Hon (φ.Y p)) ∨ ∃ r, (φ.Y p, r) ∈ V.lg ∧ P.tid r.sd = P.tid f.sd ∧ r.c i = some o.cm
/-- A slot shows a name of a note of the file, and fewer than t places moved. -/
def Thf (Hon : P.Yt → Prop) : Prop := ∃ φ ∈ V.files, ∃ o ∈ V.named, o.kd = φ.kd ∧ ∃ x ∈ V.ch, ∃ i, Shows x.f i o ∧
  ∀ S : Finset ℕ, (∀ p ∈ S, p < φ.N ∧ V.Moved Hon φ x.f i o p) → S.card < φ.t
/-- Clear calls compared on w0 bytes. -/
def wide : List P.Cl :=
  V.ch.flatMap (fun x => vcalls V.ch V.ms x.f) ++ V.ms.map (·.call) ++ V.lg.flatMap (·.2.wide) ++
  V.files.flatMap (·.calls) ++ V.named.flatMap (·.wide)
/-- Clear calls under nm, tx, fm, bn, compared on the 255 bits. -/
def short : List P.Cl :=
  V.items.flatMap (fun x => tieCalls x.1.f x.2) ++ V.ms.map (·.alc) ++ V.lg.flatMap (·.2.short) ++ V.named.flatMap (·.short)
/-- Inner ports and witnesses of all groups of a form. -/
abbrev Ring (P : Par W) := ℕ → P.Pc × P.Wit
def all (ws : List (Ring P)) : List P.Cl :=
  V.wide ++ (V.ch.zip ws).flatMap fun z => (List.range (groups z.1.f.sd.n)).flatMap fun g => (z.2 g).2.calls z.1.f g
/-- Accepted by the native rules, with ports that pass Tie. -/
structure Clean : Prop where
  valid : Valid V.len V.ch V.ms
  tr : Tr V.ch
  tie : ∀ x ∈ V.items, ∀ g < groups x.1.f.sd.n, Tie x.1.f g (x.2 g)
  approved : ∀ z ∈ V.lg, z.2.Ok
def Wits (ws : List (Ring P)) : Prop :=
  List.Forall₂ (fun x w => ∀ g < groups x.1.f.sd.n, Rel (stmt V.ch V.ms x.1.f) g (x.2 g) (w g).1 (w g).2) V.items ws
/-- A group below R has its inner port on an honest key that never logged this m. -/
def Fg (Hon : P.Yt → Prop) (ws : List (Ring P)) : Prop := ∃ z ∈ V.ch.zip ws, ∃ g < groups z.1.f.sd.n, g < z.1.f.sd.R ∧
  ∃ Y k, Hon Y ∧ (z.2 g).1 = P.Lk k Y ∧ ∀ r, (Y, r) ∈ V.lg → P.tid r.sd ≠ P.tid z.1.f.sd
end View
end BranchLedgers.Par
