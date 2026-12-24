import FlatLedger.FlatDesign
/-! The events, and the lists of calls that the finders search. -/
namespace FlatLedger.Par
variable {W : Type} {P : Par W}

/-- Approve's log: account number and request. -/
abbrev Log (P : Par W) := List (ℕ × P.Req)
def Live (ch : List P.Mined) (o : P.Opening) : Prop :=
  ∃ β, o.cm ∈ notes ch β ∧ ∀ f, β ≤ f → f < 2 ^ P.dE → o.nf f ∉ F ch f
/-- Slot i of the form shows a name of o. -/
def Shows (f : P.Form) (i : ℕ) (o : P.Opening) : Prop :=
  i < f.sd.n ∧ ∃ g < 2 ^ P.dE, f.nf0 i = o.nf g ∨ f.nf1 i = o.nf g
/-- Slot i shows the names of o at their dates. -/
def ShowsAll (f : P.Form) (i : ℕ) (o : P.Opening) : Prop :=
  f.nf0 i = o.nf (P.ix f.l) ∧ (P.pb f.l = true → f.nf1 i = o.nf (P.ix f.l + 1))

def Sup (ch : List P.Mined) (cl : List P.Opening) : Prop :=
  cl.Nodup ∧ (∀ o ∈ cl, o.Rng ∧ Live ch o) ∧ pool ch < ((cl.map (·.v)).sum : ℕ)
def Dbl (ch : List P.Mined) (named : List P.Opening) : Prop :=
  (∃ o ∈ named, ∃ k k' : Fin ch.length, ∃ i i', (k, i) ≠ (k', i') ∧ Shows ch[k].f i o ∧ Shows ch[k'].f i' o) ∨
  (∃ k k' : Fin ch.length, k ≠ k' ∧ P.tid ch[k].f.sd = P.tid ch[k'].f.sd) ∨
  ¬ (ch.flatMap (·.f.cms)).Nodup
def Dev (A : ℕ → P.Acct) (lg : Log P) (ch : List P.Mined) (named : List P.Opening) : Prop :=
  ∃ x ∈ ch, ∃ z ∈ lg, P.tid x.f.sd = P.tid (z.2.sd (A z.1)) ∧
    (x.f.sd ≠ z.2.sd (A z.1) ∨ z.2.cap < x.f.fee ∨ z.2.lmax < x.f.l ∨ x.f.cm0 ≠ ((A z.1).op (z.2.change (A z.1) x.f.fee)).cm ∨
     ∃ o ∈ named, ∃ i < x.f.sd.n, ((z.2.plan (A z.1)).c i = some o.cm ∧ (¬ ShowsAll x.f i o ∨ Live ch o)) ∨
       (Shows x.f i o ∧ (z.2.plan (A z.1)).c i ≠ some o.cm))
/-- Output j of the request pays address u of account b. -/
def Pays (A : ℕ → P.Acct) (r : P.Req) (j b u v : ℕ) (rcm : P.K) (text : P.Text) (coin : P.Coin) : Prop :=
  1 ≤ j ∧ j < r.n ∧ u < P.J ∧ r.outs j = .pay ((A b).pk u) ((A b).ek u) v rcm text coin
def Lost (A : ℕ → P.Acct) (lg : Log P) (ch : List P.Mined) : Prop :=
  ∃ x ∈ ch, ∃ z ∈ lg, P.tid x.f.sd = P.tid (z.2.sd (A z.1)) ∧
    (z.2.change (A z.1) x.f.fee ∉ (A z.1).scan ch ∨
     ∃ j b u v rcm text coin, Pays A z.2 j b u v rcm text coin ∧ (⟨u, rcm, v, z.2.a (A z.1), j⟩ : P.InR) ∉ (A b).scan ch)
def Miss (A : ℕ → P.Acct) (lg : Log P) : Prop :=
  ∃ z ∈ lg, ∃ j b u v rcm text coin, Pays A z.2 j b u v rcm text coin ∧
    P.Dec ((A b).dk u) (P.Enc ((A b).ek u) (v, rcm, text) coin) ≠ some (v, rcm, text)
/-- Theft from account b at slot i of form f (that b is unrevealed matters for the bound on Forge only). -/
def ThfAt (A : ℕ → P.Acct) (lg : Log P) (b : ℕ) (o : P.Opening) (f : P.Form) (i : ℕ) : Prop :=
  o.kd = (A b).kd ∧ Shows f i o ∧ ¬ ∃ r, (b, r) ∈ lg ∧ P.tid (r.sd (A b)) = P.tid f.sd ∧ i < r.n ∧
    (r.plan (A b)).c i = some o.cm
/-- The signature read from the ports with the keys of o. -/
def readSig (o : P.Opening) (q : P.Ports) (i : ℕ) : P.Sig := P.sxor q.ct (P.st (P.xor (q.wr i) (o.pad q.ν i)))
def ForgeAt (A : ℕ → P.Acct) (lg : Log P) (b : ℕ) (o : P.Opening) (f : P.Form) (q : P.Ports) (i : ℕ) : Prop :=
  P.Ver (A b).vk (P.tid f.sd) (readSig o q i) ∧ ¬ ∃ r, (b, r) ∈ lg ∧ P.tid (r.sd (A b)) = P.tid f.sd

/-! Calls -/
def Opening.calls (o : P.Opening) : List P.Cl :=
  [.ak o.bl o.kd, .nk o.nk, .pk (P.h (.ak o.bl o.kd)) (P.h (.nk o.nk)), .ow o.rcm (P.pk o.kd o.bl o.nk), .cm o.ow o.a o.j o.v]
def Opening.wide (o : P.Opening) : List P.Cl := o.calls ++ (List.range (2 ^ P.dE)).map fun f => .nf o.kx o.cm f
def Opening.short (o : P.Opening) : List P.Cl := (List.range (2 ^ P.dE)).map fun f => .nm (o.y f)
def Plan.calls (q : P.Plan) : List P.Cl :=
  [.B q.θ (q.D q.n) q.n, .fe1 (P.h (.fe0 q.ow0 q.w q.cap q.lmax)) q.id, .fe0 q.ow0 q.w q.cap q.lmax] ++
  (List.range q.n).map fun i => .D (q.D i) (q.c i) (i+1)
variable (P) in
def tcalls (tr : Bool) (lf : ℕ → W) : ℕ → ℕ → List P.Cl
  | 0, _ => []
  | d+1, p => .nd tr (d+1) (P.tn tr lf d (2*p)) (P.tn tr lf d (2*p+1)) :: (tcalls tr lf d (2*p) ++ tcalls tr lf d (2*p+1))
variable (P) in
def pcalls (tr : Bool) : ℕ → W → List (Bool × W) → List P.Cl
  | _, _, [] => []
  | ht, x, z :: zs => P.up tr ht x z :: pcalls tr (ht+1) (P.h (P.up tr ht x z)) zs
variable (P) in
def fileCalls (l : List ℕ) : List P.Cl :=
  P.tcalls true (fun j => P.h (P.fcall l j)) P.dF 0 ++ (List.range (2 ^ P.dF)).map (P.fcall l)
variable (P) in
def kcalls (vk : P.VK) (uw : W) : List P.Cl := [.vk vk, .kd (P.h (.vk vk)) uw]
def Wit.inCalls (w : P.Wit) (f : P.Form) (i : ℕ) : List P.Cl :=
  (w.op i).calls ++ [w.ycall i (P.ix f.l), w.ycall i (P.ix f.l + 1), .cm (w.ow i) f.sd.a i (w.v' i)] ++
  P.pcalls false 0 (P.leaf (w.op i).cm (w.ins i).β) (w.ins i).path ++
  (List.range (P.ix f.l)).flatMap fun g => P.rcall ((w.ins i).read g) ::
    P.pcalls true 0 (P.h (P.rcall ((w.ins i).read g))) ((w.ins i).read g).path
def Wit.calls (w : P.Wit) (f : P.Form) : List P.Cl :=
  P.kcalls w.vk w.uw ++ (w.plan f.sd).calls ++ (List.range f.sd.n).flatMap (w.inCalls f)
/-- The validator's trees and files at anchor l. -/
def vcalls (ch : List P.Mined) (l : ℕ) : List P.Cl :=
  P.tcalls false (nleaf (pre ch l)) (P.dE + P.dN) 0 ++ (List.range (P.ix l)).flatMap fun g => P.fileCalls (F (pre ch l) g)
/-- The calls under tx and nm of validator and Tie. -/
def tieCalls (f : P.Form) (q : P.Ports) : List P.Cl :=
  [.tx f.sd, .nm q.B] ++ (List.range f.sd.n).flatMap fun i => [.nm (q.y0 i), .nm (q.y1 i)]

/-- What a clean run shows: chain with ports, accounts 0 .. U-1, log, named openings. -/
structure View (P : Par W) where
  len : ℕ
  items : List (P.Mined × P.Ports)
  U : ℕ
  A : ℕ → P.Acct
  lg : Log P
  named : List P.Opening
namespace View
variable (V : View P)
def ch : List P.Mined := V.items.map (·.1)
/-- Clear calls compared on omega bytes. -/
def wide : List P.Cl :=
  V.ch.flatMap (fun x => vcalls V.ch x.f.l) ++ V.lg.flatMap (fun z => (z.2.plan (V.A z.1)).calls) ++
  (List.range V.U).flatMap (fun b => P.kcalls (V.A b).vk (V.A b).uw) ++ V.named.flatMap (·.wide)
/-- Clear calls under nm and tx, compared on the 254 bits. -/
def short : List P.Cl :=
  V.items.flatMap (fun x => tieCalls x.1.f x.2) ++
  V.lg.flatMap (fun z => [.tx (z.2.sd (V.A z.1)), .nm (z.2.plan (V.A z.1)).B]) ++ V.named.flatMap (·.short)
/-- The short collision: a collision of h on the 254 bits among the short calls of the view. -/
def ShortCol : Prop := ¬ TapeTheorems.NoColl (fun c => P.bits (P.h c)) V.short
/-- All calls, with witnesses ws, one an item. -/
def all (ws : List P.Wit) : List P.Cl := V.wide ++ (V.ch.zip ws).flatMap fun z => z.2.calls z.1.f
/-- Accepted by the native rules, with ports that pass Tie. -/
structure Clean : Prop where
  valid : Valid V.len V.ch
  tr : Tr V.ch
  tie : ∀ x ∈ V.items, Tie x.1.f x.2
  approved : ∀ z ∈ V.lg, z.2.Ok
def Wits (ws : List P.Wit) : Prop := List.Forall₂ (fun x w => Rel (stmt V.ch x.1.f) x.2 w) V.items ws
def Thf (Rev : ℕ → Prop) : Prop := ∃ b < V.U, ¬ Rev b ∧ ∃ o ∈ V.named, ∃ x ∈ V.ch, ∃ i, ThfAt V.A V.lg b o x.f i
def Forge (Rev : ℕ → Prop) : Prop :=
  ∃ b < V.U, ¬ Rev b ∧ ∃ o ∈ V.named, ∃ x ∈ V.items, ∃ i < x.1.f.sd.n, ForgeAt V.A V.lg b o x.1.f x.2 i
end View
end FlatLedger.Par
