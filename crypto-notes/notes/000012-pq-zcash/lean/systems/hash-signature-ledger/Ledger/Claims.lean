import PrunedLedger.CallLists
/-! The claims, for one H; the list of calls on which each holds is stated separately. -/
namespace PrunedLedger
variable (P : Params) (H : Hash Nat) (S : Scheme Nat)
def val {α} (v : α → Nat) (l : List α) : Int := ((l.map v).sum : Nat)
def WForm.acts (Y : WForm) : List (Act Nat) := (List.range Y.eff.c).flatMap fun j => (Y.v j).acts
/-- meets N1 and has witnesses for all V_j -/
abbrev Ring (an : Nat) (Y : WForm) : Prop := N1 P Y.toForm ∧ Y.WitV P H an
/-- witnessed chain, witnesses of S aside -/
abbrev Wd (ch : WChain) : Prop := WitV P H ch ∧ N6 ch.pub
def Bal (Y : WForm) : Prop :=
  val (·.v) Y.ins = val (·.v) (Y.outs H) + ((Y.last.w : Int) - Y.fee) + Y.eff.vb + Y.fee
def SamePsi (X Y : WForm) : Prop := ∃ t ∈ X.makes H, ∃ t' ∈ Y.makes H, t.ψ = t'.ψ

def RingBalance (an : Nat) (Y : WForm) : Prop := Ring P H an Y → Bal H Y ∧ ∀ j < Y.eff.c, ∃ i < Y.eff.c,
  (Y.v i).clear ∧ (Y.v j).ρ = H .rho [(Y.v i).τ, (Y.v i).g] ∧ (Y.v i).g ∈ Y.grounds H
def RingSharing (an an' : Nat) (X Y : WForm) : Prop := Ring P H an X → Ring P H an' Y →
  (SamePsi H X Y ∨ (∃ a ∈ X.eff.A, a ∈ Y.eff.A) ∨ X.eff.tx H = Y.eff.tx H) →
  (∃ g ∈ X.grounds H, g ∈ Y.grounds H) ∧
  ((∃ N ∈ X.ins, ∃ N' ∈ Y.ins, N.cm H = N'.cm H) ∨ (X.eff.id ≠ 0 ∧ X.eff.id = Y.eff.id))
def BirthOrder (ch : WChain) (ℓ : Nat) (x : Inst) (w : Wit) : Prop := WitV P H ch → ℓ ≤ ch.length →
  x.an = anchor P H (ch.pub.take ℓ) → V P H x w → x.e = ep P ℓ ∧ ∀ s ∈ w.spends,
    (index P s.2.π < ℓ ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧ s.1.tri H ∈ Y.makes H) ∧
    ∀ f < x.e, s.2.birth P ≤ f → s.1.nf H f ∉ F P ch.pub f
def LeafMade (ch : WChain) (t : Tri Nat) : Prop := WitV P H ch → Leaf ch.pub (t.cm H) → t ∈ made H ch
def SpendWindow (ch : WChain) : Prop := WitV P H ch →
  ((forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s)).Pairwise fun a b =>
    a.2.1.mk' H = b.2.1.mk' H → a.1 / P.E < b.2.2.birth P

def unspent (ch : WChain) : List (Tri Nat) :=
  (made H ch).filter fun t => t.cm H ∉ (spent ch).map (·.cm H)
def Covers (ch : Chain) (Ns : List (Full Nat)) : Prop :=
  (∀ N ∈ Ns, Credited P H ch N) → (Ns.map (·.cm H)).Nodup → val (·.v) Ns ≤ pool ch
def Apart (ch : Chain) : Prop := (forms ch).Pairwise fun x y =>
  x.2.eff.tx H ≠ y.2.eff.tx H ∧ ∀ a ∈ x.2.eff.A, a ∉ y.2.eff.A
def SupplyForm (ch : WChain) (Ns : List (Full Nat)) : Prop := Wd P H ch →
  (∀ x ∈ forms ch, Bal H x.2) ∧
  (∀ x ∈ forms ch, ∀ N ∈ x.2.ins, ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H) ∧
  (((spent ch).map (·.cm H)).Nodup ∧ ((spent ch).map (·.mk' H)).Nodup) ∧
  (((made H ch).map (·.ψ)).Nodup ∧ ((made H ch).map (·.cm H)).Nodup) ∧
  Apart H ch.pub ∧ (pool ch.pub = val (·.v) (unspent H ch) ∧ Covers P H ch.pub Ns)

def DistinctNullifiers (ch : WChain) (N N' : Full Nat) (f f' : Nat) : Prop := Wd P H ch →
  Leaf ch.pub (N.cm H) → Leaf ch.pub (N'.cm H) → N.cm H ≠ N'.cm H → N.nf H f ≠ N'.nf H f'
def NullifierOnlySpend (ch : WChain) (N : Full Nat) (f : Nat) : Prop := Wd P H ch → Leaf ch.pub (N.cm H) →
  ∀ x ∈ forms ch, ∀ (i : Nat) p, x.2.pairs[i]? = some p → (p.1 = N.nf H f ∨ p.2 = N.nf H f) →
    ∃ θ, x.2.acts[i]? = some (.spend N θ)
def Meets (X Y : Form) : Prop := ∃ w ∈ X.shows, w ∈ Y.shows
abbrev AtAnchor (ch : WChain) (ℓ : Nat) (Y : WForm) : Prop :=
  ℓ ≤ ch.length ∧ Ring P H (anchor P H (ch.pub.take ℓ)) Y
def NoPreemption (ch : WChain) (ℓ : Nat) (Y : WForm) : Prop := Wd P H ch → AtAnchor P H ch ℓ Y →
  ∀ x ∈ forms ch, (Meets x.2.toForm Y.toForm ∨ SamePsi H x.2 Y) →
    (∃ N ∈ Y.ins, N ∈ x.2.ins) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id)

/-- R is a run on the tx of Y -/
abbrev On (R : Run Nat) (Y : WForm) : Prop := R.Ok P H ∧ R.eff.tx H = Y.eff.tx H
def ApprovalOwner (an : Nat) (Y : WForm) (runs : List (Run Nat)) (avk β : Nat) (N : Full Nat) (f f' j : Nat) :
    Prop := Ring P H an Y → Y.WitS P H S → (∀ R ∈ runs, R.Ok P H) → NoForgery H S runs avk Y →
  j < Y.eff.c → ((N.Of H avk β ∧ ∃ N' ∈ (Y.v j).ins,
      N'.pk H = N.pk H ∨ N'.cm H = N.cm H ∨ N'.nf H f' = N.nf H f) ∨
    ∃ R ∈ runs, R.avk = avk ∧ ∃ c ∈ R.cells, (R.opening P H c).desc H = Y.eff.a j) →
  ∃ R ∈ runs, R.avk = avk ∧ R.eff = Y.eff ∧ R.lo ≤ j ∧ j < R.hi
def Run.acts (R : Run Nat) : List (DAct Nat) := R.cells.flatMap (·.acts)
def Run.Lists (R : Run Nat) (N : Note Nat) : Prop := ∃ a ∈ R.acts, a.spend ∧ a.N = N
/-- the display of R is true of Y -/
def Truth (R : Run Nat) (Y : WForm) : Prop := R.eff = Y.eff ∧ ∀ x ∈ R.cells.zipIdx R.lo,
  x.1.acts.map (fun a => (a.spend, a.N.tri H)) =
    (Y.v x.2).acts.map (fun a => (a.isSpend, a.tri H (Y.v x.2).ρ)) ∧
  (x.1.acts.filter (·.spend)).map (·.N) = (Y.v x.2).ins.map (·.note H) ∧
  (∀ N ∈ (Y.v x.2).ins, ∃ β ∈ x.1.β, N.Of H R.avk β) ∧ (x.1.fee.isSome ↔ x.2 + 1 = Y.eff.c)
def Obeys (R : Run Nat) (Y : WForm) : Prop := (∀ c ∈ R.cells, (∀ f ∈ c.fee,
    Y.change = ⟨f.κ H, Y.eff.a (Y.eff.c - 1), f.w - Y.fee⟩ ∧ Y.cms = Y.change.cm H ∧
      Y.fee ≤ f.cap ∧ f.cap ≤ f.w) ∧ Y.e ≤ c.eb ∧ ∀ h, N2 P h Y.toForm → h < (c.eb + 2) * P.E) ∧
  (R.lo = 0 → R.hi = Y.eff.c → R.lastFee.isSome ∧
    Y.ins.map (·.note H) = (R.acts.filter (·.spend)).map (·.N) ∧
    Y.outs H = (R.acts.filter (!·.spend)).map (·.N.tri H))
def ApprovalTruth (an : Nat) (Y : WForm) (R : Run Nat) : Prop :=
  Ring P H an Y → On P H R Y → Truth H R Y ∧ Obeys P H R Y
def ApprovalRuns (an : Nat) (Y : WForm) (R R' : Run Nat) : Prop := Ring P H an Y → On P H R Y → On P H R' Y →
  (R.hi ≤ R'.lo ∨ R'.hi ≤ R.lo ∨ (R.lo = R'.lo ∧ R.hi = R'.hi ∧ R.avk = R'.avk)) ∧
  R.net = ((List.range' R.lo (R.hi - R.lo)).map Y.net).sum ∧ (R.lastFee.isSome ↔ R.hi = Y.eff.c)
def ApprovalGaps (an : Nat) (Y : WForm) (Rs : List (Run Nat)) : Prop := Ring P H an Y → Rs ≠ [] →
  (∀ R ∈ Rs, On P H R Y) → (if Y.eff.id ≠ 0 ∨ ∃ R ∈ Rs, R.hi = Y.eff.c then 0 else Y.eff.vb) ≤
    (((List.range Y.eff.c).filter fun j => ∀ R ∈ Rs, ¬ (R.lo ≤ j ∧ j < R.hi)).map Y.net).sum
def ApprovalSameTx (an an' : Nat) (X Y : WForm) : Prop := Ring P H an X → Ring P H an' Y →
  X.eff.tx H = Y.eff.tx H → X.eff = Y.eff ∧ X.acts = Y.acts ∧ X.ins = Y.ins ∧ X.outs H = Y.outs H ∧
  (∀ (i : Nat) a, X.acts[i]? = some a → ¬ a.isSpend → X.pairs[i]? = Y.pairs[i]?) ∧
  (X.last.κs = Y.last.κs ∧ X.last.w = Y.last.w ∧ X.last.cap = Y.last.cap) ∧
  ∀ j < X.eff.c, (X.v j).eb = (Y.v j).eb

/-- a named note of an account: the note, avk, β -/
abbrev Own := Full Nat × Nat × Nat
def Own.calls (o : Own) (fs : List Nat) : List Call := (.ak, [o.2.1, o.2.2]) :: o.1.calls H fs
/-- a witnessed chain, a log of runs, named notes of accounts under whose keys nothing is forged -/
def Honest (ch : WChain) (runs : List (Run Nat)) (os : List Own) : Prop := Wd P H ch ∧ WitS P H S ch ∧
  (∀ R ∈ runs, R.Ok P H) ∧ ∀ o ∈ os, o.1.Of H o.2.1 o.2.2 ∧ ∀ x ∈ forms ch, NoForgery H S runs o.2.1 x.2
/-- X is mined once, and the owner of o signed its tx on a true display that lists the note -/
def Approved (ch : WChain) (runs : List (Run Nat)) (o : Own) (X : WForm) : Prop :=
  (∃ R ∈ runs, R.avk = o.2.1 ∧ Truth H R X ∧ Obeys P H R X ∧ R.Lists (o.1.note H)) ∧
  ((forms ch).filter fun y => y.2.eff.tx H = X.eff.tx H).length = 1
def OwnerDecides (ch : WChain) (runs : List (Run Nat)) (os : List Own) (ℓ : Nat) (Y : WForm) : Prop :=
  Honest P H S ch runs os →
  (∀ o ∈ os, Leaf ch.pub (o.1.cm H) →
    Credited P H ch.pub o.1 ∨ ∃ x ∈ forms ch, Approved P H ch runs o x.2) ∧
  (AtAnchor P H ch ℓ Y → (∀ N ∈ Y.ins, N ∈ os.map (·.1)) → ∀ x ∈ forms ch, Meets x.2.toForm Y.toForm →
    (∃ o ∈ os, o.1 ∈ Y.ins ∧ Approved P H ch runs o x.2) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id))
def TheftBound (ch : WChain) (runs : List (Run Nat)) (os : List Own) : Prop :=
  let foreign : Nat × WForm → Bool := fun x => ∀ R ∈ runs, R.eff.tx H ≠ x.2.eff.tx H
  let held : Tri Nat → Bool := fun t => t ∈ os.map (·.1.tri H)
  Honest P H S ch runs os → (∀ R ∈ runs, R.lo = 0 ∧ R.hi = R.eff.c) →
  (∀ x ∈ forms ch, ¬ foreign x → ∀ N ∈ x.2.ins, N ∈ os.map (·.1)) →
  (((forms ch).filter foreign).map fun x => x.2.eff.vb + (x.2.fee : Int)).sum
    + val (·.v) ((((forms ch).filter foreign).flatMap (·.2.makes H)).filter held)
    + val (·.v) ((unspent H ch).filter (!held ·))
    = val (·.v) ((((forms ch).filter (!foreign ·)).flatMap (·.2.makes H)).filter (!held ·)) ∧
  ∀ x ∈ forms ch, ¬ foreign x → ∃ R ∈ runs, Truth H R x.2 ∧ Obeys P H R x.2

def SpendOwnKeys (ch : WChain) (R : Run Nat) (K : Keys Nat) (k : Nat) (N : Note Nat) : Prop := Wd P H ch →
  ∀ x ∈ forms ch, On P H R x.2 → ((∃ a ∈ R.acts, ¬ a.spend ∧ a.N = N) ∨ ∃ c ∈ R.cells, ∃ f ∈ c.fee,
    N = ⟨f.pk, f.w - x.2.fee, x.2.eff.a (x.2.eff.c - 1), f.rcm⟩) → N.pk = (K.full H k N).pk H →
  (Accept P H K ch.pub k N ↔ K.full H k N ∉ spent ch)
section
variable (K : Keys Nat) (r : Nat) (q : Req Nat) (z : Nat) (memo : List Nat)
/-- the device's signature on the plan -/
def psig : Nat := S.sign r ((plan P H K q z id memo).run.msg H)
def pform (ch : Chain) (ℓ fee : Nat) : WForm :=
  build P H (plan P H K q z id memo) (psig P H S K r q z memo) (ch.take ℓ) fee
/-- Prove answers with Y, and the block of Y alone is accepted under the block rules -/
def Alone (ch : WChain) (ℓ fee : Nat) : Prop := let Y := pform P H S K r q z memo ch.pub ℓ fee
  prove P H K (plan P H K q z id memo) (psig P H S K r q z memo) ch.pub ℓ fee = some Y ∧
  Passes P H S ch.pub [] Y ∧ Wd P H (ch ++ [[Y]])
def SpendAlone (ch : WChain) (ℓ fee : Nat) : Prop := Wd P H ch → ch.length + 1 < 2 ^ P.d' → q.Ok P H K →
  Due P H K q (plan P H K q z id memo) ch.pub ℓ fee → Alone P H S K r q z memo ch ℓ fee
def SpendLands (ch : WChain) (ℓ fee : Nat) (ch' : WChain) (b : List WForm) : Prop :=
  Wd P H ch → ch.length + 1 < 2 ^ P.d' → q.Ok P H K →
  Due P H K q (plan P H K q z id memo) ch.pub ℓ fee → Wd P H (ch' ++ [b]) →
  ch'.pub.take ℓ = ch.pub.take ℓ → ch'.length < (ep P ℓ + 2) * P.E →
  (∀ x ∈ q.ins, Credited P H (ch' ++ [b]).pub (K.full H x.1 x.2)) → Unused (ch' ++ [b]).pub q.id →
  Passes P H S ch'.pub (b.map (·.toForm)) (pform P H S K r q z memo ch.pub ℓ fee)
end
/-- a sweep: one spend, all of it to the change address pk -/
def sweep (k : Nat) (N : Note Nat) (pk h : Nat) : Req Nat := ⟨[(k, N)], [], pk, N.v, 0, 0, 0, [], ep P h, []⟩
def SweepAccepted (K : Keys Nat) (r k : Nat) (N : Note Nat) (pk z : Nat) (ch : WChain) : Prop :=
  let q := sweep P k N pk ch.length
  Wd P H ch → ch.length + 1 < 2 ^ P.d' → Accept P H K ch.pub k N →
  ep P ch.length ≤ born ch.pub ((N.tri H).cm H) / P.E + P.K →
  q.Ok P H K ∧ Alone P H S K r q z [] ch ch.length 0 ∧
  (pform P H S K r q z [] ch.pub ch.length 0).ins = [K.full H k N]

/-! View forms: conclusions read public words, named notes, held forms and logs. -/
def PublicCovers (ch : WChain) (Ns : List (Full Nat)) : Prop := Wd P H ch → Covers P H ch.pub Ns ∧
  ((forms ch.pub).flatMap fun x => x.2.shows ++ [x.2.cms]).Nodup ∧ Apart H ch.pub
def PublicTagsApart (ch : WChain) (N N' : Full Nat) (f f' : Nat) : Prop := Wd P H ch →
  ((shown P ch.pub).Pairwise fun a b => ¬ ((a.tg.1 = N.nf H f ∨ a.tg.2 = N.nf H f) ∧
    (b.tg.1 = N.nf H f' ∨ b.tg.2 = N.nf H f'))) ∧
  (Leaf ch.pub (N.cm H) → Leaf ch.pub (N'.cm H) → N.cm H ≠ N'.cm H → N.ψ ≠ N'.ψ ∧ N.nf H f ≠ N'.nf H f')
def PublicNoMeet (ch : WChain) (ℓ : Nat) (Y : WForm) : Prop := Wd P H ch → AtAnchor P H ch ℓ Y →
  (∀ N ∈ Y.ins, Credited P H ch.pub N) → Unused ch.pub Y.eff.id → ∀ x ∈ forms ch.pub, ¬ Meets x.2 Y.toForm
def PublicOwnerRun (ch : WChain) (runs : List (Run Nat)) (o : Own) (f : Nat) : Prop :=
  Honest P H S ch runs [o] → ∀ x ∈ forms ch.pub, o.1.nf H f ∈ x.2.shows → ∃ R ∈ runs, R.avk = o.2.1 ∧
    R.eff = x.2.eff ∧ ∃ v, R.Lists { o.1.note H with v := v } ∧ (Leaf ch.pub (o.1.cm H) → v = o.1.v)
def PublicRunMatch (ch : WChain) (R R' : Run Nat) : Prop := WitV P H ch → R.Ok P H → R'.Ok P H →
  ∀ x ∈ forms ch.pub, R.eff.tx H = x.2.eff.tx H → R.eff = x.2.eff ∧
  (∀ c ∈ R.cells.zipIdx R.lo, (∀ a ∈ c.1.acts.zipIdx, ¬ a.1.spend →
      (chunk P x.2.pairs c.2)[a.2]? = some ((a.1.N.tri H).cm H, a.1.N.ψ)) ∧
    (∀ f ∈ c.1.fee, x.2.cms = Tri.cm H ⟨f.κ H, x.2.eff.a c.2, f.w - x.2.fee⟩ ∧ x.2.fee ≤ f.cap) ∧
    x.2.e ≤ c.1.eb ∧ x.1 < (c.1.eb + 2) * P.E ∧ (c.1.fee.isSome ↔ c.2 + 1 = x.2.eff.c) ∧
    c.1.acts.length = (chunk P x.2.pairs c.2).length) ∧
  (R'.eff.tx H = x.2.eff.tx H → R.hi ≤ R'.lo ∨ R'.hi ≤ R.lo ∨ (R.lo = R'.lo ∧ R.hi = R'.hi))
end PrunedLedger
