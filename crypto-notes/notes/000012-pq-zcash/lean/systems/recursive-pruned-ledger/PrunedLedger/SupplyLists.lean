import PrunedLedger.RecursiveDesign
/-! The claims over M.Wd, and the lists. -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat)
/-- N1 and V2 to V6 under the row r -/
abbrev Ring (r : Row) (Y : WForm) : Prop := let P := T.par r; N1 P Y.toForm ∧ ∀ j < Y.eff.c, let x := Y.inst P 0 j
  V2 H x (Y.v j) ∧ V3 P H x (Y.v j) ∧ V4 H x (Y.v j) ∧ V5 P H x (Y.v j) ∧ V6 H x (Y.v j)
/-- a held form of row r, each cell at an anchor at or below ℓ -/
abbrev AtAnchor (r : Row) (ch : WChain) (ℓ : Nat) (Y : WForm) : Prop :=
  r ∈ T.rows ∧ ℓ ≤ ch.length ∧ N1 (T.par r) Y.toForm ∧ Cells T H (T.par r) ch.pub ℓ Y
/-- V's calls, V1 at each anchor that it opens, and the nullifiers of spends below e -/
def formCalls (P : Params) (ch : Chain) (Y : WForm) : List Call := Y.callsV P H ++
  (List.range Y.eff.c).flatMap (fun j => ((List.range (ch.length + 1)).map fun ℓ =>
    (.an, [Y.e, (Y.v j).rt, (Y.v j).hist, span T H (ancs T H ch ℓ)])).filter (Call.val H · ∈ ancs T H ch (ch.length + 1))) ++
  Y.ins.flatMap (·.calls H (List.range Y.e)) ++ if Y.eff.n = 0 then [(.mint, [Y.eff.id])] else []
def calls (ch : WChain) : List Call :=
  anCalls T H ch.pub ++ (forms ch).flatMap fun x => formCalls T H (T.at x.1) ch.pub x.2
/-- all forms meet V6 -/
def MeetsPairs (ch : WChain) : Prop := ∀ x ∈ forms ch, x.2.pairs =
  (List.range x.2.eff.c).flatMap fun j => (x.2.v j).acts.map (·.pair H (x.2.v j).ρ x.2.e)
def AnchorClaims.calls (r : Read) : List Call := (.gap, [r.lo, r.hi]) :: climbCalls H .hn (H .gap [r.lo, r.hi]) r.π
def ReadFresh (ch : WChain) (ℓ q f : Nat) (r : Read) : Prop := MeetsPairs H ch → ℓ ≤ ch.length →
  r.Ok T.P H q f (hist T.P H (ch.pub.take ℓ)) → f < ep T.P ℓ ∧ q ∉ F T.P ch.pub f
def RingBalance (r : Row) (Y : WForm) : Prop := r ∈ T.rows → Ring T H r Y → Bal H Y ∧ ∀ j < Y.eff.c, ∃ i < Y.eff.c,
  (Y.v i).clear ∧ (Y.v j).ρ = H .rho [(Y.v i).τ, (Y.v i).g] ∧ (Y.v i).g ∈ Y.grounds H
def RingOverlap (r r' : Row) (X Y : WForm) : Prop := r ∈ T.rows → r' ∈ T.rows → Ring T H r X → Ring T H r' Y →
  (SamePsi H X Y ∨ (∃ a ∈ X.eff.A, a ∈ Y.eff.A) ∨ X.eff.tx H = Y.eff.tx H) →
  (∃ g ∈ X.grounds H, g ∈ Y.grounds H) ∧
  ((∃ N ∈ X.ins, ∃ N' ∈ Y.ins, N.cm H = N'.cm H) ∨ (X.eff.id ≠ 0 ∧ X.eff.id = Y.eff.id))
/-- the first part from V1 and V7, the second from V8 -/
def AnchorSpends (r : Row) (ch : WChain) (ℓ : Nat) (x : Inst) (w : Wit) (sp : Nat) : Prop := Wd T H ch → ℓ ≤ ch.length →
  x.an = an T H ch.pub ℓ → VRest H (T.par r) x w sp → x.e = ep T.P ℓ ∧ sp = span T H (ancs T H ch.pub ℓ) ∧
    (∀ s ∈ w.spends, index T.P s.2.π < ℓ ∧ ∃ Y, (index T.P s.2.π, Y) ∈ forms ch ∧ s.1.tri H ∈ Y.makes H) ∧
    (V8 (T.par r) H x w → Absent T H ch.pub x.e w)
def LeafMade (ch : WChain) (t : Tri Nat) : Prop := Wd T H ch → Leaf ch.pub (t.cm H) → t ∈ made H ch
def SpendOnce (ch : WChain) : Prop := Wd T H ch →
  ((forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s)).Pairwise fun a b =>
    a.2.1.mk' H = b.2.1.mk' H → a.1 / T.P.E < b.2.2.birth T.P
def SupplyBalance (ch : WChain) (Ns : List (Full Nat)) : Prop := Wd T H ch →
  (∀ x ∈ forms ch, Bal H x.2) ∧
  (∀ x ∈ forms ch, ∀ N ∈ x.2.ins, ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H) ∧
  (((spent ch).map (·.cm H)).Nodup ∧ ((spent ch).map (·.mk' H)).Nodup) ∧
  (((made H ch).map (·.ψ)).Nodup ∧ ((made H ch).map (·.cm H)).Nodup) ∧
  Apart H ch.pub ∧ (pool ch.pub = val (·.v) (unspent H ch) ∧ Covers T.P H ch.pub Ns)
def NfDistinct (ch : WChain) (N N' : Full Nat) (f f' : Nat) : Prop := Wd T H ch →
  Leaf ch.pub (N.cm H) → Leaf ch.pub (N'.cm H) → N.cm H ≠ N'.cm H → N.nf H f ≠ N'.nf H f'
def NfSpendOnly (ch : WChain) (N : Full Nat) (f : Nat) : Prop := Wd T H ch → Leaf ch.pub (N.cm H) →
  ∀ x ∈ forms ch, ∀ (i : Nat) p, x.2.pairs[i]? = some p → (p.1 = N.nf H f ∨ p.2 = N.nf H f) →
    ∃ θ, x.2.acts[i]? = some (.spend N θ)
def MeetSharedInput (r : Row) (ch : WChain) (ℓ : Nat) (Y : WForm) : Prop := Wd T H ch → AtAnchor T H r ch ℓ Y →
  ∀ x ∈ forms ch, (Meets x.2.toForm Y.toForm ∨ SamePsi H x.2 Y) →
    (∃ N ∈ Y.ins, N ∈ x.2.ins) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id)
def CoversApart (ch : WChain) (Ns : List (Full Nat)) : Prop := Wd T H ch → Covers T.P H ch.pub Ns ∧
  ((forms ch.pub).flatMap fun x => x.2.shows ++ [x.2.cms]).Nodup ∧ Apart H ch.pub
def TagsDistinct (ch : WChain) (N N' : Full Nat) (f f' : Nat) : Prop := Wd T H ch →
  ((shown T.P ch.pub).Pairwise fun a b => ¬ ((a.tg.1 = N.nf H f ∨ a.tg.2 = N.nf H f) ∧
    (b.tg.1 = N.nf H f' ∨ b.tg.2 = N.nf H f'))) ∧
  (Leaf ch.pub (N.cm H) → Leaf ch.pub (N'.cm H) → N.cm H ≠ N'.cm H → N.ψ ≠ N'.ψ ∧ N.nf H f ≠ N'.nf H f')
def FreshForm (r : Row) (ch : WChain) (ℓ : Nat) (Y : WForm) : Prop := Wd T H ch → AtAnchor T H r ch ℓ Y →
  (∀ N ∈ Y.ins, Credited T.P H ch.pub N) → Unused ch.pub Y.eff.id → ∀ x ∈ forms ch.pub, ¬ Meets x.2 Y.toForm
/-- Cells without V4 -/
def CellsW (P : Params) (ch : Chain) (h : Nat) (Y : WForm) : Prop := ∀ j < Y.eff.c, ∃ ℓ ≤ h,
  let x := Y.inst P (an T H ch ℓ) j; let w := Y.v j
  (x.an = H .an [x.e, w.rt, w.hist, span T H (ancs T H ch ℓ)] ∧ V2 H x w ∧ V3 P H x w ∧ V5 P H x w ∧ V6 H x w ∧
    V7 P H w) ∧ Absent T H ch Y.e w
/-- Wd without N3, N6, N7 and V4 -/
def Wv (ch : WChain) : Prop := N4 T.P ch.pub ∧ ∀ x ∈ forms ch, Mint H x.2 ∨
  N1 (T.at x.1) x.2.toForm ∧ x.1 / T.P.E ≤ x.2.e + 1 ∧ CellsW T H (T.at x.1) ch.pub x.1 x.2
def CoversWeak (ch : WChain) (Ns : List (Full Nat)) : Prop := Wv T H ch → Covers T.P H ch.pub Ns
end PrunedLedger.M
