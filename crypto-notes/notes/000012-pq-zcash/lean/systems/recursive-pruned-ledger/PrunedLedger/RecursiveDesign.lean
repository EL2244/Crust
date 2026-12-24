import Ledger.MintedClaims
/-! The recursive design: rows, four-word anchors, lifts, and chains witnessed cell by cell. -/
namespace PrunedLedger.M
inductive File | Q | Sp | Cy | Eo deriving DecidableEq, Inhabited
/-- a row of the table: first height, branch number, sizes, authority file, slots a cell, largest threshold -/
structure Row where (first br C nmax ν K : Nat) (file : File) (lam tmax : Nat) (vers : List Nat)
  deriving DecidableEq, Inhabited
/-- P holds M, E, L, d, d' (its other fields are not read); E = 2 ^ lg -/
structure Table where (P : Params) (lg : Nat) (rows : List Row)
def Table.par (T : Table) (r : Row) : Params := { T.P with C := r.C, nmax := r.nmax, ν := r.ν, K := r.K }
/-- the row of block h: the last one that has begun -/
def Table.row (T : Table) (h : Nat) : Row := (T.rows.filter (·.first ≤ h)).getLastD default
def Table.at (T : Table) (h : Nat) : Params := T.par (T.row h)
structure Table.Ok (T : Table) : Prop where
  E : T.P.E = 2 ^ T.lg
  zero : ∃ r ∈ T.rows, r.first = 0
  rise : T.rows.Pairwise fun r r' => r.first < r'.first ∧ r.br ≠ r'.br
  par : ∀ r ∈ T.rows, (T.par r).Ok
/-- branch number and expiry are the first two words of ext, so tx binds them -/
def _root_.PrunedLedger.Eff.br {W} (x : Eff W) : Nat := x.ext.getD 0 0
def _root_.PrunedLedger.Eff.ex {W} (x : Eff W) : Nat := x.ext.getD 1 0
variable (T : Table) (H : Hash Nat)
abbrev N7 (h : Nat) (Y : Form) : Prop := Y.eff.br = (T.row h).br ∧ (Y.eff.ex = 0 ∨ h ≤ Y.eff.ex)

/-- the members of as = (an_0, …) that have epoch e -/
def ofEp (as : List Nat) (e : Nat) : List Nat := (as.zipIdx.filter fun a => ep T.P a.2 = e).map (·.1)
def spanArgs (as : List Nat) : List Nat := let e := ep T.P as.length
  [if e = 0 then 0 else tree (H .spn) (T.lg + 1) (ofEp T as (e - 1)), tree (H .spn) (T.lg + 1) (ofEp T as e)]
/-- the fourth word of an_ℓ from the earlier anchors -/
def span (as : List Nat) : Nat := if as = [] then 0 else H .spn (spanArgs T H as)
/-- an_0, …, an_{ℓ-1} -/
def ancs (ch : Chain) : Nat → List Nat
  | 0 => []
  | ℓ + 1 => ancs ch ℓ ++ [H .an [ep T.P ℓ, rt T.P H (ch.take ℓ), hist T.P H (ch.take ℓ), span T H (ancs ch ℓ)]]
def an (ch : Chain) (ℓ : Nat) : Nat :=
  H .an [ep T.P ℓ, rt T.P H (ch.take ℓ), hist T.P H (ch.take ℓ), span T H (ancs T H ch ℓ)]
/-- the calls for an_0, …, an_ℓ with ℓ the length -/
def anCalls (ch : Chain) : List Call := (List.range (ch.length + 1)).flatMap fun ℓ =>
  let as := ancs T H ch ℓ; let e := ep T.P ℓ
  (.an, [e, rt T.P H (ch.take ℓ), hist T.P H (ch.take ℓ), span T H as]) :: (anchorCalls T.P H (ch.take ℓ)).tail ++
  (.spn, spanArgs T H as) :: treeCalls H .spn (T.lg + 1) (ofEp T as (e - 1)) ++ treeCalls H .spn (T.lg + 1) (ofEp T as e)
/-- a lift from lo to the anchor that it opens -/
structure Lift where (lo e rt hist : Nat) (π : Path) deriving DecidableEq
def Lift.hi (l : Lift) : Nat := H .an [l.e, l.rt, l.hist, climb (H .spn) l.lo l.π]
def Lift.calls (l : Lift) : List Call := (.an, [l.e, l.rt, l.hist, climb (H .spn) l.lo l.π]) :: climbCalls H .spn l.lo l.π
/-- none or more lifts from a to b -/
def Lifts : Nat → List Lift → Nat → Prop
  | a, [], b => a = b | a, l :: ls, b => l.lo = a ∧ l.π.length = T.lg + 2 ∧ Lifts (l.hi H) ls b

/-- V1 to V7, the anchor having the fourth word sp -/
abbrev VRest (P : Params) (x : Inst) (w : Wit) (sp : Nat) : Prop := x.an = H .an [x.e, w.rt, w.hist, sp] ∧
  V2 H x w ∧ V3 P H x w ∧ V4 H x w ∧ V5 P H x w ∧ V6 H x w ∧ V7 P H w
/-- what V8 or a cache shows -/
abbrev Absent (ch : Chain) (e : Nat) (w : Wit) : Prop :=
  ∀ s ∈ w.spends, ∀ f < e, s.2.birth T.P ≤ f → s.1.nf H f ∉ F T.P ch f
/-- each cell has a witness at an anchor at or below h -/
def Cells (P : Params) (ch : Chain) (h : Nat) (Y : WForm) : Prop := ∀ j < Y.eff.c, ∃ ℓ ≤ h,
  VRest H P (Y.inst P (an T H ch ℓ) j) (Y.v j) (span T H (ancs T H ch ℓ)) ∧ Absent T H ch Y.e (Y.v j)
/-- a mint: no action, one leaf; it makes (κ, H_mint(id), v) -/
def mint (κ id v : Nat) : WForm :=
  { eff := ⟨0, -v, id, [], [], [H .mint [id]]⟩, ℓ := 0, e := 0, pairs := [], fee := 0
    cms := Tri.cm H ⟨κ, H .mint [id], v⟩, vw := [{ (default : Wit) with κs := κ, w := v }], sw := [] }
def Mint (Y : WForm) : Prop := ∃ κ v, Y.eff.id ≠ 0 ∧ Y = mint H κ Y.eff.id v
/-- the public rules of a form in block h, under its row -/
abbrev Pub (h : Nat) (Y : Form) : Prop := N1 (T.at h) Y ∧ h / T.P.E ≤ Y.e + 1 ∧ N3 Y ∧ N7 T h Y
/-- witnessed, authority aside -/
def Wd (ch : WChain) : Prop := N4 T.P ch.pub ∧ N6 ch.pub ∧
  ∀ x ∈ forms ch, Mint H x.2 ∨ Pub T x.1 x.2.toForm ∧ Cells T H (T.at x.1) ch.pub x.1 x.2
end PrunedLedger.M
