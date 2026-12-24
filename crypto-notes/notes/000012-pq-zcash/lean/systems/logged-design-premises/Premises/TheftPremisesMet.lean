import Premises.TheftOnBytes
import Join.SealGroupApproval
/-! The premises of thief_bytes as one structure. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par
namespace Theft
open LoggedLedger.Frame ApprovalProof ApprovalProof.Plan WitnessLedger.Real
/-- The data of thief_bytes up to the devices: fields, the approval's circuit, kits and setups for each value of the drawn constants. -/
structure Cast where
  C : Car
  (E B Gc Gs Cs Sp A K K' K4 K1 Cp Bs Ks Kt Yy J Bk Ω Us : Type)
  [i1 : Field E] [i2 : Field B] [i3 : Algebra (ZMod 2) B] [i4 : Algebra E B] [i5 : CharP B 2] [i6 : Fintype E] [i7 : Fintype B]
  [i8 : Fintype Gc] [i9 : Nonempty Gc] [i10 : Fintype Gs] [i11 : Fintype Cs] [i12 : Fintype Sp] [i13 : AddCommGroup A] [i14 : Fintype A]
  [i15 : Algebra (ZMod 2) C.K] [i16 : Algebra B C.K] [i17 : IsScalarTower (ZMod 2) B C.K] [i18 : Algebra E C.K]
  [i19 : Field K4] [i20 : Algebra B K4] [i21 : Algebra K4 C.K] [i22 : IsScalarTower B K4 C.K] [i23 : Fintype K4]
  [i24 : Field K1] [i25 : Algebra B K1] [i26 : Algebra K1 C.K] [i27 : IsScalarTower B K1 C.K] [i28 : Fintype K1] [i29 : Fintype Cp]
  [j1 : Field Ks] [j2 : Fintype Ks] [j3 : Algebra Seal.F2 Ks] [j4 : Field Bs] [j5 : Fintype Bs] [j6 : Algebra Bs Ks] [j7 : Field Kt]
  [j8 : Fintype Kt] [j9 : Algebra Seal.F2 Kt] [j10 : CharP Kt 2] [j11 : Fintype Yy] [j12 : DecidableEq Yy] [j13 : Fintype J]
  [j14 : Fintype Ω] [j15 : Fintype Us]
  p : Plan E B C.K Gc Gs Cs Sp A rowP
  σ : Ser p
  Z : Circ E C.K (Cs × Bool) Gc 7
  P : Z.Block K (Fin 7)
  F : Z.Block K' (Fin 3)
  wit : (K → E) → (K' → E) → C.Wit
  ν : Law Ω
  rd : Wd 48 ≃ (Fin 3 → C.K)
  (R R0 : Ω → Kit (bytes C))
  D : Std C
  Q : Ω → p.Reading 4096 7 C.Hd (bytes C).Port Unit Unit C.Chal
  U : ∀ o, Press σ (Q o) (R o) {D with node := fun _ => false}.w P F wit
  V0 : Side C.K
  hm : Ω → Hm C.K
  T : ∀ o, Setup (U o) {V0 with hm := hm o} Us rd
  unif : Unif ν hm
  hU : Fintype.card Us ≤ 2 ^ 50
  (δ n m : Ω → ℕ)
  Zs : Sponge B C.K Cp
  Ys : ∀ a, Bytes (R0 a).sys Zs
  r : NRow
  kit : r.Holds
  K0 : r.K = 0
  π : C.Ty → C.Hd → C.Sl → ℝ
  ap : C.Ty → Prop
  built : ∀ a, (framed (R a) {D with node := fun _ => false}.w).Built K4 K1 (Ys a) r π ap
  G : ∀ a, Spec (framed (R a) {D with node := fun _ => false}.w).sys
  c : C.Cl
  w : CRow
  row : w ∈ trows
  d0 : ∀ a, (framed (R a) {D with node := fun _ => false}.w).sys.Rec × (fm (R a) {D with node := fun _ => false}.w).Head
  b0 : ∀ a, (framed (R a) {D with node := fun _ => false}.w).sys.Body
  o0 : ∀ a, Out (fm (R a) {D with node := fun _ => false}.w) (Side.par {V0 with hm := hm a})
attribute [instance] Cast.i1 Cast.i2 Cast.i3 Cast.i4 Cast.i5 Cast.i6 Cast.i7 Cast.i8 Cast.i9 Cast.i10 Cast.i11 Cast.i12 Cast.i13 Cast.i14 Cast.i15
  Cast.i16 Cast.i17 Cast.i18 Cast.i19 Cast.i20 Cast.i21 Cast.i22 Cast.i23 Cast.i24 Cast.i25 Cast.i26 Cast.i27 Cast.i28 Cast.i29
  Cast.j1 Cast.j2 Cast.j3 Cast.j4 Cast.j5 Cast.j6 Cast.j7 Cast.j8 Cast.j9 Cast.j10 Cast.j11 Cast.j12 Cast.j13 Cast.j14 Cast.j15
/-- The devices, with uniform secret keys. -/
noncomputable abbrev Cast.X (a : Cast) (o : a.Ω) :=
  (a.T o).world (Calls.fl _) 0 (a.δ o) (a.d0 o) (a.b0 o) (a.o0 o) (fun _ => .done (a.o0 o)) fun _ => trivial
/-- The block proof and the program of all other parties. -/
structure Crew extends Cast where
  Θ : ∀ o, Closer Bs Ks Kt Yy J (toCast.X o).toReads (G o) Bk
  t : ∀ o Ys, LoggedLedger.Pw (G o) ((toCast.X o).Pv Ys) (Out (fm (R o) {D with node := fun _ => false}.w) (Side.par {V0 with hm := hm o}))
  costs : ∀ o Ys, (t o Ys).Costs (n o) (m o)
  idle : ∀ o, (toCast.X o).o0.moves = []
  whole : ∀ o Ys, (t o Ys).All (toCast.X o).Whole1
noncomputable abbrev Crew.W (a : Crew) (o : a.Ω) := (a.Θ o).raid (a.t o) (a.costs o) (a.idle o)
noncomputable abbrev Crew.L (a : Crew) (o : a.Ω) :=
  (a.W o).world.game.low false (fun id => ⟨no_node ((a.built o).sized a.kit) a.K0 id, rfl⟩) ((a.W o).whole (a.whole o))
/-- All premises of thief_bytes: work, the three finders, names, and the three gaps. -/
structure Case extends Crew where
  Tm : ℕ
  (prf prp key : ℝ)
  hT : (Tm : ℝ) ^ 10 ≤ 2 ^ w.bits
  fields : ∀ a, m a ≤ 8 * Tm
  fix : ∀ a, (toCrew.L a).flat.Fix (n a) Tm (w.W 60) (w.W 62)
  work : ν.E (fun a => (toCrew.L a).flat.excess Tm (w.W 60) (w.W 62)) ≤ 0
  names : ν.E (fun a => (toCrew.W a).world.game.M.law.P (toCrew.W a).world.game.ledgerGame.ShortCol) ≤ w.ch * Tm / 2 ^ 127
  split : ν.E (fun a => (toCrew.W a).world.game.M.law.P (toCrew.L a).Split) ≤ Tm / w.W 60
  salts : ν.E (fun a => (toCrew.W a).world.salts) ≤ prf
  words : ν.E (fun a => (toCrew.W a).world.words) ≤ prp
  keyed : ν.E (fun a => (toCrew.W a).world.Hit (fun Ys => ((toCrew.W a).world.Pv Ys).kl) fun Ys => ((toCrew.W a).world.Pv Ys).first) ≤
    ν.E (fun a => (toCrew.W a).world.Hit (fun _ => Law.uniform (Wd 60)) fun Ys e _ => ((T a).on Ys).qf c e) + key
/-- The chance of theft against real devices with real keys, over the drawn constants. -/
noncomputable def Case.stolen (a : Case) : ℝ := a.ν.E fun o => (a.W o).Pr (Raid.Stolen (a.X o))
/-- These are the premises: thief_bytes. -/
theorem Case.bound (a : Case) : a.stolen ≤ a.w.level + a.prf + a.prp + 2 * a.key :=
  thief_bytes a.V0 a.hm a.T a.unif a.hU a.δ a.n a.m a.kit a.K0 a.built a.G a.c a.row a.d0 a.b0 a.o0 a.Θ a.t a.costs a.idle a.whole
    a.Tm a.prf a.prp a.key a.hT a.fields a.fix a.work a.names a.split a.salts a.words a.keyed
/-- One secret key whose device takes a request; a group type beside the approval type; the three gaps are 0. -/
def Case.Keyed (a : Case) : Prop := Fintype.card a.Us = 1 ∧ (∀ o Ys, ∃ e, (a.T o).good Ys e) ∧
  (∃ g, ¬ a.ap g ∧ ∀ o b l, (a.T o).typed g b l) ∧ a.prf = 0 ∧ a.prp = 0 ∧ a.key = 0
end Theft
end LoggedLedger
#print axioms LoggedLedger.Theft.Case.bound
