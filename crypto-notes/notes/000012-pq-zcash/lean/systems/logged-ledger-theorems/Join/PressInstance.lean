import Join.PressWorld
import Join.PartWeightFormulas
import Join.JointInhabited
/-! Pieces for the premises of Press, Setup, Press.built and Press.check: a kit with the approval type alone, on closed forms, its side for any h and any circuit with two blocks, and a request that passes the tests. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.Frame
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Real
variable {E B L Gc Gs Cs Sp A : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [IsScalarTower E B L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A]
  (p : Plan E B L Gc Gs Cs Sp A rowP) {Z : Circ E L (Cs × Bool) Gc 7} (P : Z.Block (Fin 32) (Fin 7)) (F : Z.Block (Fin 32) (Fin 3))
/-- The header is (m, g). -/
noncomputable abbrev car : Car :=
  { p.car 4096 (Fin 32) (Fin 32) (Fin 3) 7 with
    Hd := Wd 32 × Fin 16, Link := Wd 32, finLink := inferInstance, neLink := inferInstance }
noncomputable def side (V : Side L) (h : Byte × Str → Wd 64) (ek : Wd 32 ≃ (Fin 32 → E)) (rd : Wd 48 ≃ (Fin 3 → L)) : Side L :=
  { V with H := fun s => h (31, s), Pk := fun k => P.fn (ek k), Fk := fun z => rd.symm (F.fn (ek z)), rd := rd }
/-- A request that passes the tests. -/
theorem ok_exists (V : Side L) : ∃ q : V.par.Req, q.Ok :=
  ⟨⟨0, 2, 1, 0, (0, []), [], z64, ⟨1, 1, fun _ => ⟨zero 48, zero_len _⟩, fun _ => z64, z64, fun _ => none⟩, fun _ => V.par.k0, 0, 0, 0,
    0, 0, 0, fun _ => none, fun _ => z64, 0, fun _ => none⟩, by constructor <;> simp [Par.Req.vin, Par.Req.wg]⟩
end LoggedLedger.Frame
