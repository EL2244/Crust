import Premises.Joined
import Join.SheafStubBound
/-! The first stage's decoder: its columns are sure, so any solver of the decoding equations gives its witness. -/
open Classical
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine
theorem Kit.Built.decA_any {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K]
    [IsScalarTower NodeRounds.F2 B C.K] [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1]
    [Algebra B K1] [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp} {R R0 : Kit C} {Y : Bytes R0.sys Z}
    {w : NRow} {π ap} (h : R.Built K4 K1 Y w π ap) (k : w.Holds) {T : Tip C NodeRounds.F2 B} {ρ} {r : R.sys.Rec} (p : R.Pay w r.id T ρ)
    (b : C.Body) {f} (s : Adm (S := R.sys) r (b.τ (R.sys.last r.id)) f (cols (S := R.sys) r (b.τ (R.sys.last r.id)) f)) {slv} (v : Solves slv) :
    decA (S := R.sys) r (b.τ (R.sys.last r.id)) f =
      T.wit r.hd (Seven.decBy (S := R.sys) T.toSeven slv r b (cols (S := R.sys) r (b.τ (R.sys.last r.id)) f)) :=
  Seven.dec_any (h.pay k p).1.seven b s.sure v
end LoggedLedger
#print axioms LoggedLedger.Kit.Built.decA_any
