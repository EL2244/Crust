import Join.Theft
import Join.ShortHeaders
import Join.KitBuilt
import Join.RowTable
import Join.ShortLink
import Join.TheftInMean
import Join.ByteDigestFormat
/-! The link of theft_bound in the mean over hm to the real format. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger LoggedLedger.Frame WitnessLedger.Real
variable {L Key Acc Ω : Type} [Field L] [Fintype L] [Fintype Key] [Fintype Acc] [Fintype Ω] {C : Car}
variable (Z : Side L) (R : Kit (bytes C))
/-- Worlds on Side.par are linked, by Z.Pk, rd ∘ Z.Fk and the cut of the last byte (card_key, cutL_fib), at Z.hm. -/
def linked_real [Fintype R.sys.Salt] [Fintype R.sys.Hash] [Nonempty R.sys.Hash] {F : Fmt R.sys} {is : F.Is} (X : World is Z.par)
    (rd : Wd 48 ≃ (Fin 3 → L)) (hrd : Z.rd = rd) (acc : X.U ↪ Acc) (blocks : X.Ω1 → Acc → Fin 3 ↪ L) (unif : Unif X.μ1 blocks)
    (ys : ∀ ω u, X.ys ω u = z47 (rd.symm (blocks ω (acc u)))) : X.Linked Acc Z.Pk (fun z => rd (Z.Fk z)) (cutL rd) Z.hm :=
  ⟨id, rd, id, fun _ _ => hrd ▸ rfl, fun _ => rfl, acc, blocks, unif, fun ω u => congrArg rd (ys ω u)⟩
end LoggedLedger
