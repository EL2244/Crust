import Mathlib
import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.PolyTime.Machine.Turing

/-! A test of the definition: `PolyTime` is the polynomial time of Mathlib, which is defined by stack machines. Both
sides read and write the same codes. The comparison does not cover exact time or space. -/

noncomputable section

namespace Complexity

open Turing

theorem polyTime_iff_tm2 {α β : Type} [Coded α] [Coded β] {f : α → β} :
    PolyTime f ↔ Nonempty (TM2ComputableInPolyTime encode encode f) := by
  constructor
  · intro h
    have strings : PTime (fun a : α => enc (encode a)) fun a => encode (f a) :=
      (h.ptime.pull id (PTime.of_encode (f := fun a : α => a) PTree.self)).encode
    obtain ⟨A, time, bd, runs⟩ := PTree.tm2PolyOn (inp := fun a : α => encode a) strings
    obtain ⟨p, le⟩ := polyBd_iff_polynomial.1 bd
    exact ⟨⟨A, p, fun a => outputsInTime_mono (runs a).some (le _)⟩⟩
  · rintro ⟨A⟩
    have strings := TM2PolyOn.ptree (x := fun a : α => encode a) (y := fun a => encode (f a))
      ⟨A.toTM2ComputableAux, _, polyBd_eval A.time, fun a => ⟨A.outputsFun a⟩⟩
    exact (PTime.of_encode (f := f) (strings.pull id (PTime.self (α := α)).encode)).polyTime

end Complexity
