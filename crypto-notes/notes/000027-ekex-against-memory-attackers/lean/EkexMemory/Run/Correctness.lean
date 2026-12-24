import EkexMemory.Run.Numbers
import EKEX.Sessions.Correctness

/-! # Correctness of eKEX-402 -/

namespace EkexMemory
open EKEX

/-- Both parties abort with probability below 2⁻⁶⁴, and their outputs differ with probability below 2⁻²¹⁹. -/
theorem eKEX402_correct (I : Implementation eKEX402.protocol) (admissible : I.Admissible) :
    (I.randomSession.pr fun R => R.aliceKey = none ∧ R.bobKey = none) < 1 / 2 ^ 64 ∧
      (I.randomSession.pr fun R => R.aliceKey ≠ R.bobKey) < 1 / 2 ^ 219 :=
  have few : eKEX402.runs ≤ 696 := by decide
  ⟨(I.pr_abort few admissible eKEX402_failure).trans_le (by norm_num), I.pr_inconsistent few⟩

end EkexMemory
