import Shared.Cryptography.OneWay.Stretch
import Shared.Cryptography.Pseudorandom.Generators

/-!
# Pseudorandom generators from any one-way function

The proof is in four steps: `NextBits` lists more unpredictable bits than it uses coins, `Staircase` extracts them,
`Construction` chooses the numbers, and `Stretch` bounds the running time.
-/

noncomputable section
namespace Cryptography
open Complexity

/-- **Håstad, Impagliazzo, Levin and Luby,** against circuits of polynomial or of subexponential size. -/
theorem OneWayFunctionExists.generatorExists {L : Level} [L.IsStandard] (h : OneWayFunctionExists L) : GeneratorExists L :=
  let ⟨_, _, _, length, longer, fast, secure⟩ := h.exists_stretch
  .of_stretch (polyTime_iff_ptime.2 length) fast secure (.of_forall fun n => (Nat.lt_succ_self _).trans_eq (longer n).symm)

end Cryptography
