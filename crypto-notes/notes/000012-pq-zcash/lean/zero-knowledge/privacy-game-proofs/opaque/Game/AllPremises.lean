import Game.GameFacts
import Game.RecursiveServed
import Game.LiteralRuns
import Game.LoggedServed
import Game.LoggedRuns
/-! All premises met at once, and the axioms of the main theorems -/
namespace PrivacyGame
open PrunedLedger Hide
/-- full size (tree depth 29): groups of 4, vmax, 4095 slots, E = 4096, lag 511, 16,383 gaps, heights below 2^32 -/
def fullSize : Params := ⟨4, 21 * 10 ^ 14, 4095, 4096, 511, 2 ^ 16, 16383, 29, 32⟩
theorem fullSize_ok : fullSize.Ok ∧ fullSize.L + 1 < 2 ^ fullSize.d' := ⟨by constructor <;> decide, by decide⟩
theorem recursive_instance : ∃ l₀, ∀ l, l₀ ⊆ l → advantage ToySizeRuns.P.E ToySizeRuns.P.M (Recursive.scheme ToySizeRuns.P ToySizeRuns.S Recursive.Run.R)
    (Recursive.Xs ToySizeRuns.P [0, 1, 2]) (2 ^ 256) l Recursive.Run.short.adv ≤ 1 / 2 ^ 220 :=
  (Recursive.plain (Z := fun _ => 100000) ToySizeRuns.P_ok ToySizeRuns.S_ok (by decide) (by decide) _ rfl rfl (fun s t => (Recursive.Run.premises _ s t).1)
    fun s t => (Recursive.Run.premises _ s t).2).imp fun _ g l h => (g l h).trans (by norm_num)
end PrivacyGame
open PrivacyGame
#print axioms refused_iff
#print axioms after_fair
#print axioms late_matching
#print axioms Recursive.passes
#print axioms Recursive.plain
#print axioms Recursive.ageless
#print axioms Recursive.counters
#print axioms Recursive.served
#print axioms Recursive.lit_eq
#print axioms Recursive.lit_plain
#print axioms Recursive.lit_passes
#print axioms Logged.passes
#print axioms Logged.passes_plain
#print axioms Logged.passes_own
#print axioms Logged.served
#print axioms fullSize_ok
#print axioms recursive_instance
