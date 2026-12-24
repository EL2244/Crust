import DeterminantPCP.Class.Converse
import DeterminantPCP.Class.Repetition
import DeterminantPCP.Construction
import DeterminantPCP.Minors.RankOne

/-!
# The PCP theorem

Theorem 8.2 is `algebraicPCP`, in `Construction.lean`. Its table is the string of Theorem 1.1, and a verifier that checks a
constant number of random constraints gives the PCP theorem.
-/

namespace DeterminantPCP

theorem gapTheorem : GapTheorem := gapTheorem_of_algebraicPCP algebraicPCP

theorem pcpTheorem : PCPTheorem := Set.Subset.antisymm (NP_subset_PCP gapTheorem) PCP_subset_NP

end DeterminantPCP
