import BranchingTimeSpace.Language
import BranchingTimeSpace.InP
import BranchingTimeSpace.Limits
import BranchingTimeSpace.Examples
import BranchingTimeSpace.Machines

/-!
# Everything together

Each statement `Foo` of `Statements` is proved as `foo`. Only `hardLanguage` is left: it joins the lower bound to the
algorithm.
-/

namespace BranchingTimeSpace

theorem hardLanguage : HardLanguage := hardLanguage_of_prodInP prodInP

end BranchingTimeSpace
