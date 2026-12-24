import LowDegreeSharing.LowerBound
import LowDegreeSharing.Disclosure
import LowDegreeSharing.Coins
import LowDegreeSharing.Tightness
import LowDegreeSharing.Tightness.TwoServers
import LowDegreeSharing.Examples
import LowDegreeSharing.Sanity

/-!
# Low-degree dealers need exponential shares

`Definitions` and `Statements` say what is proved. Each statement is proved by the theorem of the same name, in lower case.

* `LowerBound`: the main theorem and its consequences. The idea is in the folder of that name: a rough copy of the
  dealer is enough (`RoughCopy`), an affine map of a short seed gives one (`Sampling`), it keeps the degree (`Expansion`),
  and there are few such copies (`Groups`, `Count`).
* `Disclosure` and `Coins`: the same idea, in Sections 5 and 6.
* `Tightness` and `Tightness/TwoServers`: the schemes and protocols that meet the bounds for degrees 1 and 2, and a
  linear scheme for every access structure.
* `Degree`: polynomials have low functional degree.
* `Examples`: the sum of products, the random sign, and index functions.
* `Sanity`: schemes and maps that meet or fail the definitions.
-/
