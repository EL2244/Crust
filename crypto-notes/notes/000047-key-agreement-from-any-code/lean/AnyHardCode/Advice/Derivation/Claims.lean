import AnyHardCode.Advice.Derivation.Claims.Cases
import AnyHardCode.Advice.Derivation.Claims.Commutators

/-! # Claims about cosets of permutations

The line `claim x E` says that the coset `E` contains a symmetry of the object `x`. The parties find generators and draw masks
by themselves, so whoever uses a rule names only sets, and proves only inclusions.

* `Claim.identity`, `widen`, `invert`, `multiply` and `divide` say that the symmetries form a group.
* `Claim.cases` splits a coset into the cosets of a smaller group.
* `Claim.commutator` passes to a smaller group without a distinction of cases. -/
