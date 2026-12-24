import FeistelBeyondBirthday.Overview
import FeistelBeyondBirthday.Balanced
import FeistelBeyondBirthday.Contracting.ThreeNetworks
import FeistelBeyondBirthday.Limit
import FeistelBeyondBirthday.KeySearch
import FeistelBeyondBirthday.Grid
import FeistelBeyondBirthday.Sanity

/-! # All the results

Each statement of Statements.lean is proved by the theorem of the same name in lower case.

| Theorems | File |
|-|-|
| `balanced_security`, `balanced_independence` | Balanced |
| `rounds_for_independence` | this one |
| `security_by_peeling` | Overview |
| `most_keys_are_good` | Outer |
| `key_search_succeeds` | KeySearch |
| `contracting_security`, `almost_the_whole_codebook` | Contracting |
| `three_networks` | Contracting/ThreeNetworks |
| `limit_on_independence` | Limit | -/

noncomputable section
namespace FeistelBeyondBirthday
open Filter

/-- The number of rounds for exact independence is of order `1 / ε`. -/
theorem rounds_for_independence : RoundsForIndependence := fun _ hε hε1 =>
  ((enough_rounds hε hε1).and (too_few_rounds hε hε1)).mono fun _ h r => ⟨h.1 r, h.2 r⟩

end FeistelBeyondBirthday
