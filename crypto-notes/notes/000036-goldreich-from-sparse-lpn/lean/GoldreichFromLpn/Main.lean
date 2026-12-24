import GoldreichFromLpn.Checks.Examples
import GoldreichFromLpn.Idea
import GoldreichFromLpn.Learning
import GoldreichFromLpn.LocalGenerators
import GoldreichFromLpn.Size

/-!
# Goldreich's generator from sparse LPN

The statements are in `Statements`. Each is proved by the theorem of the same name, in lower case.

| File | Section of the paper | What it proves |
|-|-|-|
| `Idea` | 1 and 2 | why the noise is in the way, and the example with four bits |
| `Predicate` | 4 | a vote among trees tolerates `r` errors (Proposition 4.2) |
| `Reduction` | 5 | every such function turns noisy equations into correct outputs (Theorem 3.2) |
| `Pseudorandomness` | 6 | so the generator is pseudorandom (Theorem 3.3 and Corollary 3.4(a)) |
| `LocalGenerators` | 6 | negligible advantage and any polynomial stretch (Corollary 3.4(b)) |
| `Learning` | 6 | circuits of depth 3 are hard to learn (Corollary 3.5) |
| `Size` | 3.3 | how many bits the predicate reads (Table 1) |
| `Checks/` | | the checks on the definitions |

`Search` proves the two statements that rest on note 000035. This file does not import it.
-/
