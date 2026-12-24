import PlantedClique.Main
import PlantedClique.Examples.Cliques
import PlantedClique.Examples.Counting
import PlantedClique.Examples.Protocols
import PlantedClique.Examples.Sums
import PlantedClique.Examples.TensorPca

/-!
# Key Agreement from Planted Clique

The signed count of a small pattern in random matrices is much cheaper to bias than to compute. Bob writes a sign into
such a count. An exchange of noisy matrices of shrinking size lets Alice read it without counting, whereas an
eavesdropper who reads it could count, and hence find cliques. A larger pattern costs the parties more messages, but it
costs the eavesdropper a larger exponent.

The results are stated in `PlantedClique/Statements.lean` and put together in `PlantedClique/Main.lean`.
-/
