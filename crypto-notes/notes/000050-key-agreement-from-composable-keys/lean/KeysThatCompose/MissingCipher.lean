import KeysThatCompose.MissingCipher.RandomNames
import KeysThatCompose.MissingCipher.Rounds
import KeysThatCompose.MissingCipher.Substitution

/-!
# The missing cipher

The main theorem does not depend on these files. They show what its hypotheses ask of a cipher.

* `Classical`: the transposition and substitution ciphers obey the law, and are efficient.
* `Substitution`: with `n / 2` plaintexts in place of `161 n`, the substitution cipher would meet the assumption.
* `Rounds`: a cipher whose keys compose is the same as a list of round functions that obey three rules.
* `RandomNames`: in an ideal model, finding the key takes about `√(n!)` known pairs and queries, or more.
-/
