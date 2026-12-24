import LinearLength.Attacks.AllOnes
import LinearLength.Attacks.AssumptionFalse
import LinearLength.Attacks.Independence
import LinearLength.Attacks.Plane
import LinearLength.Attacks.SchemeBroken
import LinearLength.Encryption
import LinearLength.LinearExpanders
import LinearLength.Sanity
import LinearLength.Sanity.LinearExpanders

/-!
# Encryption from linearly many noisy three-term equations

Importing this file gives the proofs of everything in `Statements.lean` and `Statements/Sections.lean`. The files follow
the paper.

* **Section 3.** Noisy equations whose coefficients are all `1` are recognized by a rank computation, if the
  hypergraph has suitable multipliers and the field is large (`RankTest`). There are explicit sparse hypergraphs of this
  kind (`Blocks`).
* **Section 4.** Each block gives six triples to the key and nine to the ciphertext (`Hexagon`, `Lists`). The secret key
  turns the coefficients of the ciphertext into ones (`Scheme/Decryption`), while the assumption makes them look random
  without it (`Scheme/Security`). `Encryption` puts the main theorem together, and `LinearExpanders` does so again with
  advice.
* **Section 5.** `Attacks/` has what can be done without the key.
-/
