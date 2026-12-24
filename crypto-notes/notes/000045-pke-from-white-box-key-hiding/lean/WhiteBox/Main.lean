import WhiteBox.Ideal
import WhiteBox.Lattice
import WhiteBox.Leakage
import WhiteBox.Protocols
import WhiteBox.Sanity.Breakable
import WhiteBox.Sanity.Cipher
import WhiteBox.Sanity.Circuits
import WhiteBox.Sanity.Hardness
import WhiteBox.Sanity.Lattice
import WhiteBox.Sanity.Machines
import WhiteBox.Sanity.Obfuscation
import WhiteBox.Sanity.Secure
import WhiteBox.Separation
import WhiteBox.Universal

/-!
# White-box key hiding under leakage implies public-key encryption

The claims are in `Statements`. Each is proved by the theorem of the same name in lower case, so that
`key_hiding_gives_public_keys` proves `KeyHidingGivesPublicKeys`. Each of these files tells the idea of one section of the
paper and puts its theorems together, from steps that are in the folder of the same name.

* `Protocols`: key agreement, oblivious transfer and encryption (Sections 2 and 5). Start here.
* `Universal`: random linear layers make the addresses uniform (Section 4.3).
* `Leakage`: what the leakage does (Section 6).
* `Ideal`: ideal programs hide the key (Section 7).
* `Separation`: obfuscation gives no black-box proof (Section 8).
* `Lattice`: a compiler from LWE (Section 9).

`Cipher` has the basic facts about table ciphers, `Background` the textbook lemmas, and `Sanity` the tests of the
definitions.
-/
