# Bridges

The proofs in `pke-from-three-xors` use their own working definitions. This project proves that those definitions agree with the ones in the shared library, so that the results can be stated in the library's terms and used that way by other papers. It adds nothing to what has to be trusted, and it is checked together with the papers that import it.

Probabilities, circuits and polynomial time are the same notions on both sides. One-wayness of Goldreich's function in the library's sense gives the working assumption, and the working conclusions give `CCAEncryptionExists` and `ObfuscationExists`.
