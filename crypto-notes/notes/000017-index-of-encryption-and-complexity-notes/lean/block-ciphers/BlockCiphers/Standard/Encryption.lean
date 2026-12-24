import Mathlib
import Shared.Cryptography.Definitions.Encryption

/-! # Encryption with quasi-polynomial security -/

namespace BlockCiphers.Standard
open Cryptography

/-- **PKE(β).** Some polynomial-time public-key scheme for one-bit messages has the following properties for all large values t of
the security parameter, where Z = 2^((log t)^β). All keys but a fraction 1/Z always decrypt correctly, and circuits of size Z have
advantage at most 1/Z in an adaptive chosen-ciphertext attack. For β > 1 the size Z is above every polynomial. -/
def PKE (β : ℝ) : Prop := CCAEncryptionExists (AtSize fun t => ⌈(2 : ℝ) ^ Real.logb 2 t ^ β⌉₊)

end BlockCiphers.Standard
