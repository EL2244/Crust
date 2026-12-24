import ThreeXors.Definitions.QuasiPolynomial

/-! # The conclusion: public-key encryption

Circuits, formulas, probabilities, polynomial time and security against chosen-ciphertext attacks are defined in the
project for the companion paper, "Public-Key Encryption from Three XORs and an AND Gate". Its `Encryption a b` is PKE(β)
for β = a/b: some polynomial-time scheme for one-bit messages resists adaptive chosen-ciphertext attacks of size
Z = 2^((log t)^β) for all large t, and all but a fraction 1/Z of its keys always decrypt correctly.

Throughout, adversaries are classical non-uniform circuits, exponents are fractions, and logarithms are rounded down. -/

namespace BlockCiphers
open ThreeXors

/-- PKE(β) holds for every β. The scheme may depend on β. -/
def PKEForEveryBeta : Prop := ∀ a b, 0 < b → Encryption a b

end BlockCiphers
