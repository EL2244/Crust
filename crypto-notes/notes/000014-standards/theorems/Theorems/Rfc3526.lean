import Theorems.Rfc3526.Constants
import Theorems.Rfc3526.SafePrime
import Theorems.Rfc3526.MODP1536
import Theorems.Rfc3526.MODP2048
import Theorems.Rfc3526.MODP3072
import Theorems.Rfc3526.MODP4096
import Theorems.Rfc3526.MODP6144
import Theorems.Rfc3526.MODP8192

/-! Each prime is the value of its formula in π. It is a safe prime, and 2 generates the subgroup of order (p - 1) / 2. -/
namespace Standards.Rfc3526
open Real

/-- 2. -/
theorem MODP1536.formula :
    (MODP1536.prime.toNat : ℤ) = 2 ^ 1536 - 2 ^ 1472 - 1 + 2 ^ 64 * (⌊2 ^ 1406 * π⌋ + 741804) := by
  rw [Constants.floor_pi 1406]; decide +kernel
theorem MODP1536.safe : SafeGroup MODP1536.prime.toNat MODP1536.generator :=
  safeGroup_two q_prime (by decide +kernel)

/-- 3. -/
theorem MODP2048.formula :
    (MODP2048.prime.toNat : ℤ) = 2 ^ 2048 - 2 ^ 1984 - 1 + 2 ^ 64 * (⌊2 ^ 1918 * π⌋ + 124476) := by
  rw [Constants.floor_pi 1918]; decide +kernel
theorem MODP2048.safe : SafeGroup MODP2048.prime.toNat MODP2048.generator :=
  safeGroup_two q_prime (by decide +kernel)

/-- 4. -/
theorem MODP3072.formula :
    (MODP3072.prime.toNat : ℤ) = 2 ^ 3072 - 2 ^ 3008 - 1 + 2 ^ 64 * (⌊2 ^ 2942 * π⌋ + 1690314) := by
  rw [Constants.floor_pi 2942]; decide +kernel
theorem MODP3072.safe : SafeGroup MODP3072.prime.toNat MODP3072.generator :=
  safeGroup_two q_prime (by decide +kernel)

/-- 5. -/
theorem MODP4096.formula :
    (MODP4096.prime.toNat : ℤ) = 2 ^ 4096 - 2 ^ 4032 - 1 + 2 ^ 64 * (⌊2 ^ 3966 * π⌋ + 240904) := by
  rw [Constants.floor_pi 3966]; decide +kernel
theorem MODP4096.safe : SafeGroup MODP4096.prime.toNat MODP4096.generator :=
  safeGroup_two q_prime (by decide +kernel)

/-- 6. -/
theorem MODP6144.formula :
    (MODP6144.prime.toNat : ℤ) = 2 ^ 6144 - 2 ^ 6080 - 1 + 2 ^ 64 * (⌊2 ^ 6014 * π⌋ + 929484) := by
  rw [Constants.floor_pi 6014]; decide +kernel
theorem MODP6144.safe : SafeGroup MODP6144.prime.toNat MODP6144.generator :=
  safeGroup_two q_prime (by decide +kernel)

/-- 7. -/
theorem MODP8192.formula :
    (MODP8192.prime.toNat : ℤ) = 2 ^ 8192 - 2 ^ 8128 - 1 + 2 ^ 64 * (⌊2 ^ 8062 * π⌋ + 4743158) := by
  rw [Constants.floor_pi 8062]; decide +kernel
theorem MODP8192.safe : SafeGroup MODP8192.prime.toNat MODP8192.generator :=
  safeGroup_two q_prime (by decide +kernel)

/-- 8: the sizes of the exponents are twice the strengths. -/
theorem exponent_eq : ∀ r ∈ estimates, r.2.1.exponent = 2 * r.2.1.strength ∧ r.2.2.exponent = 2 * r.2.2.strength := by
  decide

end Standards.Rfc3526
