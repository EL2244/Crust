import Standards.Rfc3526
import VerifiedGarbage.Spec.Ffdh.VettedGroups

/-! RFC 3526. Theirs has the primes of sections 3 to 7, and a function that recognizes the groups. -/
namespace Agree.Rfc3526
open Standards.Rfc3526 VG.Spec

theorem primes : Ffdh.modp2048Prime = MODP2048.prime.toNat ∧ Ffdh.modp3072Prime = MODP3072.prime.toNat ∧
    Ffdh.modp4096Prime = MODP4096.prime.toNat ∧ Ffdh.modp6144Prime = MODP6144.prime.toNat ∧
    Ffdh.modp8192Prime = MODP8192.prime.toNat := by decide +kernel

/-- All six groups. Theirs recognizes each prime with its generator, but for the group of section 2. -/
theorem recognized : ∀ r ∈ estimates,
    (Ffdh.vettedExponentBits ⟨r.1.prime.toNat, r.1.generator, none⟩).isSome = (r.1.id != MODP1536.id) := by
  decide +kernel

/-- All six groups pass their checks on parameters. -/
theorem parametersValid : ∀ r ∈ estimates, Ffdh.parametersValid ⟨r.1.prime.toNat, r.1.generator, none⟩ := by
  decide +kernel

/-- 8: their lengths of exponents lie between the two estimates. -/
theorem exponents : ∀ r ∈ estimates, ∀ N ∈ Ffdh.vettedExponentBits ⟨r.1.prime.toNat, r.1.generator, none⟩,
    r.2.1.exponent < N ∧ N < r.2.2.exponent := by decide +kernel

end Agree.Rfc3526
