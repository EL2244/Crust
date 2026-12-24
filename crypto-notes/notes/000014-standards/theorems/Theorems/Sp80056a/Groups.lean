import Theorems.Rfc3526
import Theorems.Rfc7919
import Theorems.Sp80056a.FFC

/-! Appendix D: the approved safe-prime groups are valid domain parameters. -/
namespace Standards.Sp80056a

theorem safePrimes_safe : ∀ r ∈ safePrimes, SafeGroup r.1 2 := by
  open Rfc3526 Rfc7919 in
  simpa [safePrimes, table25, table26] using ⟨MODP2048.safe, MODP3072.safe, MODP4096.safe, MODP6144.safe, MODP8192.safe,
    ffdhe2048.safe, ffdhe3072.safe, ffdhe4096.safe, ffdhe6144.safe, ffdhe8192.safe⟩

/-- The parameters have the form that the RFCs give them. -/
theorem table25_form : ∀ r ∈ table25, r.1.generator = 2 := by decide
theorem table26_form : ∀ r ∈ table26, r.1.g = 2 ∧ r.1.q.toNat = (r.1.p.toNat - 1) / 2 := by decide +kernel

/-- The least `N` of 5.6.1.1.1, a greatest length of private keys, beside the least length of short exponents in
RFC 7919. -/
theorem table26_lengths :
    table26.map (fun r => (2 * r.2, r.1.least)) = [(224, 225), (256, 275), (304, 325), (352, 375), (400, 400)] := rfl

/-- Each group has the strength of its row. -/
theorem strength_safe : ∀ r ∈ safePrimes, ∃ h, (FFC.safe r.1 h).strength = some r.2 := by decide +kernel

namespace FFC
variable {D : FFC}

theorem safeStrength_eq_some {s} (h : D.safeStrength = some s) :
    D.q = (D.p - 1) / 2 ∧ D.g = 2 ∧ (D.p, s) ∈ safePrimes := by
  obtain ⟨h, e⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
  simp [h, e]

/-- 5.5.2, method 1a. -/
theorem valid_of_approved (h : D.safeStrength.isSome) : D.Valid := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨q, g, m⟩ := safeStrength_eq_some e
  have S := safePrimes_safe _ m
  have : ∀ r ∈ safePrimes, 7 ≤ r.1 := by decide +kernel
  have := this _ m
  have : GF.OddPrime D.p := ⟨S.prime, by omega⟩
  refine { prime := q ▸ S.half, two_lt := by omega, order := ?_ }
  rw [q, g, ← S.order, ← GF.equivZMod.toMulEquiv.orderOf_eq]
  exact congrArg _ (GF.toZMod_ofNat 2)

/-- 5.6.2.3.2 is the check of RFC 7919, 5.1. -/
theorem partialValidation_isSome (y h) : (D.partialValidation y h).isSome = Rfc7919.validate D.p y := by
  by_cases e : 2 ≤ y ∧ y ≤ D.p - 2 <;> simp [partialValidation, Rfc7919.validate, guard, e] <;> omega

end FFC
end Standards.Sp80056a
