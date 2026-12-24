import Theorems.Rfc9380.Homomorphism
import Theorems.Rfc9380.Suites

/-! Sections 3, 6.6 and 8.9: the inputs that the suites accept, and examples that meet the hypotheses. -/
namespace Standards.Rfc9380
open Rfc7748
set_option exponentiation.threshold 521

section
variable {p m : ℕ} [NeZero p] {F Point : Type} [Basis F p m]

/-- 3: on messages of fewer than `2^60` bytes, the suite refuses just the long tags. -/
def Suite.Total (S : Suite F Point) : Prop :=
  ∀ DST msg, msg.length < 2 ^ 60 → ((S.encode DST msg).isSome ↔ DST.length ≤ 255)

private theorem isSome_eq (S : Suite F Point) (DST msg : Bytes) :
    ∃ n ≤ 2 * m * S.L, (S.encode DST msg).isSome = (S.expand_message msg DST n).isSome :=
  ⟨_, by split <;> gcongr; omega, isSome_encode S DST msg⟩

theorem Suite.Xmd.total {S : Suite F Point} {H : Hash} (h : S.Xmd H)
    (c : 2 * m * S.L ≤ min (255 * H.L) 65535 ∧ H.B + 2 ^ 60 + 259 ≤ H.max) : S.Total := fun DST msg _ => by
  obtain ⟨n, hn, e⟩ := isSome_eq S DST msg
  rw [e, h.2.1]
  refine ⟨fun s => by_contra fun n => ?_, fun l => by rw [xmd_eq ⟨by omega, by omega, l, by omega⟩]; rfl⟩
  simp [xmd_eq_none (show ¬Accepted H msg DST _ from fun a => n a.2.2.1)] at s

theorem Suite.Xof.total {S : Suite F Point} {H : XOF} (h : S.Xof H) (c : 2 * m * S.L ≤ 65535) : S.Total :=
  fun DST msg _ => by
    obtain ⟨n, hn, e⟩ := isSome_eq S DST msg
    rw [e, h.2, xof_eq]
    split_ifs <;> simp <;> omega

end

theorem total :
    (∀ S ∈ [P256_XMD_SHA256_SSWU_RO, P256_XMD_SHA256_SSWU_NU], S.Total) ∧
    (∀ S ∈ [P384_XMD_SHA384_SSWU_RO, P384_XMD_SHA384_SSWU_NU], S.Total) ∧
    (∀ S ∈ [P521_XMD_SHA512_SSWU_RO, P521_XMD_SHA512_SSWU_NU], S.Total) ∧
    (∀ S ∈ [curve25519_XMD_SHA512_ELL2_RO, curve25519_XMD_SHA512_ELL2_NU], S.Total) ∧
    (∀ S ∈ [edwards25519_XMD_SHA512_ELL2_RO, edwards25519_XMD_SHA512_ELL2_NU], S.Total) ∧
    (∀ S ∈ [curve448_XOF_SHAKE256_ELL2_RO, curve448_XOF_SHAKE256_ELL2_NU], S.Total) ∧
    (∀ S ∈ [edwards448_XOF_SHAKE256_ELL2_RO, edwards448_XOF_SHAKE256_ELL2_NU], S.Total) ∧
    (∀ S ∈ [secp256k1_XMD_SHA256_SSWU_RO, secp256k1_XMD_SHA256_SSWU_NU], S.Total) ∧
    (∀ S ∈ [BLS12381G1_XMD_SHA256_SSWU_RO, BLS12381G1_XMD_SHA256_SSWU_NU], S.Total) ∧
    (∀ S ∈ [BLS12381G2_XMD_SHA256_SSWU_RO, BLS12381G2_XMD_SHA256_SSWU_NU], S.Total) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := lengths
  refine ⟨fun S h => (h₁ S h).total ?_, fun S h => (h₂ S h).total ?_, fun S h => (h₃ S h).total ?_,
    fun S h => (h₄ S h).total ?_, fun S h => (h₅ S h).total ?_, fun S h => (h₆ S h).total ?_,
    fun S h => (h₇ S h).total ?_, fun S h => (h₈ S h).total ?_, fun S h => (h₉ S h).total ?_,
    fun S h => (h₁₀ S h).total ?_⟩ <;> obtain rfl | rfl := List.mem_pair.1 h <;> decide +kernel

/-- 8.9: the values of step 2 for the groups of section 8, where `k` is 128, 192, 256, 128, 224, 128 and 128. -/
theorem securityLevel_examples : [Sp800186.P256.n, Sp800186.P384.n, Sp800186.P521.n, curve25519.order, curve448.order,
    Sp800186.secp256k1.n, BLS12381.r].map securityLevel = [128, 192, 261, 127, 223, 128, 128] := by decide +kernel

section
variable {p m : ℕ} [NeZero p] [GF.OddPrime p] {F : Type} [Field F] [DecidableEq F] [Basis F p m] [lawful : Basis.Lawful F]

omit [DecidableEq F] in
include lawful in
/-- 6.6: the condition under which the points form a group. -/
theorem nonsingular_iff {A B : F} : Nonsingular A B ↔ Weierstrass.Smooth ⟨A, B⟩ := 
  ⟨fun h => ⟨two_ne_zero, h⟩, (·.disc)⟩

/-- 6.6.3: one evaluation of `iso_map` gives the sum in step 4 of `hash_to_curve`. -/
theorem sswu_AB0_add {E' E : Weierstrass F} [E'.Smooth] [E.Smooth] {k : IsogenyMap F} {Z : F} {sqrt : F → F}
    (h : k.IsHomomorphism E' E) (c : SSWU E'.a E'.b Z) (s : IsSqrt sqrt) (u0 u1 : F) :
    let f := map_to_curve_simple_swu_AB0 sqrt E'.a E'.b Z k.iso_map
    let f' (u : F) := some (map_to_curve_simple_swu sqrt E'.a E'.b Z u)
    E.add (f u0) (f u1) = (E'.add (f' u0) (f' u1)).bind k.iso_map := by
  obtain ⟨φ, e⟩ := h
  have := congrArg (·.1) (φ.map_add ⟨_, sswu_onCurve c s u0⟩ ⟨_, sswu_onCurve c s u1⟩)
  simp only [Weierstrass.Point.val_add, e] at this
  exact this.symm

end

/-- 6.6.1, H.1: on secp256k1 the first candidate meets the criteria. -/
theorem witness_svdw : IsFirst (SvdW (0 : secp256k1.F) 7) 1 1 :=
  ⟨0, nofun, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, .inl (by simp)⟩

/-- F.2.1.3, G.2.5, G.2.6, I.3: the hypotheses that no suite meets. -/
theorem witness_fields : (q (GF 13) % 8 = 5 ∧ SSWU (1 : GF 13) 1 6 ∧ Elligator2 (3 : GF 13) 2 2) ∧
    (q (GF 11) % 4 = 3 ∧ Elligator2 (1 : GF 11) 2 (-1)) ∧ q (GF 41) % 16 = 9 ∧ IsSqrt (sqrt_ts_ct (3 : GF 41) ·) :=
  ⟨⟨rfl, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩, ⟨rfl, by decide +kernel, by decide +kernel⟩, rfl,
    by unfold IsSqrt; decide +kernel⟩

/-- 6.6.3: the mapping of 8.8.1 can give the identity. -/
theorem BLS12381G1.f_eq_none : BLS12381G1_XMD_SHA256_SSWU_RO.f
    0xa2605e5991fcf3e63728a7a1468d79bacaa5f23f3816aadcd38efdd330c6d4f5bbf450f92156e0e23e16e3252bcd042 = none := by
  decide +kernel

end Standards.Rfc9380
