import Theorems.Sec1.Asn1
import Theorems.Sec1.Conversions

/-! C.1, C.2 and C.5: what the values of the types mean. -/
namespace Standards.Sec1.ASN1
open Polynomial Sp800186
variable {K : Fq}

theorem two_pow_add {m : ℕ} (k : ℕ) (x : BitVec m) (h : x.toNat < 2 ^ k) (hk : k < m) :
    2 ^ k + x = .ofNat m (2 ^ k ^^^ x.toNat) ∧ (2 ^ k + x).toNat < 2 ^ (k + 1) := by
  have lt := Nat.pow_le_pow_right two_pos (show k + 1 ≤ m by omega)
  have : (2 ^ k + x).toNat = 2 ^ k + x.toNat := by
    have : ((2 : BitVec m) ^ k).toNat = 2 ^ k := by
      rw [show (2 : BitVec m) ^ k = ((2 ^ k : ℕ) : BitVec m) by
        clear * -; induction k <;> simp_all [BitVec.pow_succ, pow_succ, BitVec.ofNat_mul]]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
  refine ⟨BitVec.eq_of_toNat_eq ?_, by omega⟩
  have e : 2 ^ k ^^^ x.toNat = 2 ^ k + x.toNat := Nat.eq_of_testBit_eq fun i => by
    rcases lt_trichotomy i k with c | rfl | c
    · simp [Nat.testBit_two_pow_add_gt c, Nat.testBit_two_pow_of_ne c.ne']
    · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
    · have := Nat.pow_le_pow_right two_pos (show k + 1 ≤ i by omega)
      simp [Nat.testBit_two_pow_of_ne c.ne, Nat.testBit_lt_two_pow (show 2 ^ k + x.toNat < 2 ^ i by omega),
        Nat.testBit_lt_two_pow (show x.toNat < 2 ^ i by omega)]
  rw [this, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- C.1: the parameter is the size of a prime field. -/
theorem FieldID.field_prime {F : FieldID} {p : ℕ} [h : NeZero p] : F.field = some (.prime p) ↔ F = .prime p := by
  constructor
  · fun_cases field F <;> rintro ⟨⟩; rfl
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.out
    rintro rfl; rfl

/-- C.1: the parameters are the degrees of the terms of the reduction polynomial. -/
theorem FieldID.field_binary {F : FieldID} {m r odd} (e : F.field = some (.binary m r odd)) :
    (∃ k : ℕ, F = .characteristicTwo m (.tp k) ∧ modulus r = X ^ m + X ^ k + 1) ∨
      ∃ k1 k2 k3 : ℕ, F = .characteristicTwo m (.pp k1 k2 k3) ∧ modulus r = X ^ m + X ^ k3 + X ^ k2 + X ^ k1 + 1 := by
  have one {k : ℕ} (h : 0 < k) : (1 : BitVec m).toNat = 1 ∧ 1 < 2 ^ k :=
    ⟨BitVec.toNat_one (by omega), Nat.one_lt_two_pow h.ne'⟩
  revert e
  fun_cases field F <;> rintro ⟨⟩
  · rename_i h
    obtain ⟨a, b⟩ := one h.2.1
    exact .inl ⟨_, rfl, by rw [(two_pow_add _ 1 (a ▸ b) h.2.2).1, a, modulus_trinomial h.2.2]⟩
  · rename_i k1 k2 k3 h
    obtain ⟨-, h0, h1, h2, h3⟩ := h
    obtain ⟨a, b⟩ := one h0
    have c₁ := two_pow_add k1 (1 : BitVec m) (a ▸ b) (by omega)
    have c₂ := two_pow_add k2 _ (c₁.2.trans_le (Nat.pow_le_pow_right two_pos h1)) (by omega)
    have c₃ := two_pow_add k3 _ (c₂.2.trans_le (Nat.pow_le_pow_right two_pos h2)) h3
    refine .inr ⟨_, _, _, rfl, .trans (congrArg modulus ?_) (modulus_pentanomial ⟨h1, h2, h3⟩)⟩
    rw [BitVec.add_assoc, BitVec.add_assoc, c₃.1, c₂.1, c₁.1, a]
    simp only [BitVec.ofNat_xor, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.xor_assoc]

theorem FieldID.field_recommended : (characteristicTwo 163 (.pp 3 6 7)).field = some F163 ∧
    (characteristicTwo 233 (.tp 74)).field = some F233 ∧ (characteristicTwo 283 (.pp 5 7 12)).field = some F283 ∧
    (characteristicTwo 409 (.tp 87)).field = some F409 ∧ (characteristicTwo 571 (.pp 2 5 10)).field = some F571 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem FieldElement.element_eq_some_iff {M : Bytes} {a : K} : element K M = some a ↔ FieldElement a = M := by
  unfold element FieldElement
  split_ifs with h
  · rw [octetsToElement_eq_some_iff, ← Vector.toList_inj, Vector.toList_cast, toList_first, List.take_length]
  · exact ⟨nofun, fun e => absurd (by simp [← e]) h⟩

/-- C.2: the parameters are read back from the components that represent them. -/
theorem SpecifiedECDomain.domain_eq [K.Valid] (T : Domain K) (hG : T.OnCurve (some T.G)) {F : FieldID} (hF : F.field = some K)
    (version seed compress hash h) : domain ⟨version, F, ⟨FieldElement T.a, FieldElement T.b, seed⟩,
      ECPoint compress (some T.G), T.n, some T.h, hash, h⟩ = some ⟨K, T⟩ := by
  obtain @⟨⟨a, b⟩, G, _ | n, h, nz⟩ := T
  · exact absurd rfl nz.out
  simp only [domain, hF, Option.bind_eq_bind, Option.bind_some, FieldElement.element_eq_some_iff.2 rfl, ECPoint,
    octetsToPoint_pointToOctets _ _ hG]
  rfl

/-- C.2: what is read has a base point on the curve. -/
theorem SpecifiedECDomain.domain_onCurve {D : SpecifiedECDomain} {T : Domain K} [K.Valid] (e : D.domain = some ⟨K, T⟩) :
    T.OnCurve (some T.G) ∧ D.order = T.n ∧ D.cofactor.elim (T.h = Sec1.cofactor K.q T.n) (· = T.h) := by
  simp only [domain, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨K, -, a, -, b, -, G, hG, e⟩ := e
  split at e
  · split at e
    · cases e
      rename_i hn _ _ hh
      refine ⟨octetsToPoint_onCurve _ (Option.join_eq_some_iff.1 hG), hn, ?_⟩
      cases c : D.cofactor <;> rw [c] at hh
      exacts [(Int.ofNat.inj hh).symm, hh]
    · cases e
  · cases e

theorem ECDSA_Signature.bitString_eq (S : ECDSA_Signature) : S.bitString = (X690.encode S).map bitsOfBytesMsb := by
  unfold bitString; cases X690.encode S <;> simp [octetsToBits_eq]

end Standards.Sec1.ASN1
