import Standards.Sec1
import Theorems.Basic
import Theorems.Sp800186.Routines

/-! Sections 3.2 to 3.4: keys, Diffie-Hellman and MQV. -/
namespace Standards.Sec1
open Curve.Point
variable {K : Fq} (T : Domain K)

theorem partiallyValidatePublicKey_eq (Q) :
    partiallyValidatePublicKey T Q = Sp800186.partialValidation T.toCurve Q := by
  rcases Q with _ | ⟨x, y⟩
  · rfl
  simp only [partiallyValidatePublicKey, Sp800186.partialValidation]
  cases K.ofNat? x <;> cases K.ofNat? y <;> simp
  split <;> simp [*]

theorem validatePublicKey_eq (Q) : validatePublicKey T Q = Sp800186.fullValidation T Q := by
  rcases Q with _ | ⟨x, y⟩
  · rfl
  simp only [Sp800186.fullValidation, ← partiallyValidatePublicKey_eq]
  simp only [validatePublicKey, partiallyValidatePublicKey]
  rcases (K.ofNat? x).eq_none_or_eq_some with hx | ⟨a, hx⟩
  · simp [hx]
  rcases (K.ofNat? y).eq_none_or_eq_some with hy | ⟨b, hy⟩
  · simp [hx, hy]
  simp only [hx, hy]
  obtain rfl := Fq.ofNat?_eq_some.1 hx
  obtain rfl := Fq.ofNat?_eq_some.1 hy
  have e (a : K) : Sp800186.integerToFieldElement K (Fq.val a) = a := Sp800186.integerToFieldElement_fieldElementToInteger a
  by_cases T.OnCurve (some (a, b)) <;> by_cases T.mul T.n (some (a, b)) = none <;> simp [*]

theorem bar_range (Q) : 2 ^ ceilDiv (clog2 T.n) 2 ≤ bar T Q ∧ bar T Q < 2 ^ (ceilDiv (clog2 T.n) 2 + 1) := by
  have := Nat.mod_lt (elementToInteger Q.1) (Nat.two_pow_pos (ceilDiv (clog2 T.n) 2))
  simp only [bar]; omega

variable [K.Valid] [v : T.Valid]

theorem generateKeyPair_Q (d) : (generateKeyPair T d).Q = (d.val • T.base).1 := (val_nsmul d.val T.base).symm

theorem nsmul_ne_zero (d : Interval T.n) {P : T.Point} (hP : T.n • P = 0) (h : P ≠ 0) : d.val • P ≠ 0 := fun e => by
  have := Fact.mk v.prime
  have := Nat.le_of_dvd d.2.1 (addOrderOf_eq_prime hP h ▸ addOrderOf_dvd_of_nsmul_eq_zero e)
  have := d.2; omega

theorem nsmul_base : T.n • T.base = 0 := (T.nsmul_base_eq_zero_iff _).2 dvd_rfl
theorem mul_base : T.mul T.n T.G = none := (val_nsmul _ T.base).symm.trans (val_eq_none.2 (nsmul_base T))
theorem base_ne_zero : T.base ≠ 0 := mt val_eq_none.2 nofun

theorem generateKeyPair_ne_none (d) : (generateKeyPair T d).Q ≠ none := by
  rw [generateKeyPair_Q, Ne, val_eq_none]; exact nsmul_ne_zero T d (nsmul_base T) (base_ne_zero T)

theorem validatePublicKey_generateKeyPair (d) : validatePublicKey T (generateKeyPair T d).Q.val := by
  have := Fact.mk v.prime
  rw [validatePublicKey_eq, Sp800186.fullValidation_iff]
  exact ⟨d.val • T.base, addOrderOf_eq_prime (by rw [smul_comm, nsmul_base, smul_zero])
    (nsmul_ne_zero T d (nsmul_base T) (base_ne_zero T)), by rw [generateKeyPair_Q]⟩

/-- The valid public keys are those of key pairs, if `n` does not divide the cofactor. -/
theorem validatePublicKey_iff (hn : ¬T.n ∣ T.h) (Q) :
    validatePublicKey T Q ↔ ∃ d, Q = (generateKeyPair T d).Q.val := by
  refine ⟨fun h => ?_, fun ⟨d, e⟩ => e ▸ validatePublicKey_generateKeyPair T d⟩
  rw [validatePublicKey_eq, Sp800186.fullValidation_iff] at h
  obtain ⟨P, o, rfl⟩ := h
  obtain ⟨k, lt, rfl⟩ := T.exists_nsmul_base hn (o ▸ addOrderOf_nsmul_eq_zero P)
  have : k ≠ 0 := by rintro rfl; have := v.two_lt; simp at o; omega
  exact ⟨⟨k, by omega⟩, by rw [generateKeyPair_Q]⟩

theorem DH_eq (d) (P : T.Point) : DH T d P.1 = (d.val • P).1.map (·.1) := by
  rw [val_nsmul, DH]; cases T.mul d.val P.1 <;> rfl

theorem cofactorDH_eq (d) (P : T.Point) : cofactorDH T d P.1 = (d.val • T.h • P).1.map (·.1) := by
  rw [← mul_nsmul, val_nsmul, cofactorDH]; cases T.mul (T.h * d.val) P.1 <;> rfl

/-- Both entities compute the same value, and there is one. -/
theorem DH_comm (dU dV) : DH T dU (generateKeyPair T dV).Q = DH T dV (generateKeyPair T dU).Q ∧
    DH T dU (generateKeyPair T dV).Q ≠ none := by
  simp only [generateKeyPair_Q, DH_eq, smul_comm dU.val, true_and, Ne, Option.map_eq_none_iff, val_eq_none]
  exact nsmul_ne_zero T dV (by rw [smul_comm, nsmul_base, smul_zero]) (nsmul_ne_zero T dU (nsmul_base T) (base_ne_zero T))

theorem cofactorDH_comm (dU dV) :
    cofactorDH T dU (generateKeyPair T dV).Q = cofactorDH T dV (generateKeyPair T dU).Q := by
  simp only [generateKeyPair_Q, cofactorDH_eq, smul_smul]; congr 3; ring

/-- The cofactor primitive refuses exactly the points that the cofactor kills, whatever the private key. -/
theorem cofactorDH_eq_none_iff (d) (P : T.Point) : cofactorDH T d P.1 = none ↔ T.h • P = 0 := by
  rw [cofactorDH_eq, Option.map_eq_none_iff, val_eq_none]
  refine ⟨fun e => by_contra fun n => nsmul_ne_zero T d ?_ n e, fun e => by rw [e, smul_zero]⟩
  rw [← mul_nsmul, ← v.card, card_nsmul_eq_zero']

theorem mod_nsmul (k : ℕ) {P : T.Point} (hP : T.n • P = 0) : ((k : ℤ) mod T.n).val • P = k • P := by
  rw [val_mod, ← Int.natCast_mod, Int.toNat_natCast]
  conv_rhs => rw [← Nat.mod_add_div k T.n, add_nsmul, mul_nsmul, hP, smul_zero, add_zero]

theorem MQV_comm (u₁ u₂ v₁ v₂) :
    MQV T (generateKeyPair T u₁) (generateKeyPair T u₂) (generateKeyPair T v₁).Q (generateKeyPair T v₂).Q =
    MQV T (generateKeyPair T v₁) (generateKeyPair T v₂) (generateKeyPair T u₁).Q (generateKeyPair T u₂).Q := by
  obtain ⟨U, hU⟩ := Option.ne_none_iff_exists'.1 (generateKeyPair_ne_none T u₂)
  obtain ⟨V, hV⟩ := Option.ne_none_iff_exists'.1 (generateKeyPair_ne_none T v₂)
  have key (a₁ a₂ b₁ b₂ : Interval T.n) (A B : ℕ) :
      T.mul (T.h * ((a₂.val + A * a₁.val : ℤ) mod T.n).val) (T.add (generateKeyPair T b₂).Q (T.mul B (generateKeyPair T b₁).Q)) =
        ((T.h * ((a₂.val + A * a₁.val) * (b₂.val + B * b₁.val))) • T.base).1 := by
    simp only [generateKeyPair_Q, ← val_nsmul, ← val_add]
    rw [mul_nsmul', ← Nat.cast_mul, ← Nat.cast_add, mod_nsmul, smul_smul, smul_smul, ← add_nsmul, smul_smul, mul_assoc]
    rw [smul_smul, ← add_nsmul, smul_comm, nsmul_base, smul_zero]
  simp only [MQV]
  conv_lhs => rw [hU]; arg 2; ext; rw [hV]; arg 2; ext; rw [← hV]
  conv_rhs => rw [hV]; arg 2; ext; rw [hU]; arg 2; ext; rw [← hU]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [show (generateKeyPair T u₂).d = u₂ from rfl, show (generateKeyPair T u₁).d = u₁ from rfl,
    show (generateKeyPair T v₂).d = v₂ from rfl, show (generateKeyPair T v₁).d = v₁ from rfl, key, key,
    mul_comm (u₂.val + _)]

end Standards.Sec1
