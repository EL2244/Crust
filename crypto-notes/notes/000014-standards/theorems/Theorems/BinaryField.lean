import Standards.BinaryField
import Standards.Field.Lemmas
import Theorems.Basic.Binary

/-! `GF2 m r` is Mathlib's quotient by the modulus, and a field with the operations of `Standards.BinaryField` if the
modulus is irreducible. -/
namespace Standards
open Polynomial

/-- The polynomial whose coefficients are the bits of a number. -/
noncomputable def polynomialOfNat (n : ℕ) : (ZMod 2)[X] := polynomial (.ofNat (n.log2 + 1) n)

theorem coeff_polynomialOfNat (n i : ℕ) : (polynomialOfNat n).coeff i = bit (n.testBit i) := by
  rw [polynomialOfNat, coeff_polynomial, BitVec.getLsbD_ofNat]
  by_cases h : i < n.log2 + 1
  · simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp

theorem polynomialOfNat_toNat {m : ℕ} (a : BitVec m) : polynomialOfNat a.toNat = polynomial a := by
  ext i; rw [coeff_polynomialOfNat, coeff_polynomial, BitVec.testBit_toNat]

theorem polynomialOfNat_xor (u v : ℕ) : polynomialOfNat (u ^^^ v) = polynomialOfNat u + polynomialOfNat v := by
  ext i; simp [coeff_polynomialOfNat, bit_xor]

theorem polynomialOfNat_shiftLeft (u j : ℕ) : polynomialOfNat (u <<< j) = X ^ j * polynomialOfNat u := by
  ext i; rw [coeff_X_pow_mul', coeff_polynomialOfNat, coeff_polynomialOfNat]; split <;> simp [*, bit]

theorem polynomialOfNat_zero : polynomialOfNat 0 = 0 := by ext i; simp [coeff_polynomialOfNat, bit]

theorem polynomialOfNat_one : polynomialOfNat 1 = 1 := by
  ext i; by_cases h : i = 0 <;> simp [coeff_polynomialOfNat, coeff_one, bit, h, Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem polynomialOfNat_modulus {m : ℕ} (r : BitVec m) : polynomialOfNat (2 ^ m + r.toNat) = modulus r := by
  rw [← Nat.mul_one (2 ^ m), Nat.two_pow_add_eq_or_of_lt r.isLt, Nat.mul_one]
  ext i
  rw [modulus, coeff_add, coeff_X_pow, coeff_polynomialOfNat, coeff_polynomial, Nat.testBit_or, Nat.testBit_two_pow,
    BitVec.testBit_toNat]
  by_cases h : m = i
  · subst h; simp [bit]
  · simp [h, Ne.symm h]

namespace GF2
variable {m : ℕ} {r : BitVec m}

instance : Fintype (GF2 m r) := .ofEquiv (Fin (2 ^ m)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩
theorem card : Fintype.card (GF2 m r) = 2 ^ m := (Fintype.ofEquiv_card _).trans (Fintype.card_fin _)

theorem val_injective : Function.Injective (val (r := r)) := fun _ _ => BitVec.eq_of_toNat_eq

theorem ofNat?_eq_some {n : ℕ} {a : GF2 m r} : ofNat? r n = some a ↔ n = a.val := by
  have : a.val < 2 ^ m := BitVec.isLt a
  unfold ofNat?; split
  · exact ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
  · simp; omega

theorem mem_elements (a : GF2 m r) : a ∈ elements r := List.mem_map.2 ⟨BitVec.toFin a, List.mem_finRange _, rfl⟩

theorem nodup_elements : (elements r).Nodup := (List.nodup_finRange _).map fun _ _ h => congrArg BitVec.toFin h

/-- The class of the polynomial modulo `f`. -/
noncomputable def residue (a : GF2 m r) : AdjoinRoot (modulus r) := Standards.residue r a

theorem residue_bijective : Function.Bijective (residue (r := r)) := Standards.residue_bijective r
theorem residue_add (a b : GF2 m r) : (a + b).residue = a.residue + b.residue := residue_xor r a b
theorem residue_mul (a b : GF2 m r) : (a * b).residue = a.residue * b.residue := Standards.residue_mul r a b
theorem residue_zero : (0 : GF2 m r).residue = 0 := (congrArg (AdjoinRoot.mk _) polynomial_zero).trans (map_zero _)
theorem residue_eq (a : GF2 m r) : a.residue = .mk _ (polynomialOfNat a.val) :=
  congrArg _ (polynomialOfNat_toNat a).symm

/-- `reduce` takes the remainder modulo `f`. -/
theorem residue_reduce (hm : 0 < m) (n : ℕ) : (reduce r n).residue = .mk _ (polynomialOfNat n) := by
  rw [residue, reduce, residue_multiple, residue_one r hm, one_mul, polynomialOfNat]

theorem residue_pow (hm : 0 < m) (a : GF2 m r) (k : ℕ) : (a ^ k).residue = a.residue ^ k :=
  iterate_induction (fun k b => residue b = a.residue ^ k) (residue_one r hm) (pow_one _).symm
    (fun _ _ _ _ hb hc => by rw [residue_mul, hb, hc, pow_add]) k

/-- The element with a given residue. -/
noncomputable def ofResidue : AdjoinRoot (modulus r) → GF2 m r := (Equiv.ofBijective _ residue_bijective).symm

theorem residue_ofResidue (x : AdjoinRoot (modulus r)) : (ofResidue x).residue = x :=
  (Equiv.ofBijective _ residue_bijective).apply_symm_apply x

/-- The result of Euclid's algorithm on coprime polynomials. -/
theorem euclid_spec {f : (ZMod 2)[X]} (a : AdjoinRoot f) (u v g h : ℕ)
    (hu : .mk f (polynomialOfNat u) = .mk f (polynomialOfNat g) * a)
    (hv : .mk f (polynomialOfNat v) = .mk f (polynomialOfNat h) * a)
    (co : IsCoprime (polynomialOfNat u) (polynomialOfNat v)) : .mk f (polynomialOfNat (euclid u v g h)) * a = 1 := by
  fun_induction euclid u v g h with
  | case1 u g h =>
    obtain ⟨c, unit, e⟩ := isUnit_iff.1 (isCoprime_zero_right.1 (polynomialOfNat_zero ▸ co))
    obtain rfl : c = 1 := by revert c; simp
    rw [← hu, ← e]; simp
  | case2 u v g h _ _ ih => exact ih hv hu co.symm
  | case3 u v g h _ _ ih =>
    simp only [polynomialOfNat_xor, polynomialOfNat_shiftLeft] at ih
    exact ih (by rw [map_add, map_add, map_mul, map_mul, hu, hv]; ring) hv (co.add_mul_right_left _)

variable [irr : Fact (Irreducible (modulus r))]

theorem pos (r : BitVec m) [irr : Fact (Irreducible (modulus r))] : 0 < m := by
  have := degree_pos_of_irreducible irr.out
  rwa [degree_modulus, Nat.cast_pos] at this

theorem residue_inv (a : GF2 m r) : a⁻¹.residue = a.residue⁻¹ := by
  rw [show a⁻¹ = reduce r (euclid (2 ^ m + r.toNat) a.val 0 1) from rfl, residue_reduce (pos r)]
  by_cases h : a = 0
  · subst h; rw [euclid, residue_zero]; simp [show (0 : GF2 m r).val = 0 from BitVec.toNat_zero, polynomialOfNat_zero]
  refine eq_inv_of_mul_eq_one_left (euclid_spec _ _ _ _ _ ?_ ?_ ?_)
  · simp [polynomialOfNat_modulus, polynomialOfNat_zero]
  · simp [polynomialOfNat_one, residue_eq]
  · rw [polynomialOfNat_modulus, show polynomialOfNat a.val = polynomial a from polynomialOfNat_toNat a]
    refine irr.out.coprime_iff_not_dvd.2 fun d => h (polynomial_injective ?_)
    exact (eq_zero_of_dvd_of_degree_lt d (degree_modulus r ▸ degree_polynomial a)).trans polynomial_zero.symm

noncomputable section
instance : NatCast (GF2 m r) := ⟨fun n => ofResidue n⟩
instance : IntCast (GF2 m r) := ⟨fun n => ofResidue n⟩
instance : NNRatCast (GF2 m r) := ⟨fun n => ofResidue n⟩
instance : RatCast (GF2 m r) := ⟨fun n => ofResidue n⟩
instance : SMul ℕ (GF2 m r) := ⟨fun n x => ofResidue (n • x.residue)⟩
instance : SMul ℤ (GF2 m r) := ⟨fun n x => ofResidue (n • x.residue)⟩
instance : SMul ℚ≥0 (GF2 m r) := ⟨fun n x => ofResidue (n • x.residue)⟩
instance : SMul ℚ (GF2 m r) := ⟨fun n x => ofResidue (n • x.residue)⟩
instance : Pow (GF2 m r) ℤ := ⟨fun x n => ofResidue (x.residue ^ n)⟩
instance : Zero (GF2 m r) := ⟨0⟩
instance : One (GF2 m r) := ⟨1⟩

instance : CharP (AdjoinRoot (modulus r)) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2

instance : Field (GF2 m r) :=
  residue_bijective.1.field residue residue_zero (residue_one r (pos r)) residue_add residue_mul
    (fun _ => (CharTwo.neg_eq _).symm) (fun a b => (residue_add a b).trans (CharTwo.sub_eq_add ..).symm) residue_inv
    (fun a b => (residue_mul a b⁻¹).trans (by rw [residue_inv, div_eq_mul_inv]))
    (fun _ _ => residue_ofResidue _) (fun _ _ => residue_ofResidue _) (fun _ _ => residue_ofResidue _)
    (fun _ _ => residue_ofResidue _) (residue_pow (pos r)) (fun _ _ => residue_ofResidue _) (fun _ => residue_ofResidue _)
    (fun _ => residue_ofResidue _) (fun _ => residue_ofResidue _) (fun _ => residue_ofResidue _)

/-- `GF2 m r` is the quotient of GF(2)[z] by `f`. -/
def equivAdjoinRoot : GF2 m r ≃+* AdjoinRoot (modulus r) :=
  { Equiv.ofBijective _ residue_bijective with map_mul' := residue_mul, map_add' := residue_add }
end

instance : CharP (GF2 m r) 2 :=
  charP_of_injective_ringHom (f := (equivAdjoinRoot (r := r)).symm.toRingHom) (RingEquiv.injective _) 2

theorem pow_card (a : GF2 m r) : a ^ 2 ^ m = a := card (r := r) ▸ FiniteField.pow_card a

end GF2
end Standards
