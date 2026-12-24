import OwnKey.Background.Blocks
import OwnKey.Statements.Assumptions
import Shared.Algebra.Fields.Trace
import Shared.LinearAlgebra.Forms

/-! # Inversion: known plaintexts in a self-dual basis (Section 11)

The inner product of two values of P has two expressions that are linear in these values. One comes from the field, and
the other from the carries of an addition. Equating them cancels the only product of unknowns. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Finset
open Module (Basis)

variable {n : ℕ}

/-! ## From the field -/

/-- A basis is self-dual exactly if the trace of a product is the inner product of the two blocks. -/
theorem selfDual_iff {basis : Basis (Fin n) F2 (GaloisField 2 n)} :
    basis.traceDual = basis ↔ ∀ x y, Algebra.trace F2 _ (x * y) = basis.equivFun x ⬝ᵥ basis.equivFun y := by
  refine ⟨fun selfDual x y => ?_, fun inner => DFunLike.coe_injective (basis.traceDual_eq_iff.2 fun i j => ?_)⟩
  · have coordinate (i : Fin n) : Algebra.trace F2 _ (x * basis i) = basis.repr x i := by
      simpa [selfDual] using (basis.traceDual_repr_apply x i).symm
    conv_lhs => rw [← basis.sum_repr y]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, coordinate]
    exact dotProduct_comm ..
  · simp [inner, Finsupp.single_eq_pi_single, Pi.single_apply]

/-- In characteristic 2, the product of 1/x and 1/x' is their sum divided by x + x'. Take the trace. -/
theorem inner_product_from_field {basis : Basis (Fin n) F2 (GaloisField 2 n)} (selfDual : basis.traceDual = basis)
    {x x' : Str n} (nonzero : x ≠ 0) (nonzero' : x' ≠ 0) (distinct : x ≠ x') :
    inversion basis x ⬝ᵥ inversion basis x' = (inversion basis x + inversion basis x') ⬝ᵥ inversion basis (x + x') := by
  have invertible {z : Str n} : z ≠ 0 → basis.equivFun.symm z ≠ 0 := basis.equivFun.symm.map_ne_zero_iff.2
  have sum := invertible (mt LinearBits.add_eq_zero.1 distinct)
  simp only [inversion, ← map_add basis.equivFun, ← selfDual_iff.1 selfDual]
  rw [inv_add_inv (invertible nonzero) (invertible nonzero'), ← map_add, div_mul_eq_mul_div, mul_inv_cancel₀ sum,
    one_div, mul_inv]

/-! ## From the carries -/

/-- The carry out of the last position of x ⊞ y, which says whether the sum overflows. -/
def lastCarry (x y : Str n) : F2 := if num x + num y < 2 ^ n then 0 else 1

private theorem sum_with_carry (x y : Str n) : num (x ⊞ₙ y) + 2 ^ n * (lastCarry x y).val = num x + num y := by
  have bound := Nat.add_lt_add (num_lt x) (num_lt y)
  rw [num_addMod, lastCarry]
  split_ifs with fits
  · simp [Nat.mod_eq_of_lt fits]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ZMod.val_one]
    omega

private theorem init_addMod (x y : Str (n + 1)) : Fin.init (x ⊞ₙ y) = Fin.init x ⊞ₙ Fin.init y := by
  change bin n (num x + num y) = bin n _
  refine residue_injective ?_
  simp only [residue_bin, num_succ x, num_succ y, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

/-- In the addition w' = w ⊞ Δ, the carries into and out of a position differ by w'w + (w' + w)Δ + w' at that position.
These differences add up to the last carry. -/
theorem inner_product_from_carries (w Δ : Str n) :
    (w ⊞ₙ Δ) ⬝ᵥ w = (w ⊞ₙ Δ + w) ⬝ᵥ Δ + (w ⊞ₙ Δ) ⬝ᵥ 1 + lastCarry w Δ := by
  induction n with
  | zero => simp [lastCarry, num]
  | succ n ih =>
    have adder : ((w ⊞ₙ Δ) (.last n)).val + 2 * (lastCarry w Δ).val =
        (w (.last n)).val + (Δ (.last n)).val + (lastCarry (Fin.init w) (Fin.init Δ)).val := by
      have whole := sum_with_carry w Δ
      simp only [num_succ, init_addMod, pow_succ] at whole
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) (by linarith [sum_with_carry (Fin.init w) (Fin.init Δ)])
    have difference : ∀ {s c' a b c : F2}, s.val + 2 * c'.val = a.val + b.val + c.val →
        s * a + c = (s + a) * b + s + c' := by decide
    have lower := ih (Fin.init w) (Fin.init Δ)
    rw [← init_addMod] at lower
    simp only [dotProduct, Fin.sum_univ_castSucc, Pi.add_apply, Pi.one_apply, Fin.init] at lower ⊢
    linear_combination lower + difference adder

/-- A sum overflows exactly if it comes out smaller than its first term. -/
private theorem lastCarry_eq_comparison (x y : Str n) : lastCarry x y = if num (x ⊞ₙ y) < num x then 1 else 0 := by
  have bound := num_lt y
  have total := sum_with_carry x y
  rcases F2.eq_zero_or_one (lastCarry x y) with carry | carry <;>
    simp only [carry, ZMod.val_zero, ZMod.val_one] at total ⊢
  exacts [(ite_eq_right (by omega)).symm, (ite_eq_left (by omega)).symm]

/-- Adding Δ and k' in either order overflows equally often. -/
private theorem lastCarry_exchange (w Δ k' : Str n) :
    lastCarry w Δ = lastCarry (w ⊞ₙ Δ) k' + lastCarry w k' + lastCarry (w ⊞ₙ k') Δ := by
  have parity : ∀ {a b c d : F2}, a.val + b.val = c.val + d.val → a = b + c + d := by decide
  have same : num (w ⊞ₙ Δ ⊞ₙ k') = num (w ⊞ₙ k' ⊞ₙ Δ) := by rw [addMod_assoc, addMod_assoc, addMod_comm Δ]
  refine parity (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) ?_)
  linarith [sum_with_carry w Δ, sum_with_carry (w ⊞ₙ Δ) k', sum_with_carry w k', sum_with_carry (w ⊞ₙ k') Δ]

/-- The same in terms of the ciphertexts y = w ⊞ k' and y' = w' ⊞ k', whose difference Δ is known. -/
theorem inner_product_from_ciphertexts (w w' k' : Str n) :
    w ⬝ᵥ w' = (w + w') ⬝ᵥ (w ⊞ₙ k' ⊟ₙ (w' ⊞ₙ k')) + w ⬝ᵥ 1 + lastCarry w k' + lastCarry w' k' +
      if num (w ⊞ₙ k') < num (w' ⊞ₙ k') then 1 else 0 := by
  obtain ⟨Δ, rfl⟩ : ∃ Δ, w = w' ⊞ₙ Δ := ⟨w ⊟ₙ w', by rw [addMod_comm, subMod_addMod_cancel]⟩
  have exchange : w' ⊞ₙ Δ ⊞ₙ k' = w' ⊞ₙ k' ⊞ₙ Δ := by rw [addMod_assoc, addMod_assoc, addMod_comm Δ]
  rw [inner_product_from_carries, lastCarry_exchange w' Δ k', exchange, addMod_subMod_cancel_left,
    ← lastCarry_eq_comparison]
  ring

/-! ## The linear equation -/

theorem inversion_is_linear_in_self_dual_basis : Statements.InversionIsLinearInSelfDualBasis := by
  intro n basis selfDual k k' x distinct not_key
  have nonzero (i) : x i + k ≠ 0 := mt LinearBits.add_eq_zero.1 (not_key i)
  have field := inner_product_from_field selfDual (nonzero 0) (nonzero 1) (by simpa using distinct)
  rw [add_add_add_comm, LinearBits.add_self k, add_zero] at field
  exact field.symm.trans (inner_product_from_ciphertexts _ _ k')

/-! ## The bases of both attacks exist -/

open Matrix in
/-- The field of 2^n elements has a self-dual basis. Its trace form is symmetric and not alternating, so by a theorem of
Albert it can be made diagonal. -/
theorem exists_self_dual_basis (pos : 0 < n) :
    ∃ basis : Basis (Fin n) F2 (GaloisField 2 n), basis.traceDual = basis := by
  let F := GaloisField 2 n
  have dimension := GaloisField.finrank 2 pos.ne'
  let b := Module.finBasisOfFinrankEq F2 F dimension
  let A := (Algebra.traceForm F2 F).toMatrix b
  have form (x y : F) : Algebra.trace F2 F (x * y) = b.equivFun x ⬝ᵥ A *ᵥ b.equivFun y :=
    (Algebra.traceForm F2 F).apply_eq_dotProduct_toMatrix_mulVec b x y
  have not_alternating : ¬A.IsAlt := fun alternating => by
    obtain ⟨x, one⟩ := Algebra.trace_surjective F2 F 1
    rw [← FiniteField.algebraTrace_pow_card, ZMod.card, sq, form, isAlt_iff.1 alternating] at one
    exact zero_ne_one one
  have symmetric : A.IsSymm := (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).2 (Algebra.traceForm_isSymm F2)
  obtain ⟨Q, d, congruent⟩ := symmetric.exists_congruent_diagonal (absurd · not_alternating)
  let coordinates : F →ₗ[F2] Str n := (diagonal d).mulVecLin ∘ₗ Q.val.mulVecLin ∘ₗ b.equivFun.toLinearMap
  have inner (x y : F) : Algebra.trace F2 F (x * y) = coordinates x ⬝ᵥ coordinates y := by
    rw [form, congruent, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    refine sum_congr rfl fun i _ => ?_
    simp only [coordinates, LinearMap.comp_apply, mulVecLin_apply, mulVec_diagonal]
    exact (by decide : ∀ d u v : F2, u * (d * v) = d * u * (d * v)) _ _ _
  have injective : Function.Injective coordinates := fun x y same =>
    FiniteField.eq_of_forall_trace_mul_eq F2 fun z => by rw [inner, inner, same]
  exact ⟨.ofEquivFun (coordinates.linearEquivOfInjective injective (by simpa using dimension)),
    selfDual_iff.2 (by simpa using inner)⟩

end OwnKey
