import Validator.ValidatorProofs.DualBasisCheck
/-! TF with its dual DB; GF(2^32); x^0..x^3 with THS. -/
open Finset Polynomial Module
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator
theorem li_of_dual {B : Type} [Field B] [Algebra B F] {n} {e es : Fin n → F}
    (h : ∀ j i, Algebra.trace B F (es j * e i) = if i = j then 1 else 0) : LinearIndependent B e :=
  Fintype.linearIndependent_iff.mpr fun g z j => by
    have := congrArg (fun x => Algebra.trace B F (es j * x)) z
    simpa [mul_sum, h] using this
theorem repr_of_dual {B : Type} [Field B] [Algebra B F] {n} (e : Basis (Fin n) B F) {es : Fin n → F}
    (h : ∀ j i, Algebra.trace B F (es j * e i) = if i = j then 1 else 0) (x j) : e.repr x j = Algebra.trace B F (es j * x) := by
  conv_rhs => rw [← e.sum_repr x, mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, h]; simp
theorem tf_li : LinearIndependent F2 fun i : Fin 128 => TF[i.1]! := li_of_dual db_dual
noncomputable def tfB : Basis (Fin 128) F2 F := basisOfLinearIndependentOfCardEqFinrank tf_li (by rw [rankF]; rfl)
theorem tfB_apply (i) : tfB i = TF[i.1]! := by simp [tfB]
theorem tfB_dual (j i : Fin 128) : Algebra.trace F2 F (DB[j.1]! * tfB i) = if i = j then 1 else 0 := by rw [tfB_apply, db_dual]
theorem tfB_repr (a i) : tfB.repr (tf a) i = b2 (a.bit i) := by
  rw [tf, linMap, linN_eq, sum_range]; simp only [← tfB_apply]; rw [Basis.repr_sum_self]
theorem tf_bij : Function.Bijective tf := Finite.injective_iff_bijective.mp fun a b e => F.ext_bit fun i h =>
  b2_inj ((tfB_repr a ⟨i, h⟩).symm.trans (e ▸ tfB_repr b ⟨i, h⟩))
theorem tf_mem : ∀ i < 32, TF[i]! ∈ Sub 32 := mem_chk (by decide +kernel)
noncomputable def tf32 : Basis (Fin 32) F2 B32 := subB (by decide) TF tf_mem (li_le (by decide) tf_li)
theorem tf32_apply (i) : (tf32 i : F) = TF[i.1]! := subB_apply i
/-- A symbol of 32 bits. -/
def s32 (n : ℕ) : B32 := ⟨span TF 32 n, span_mem tf_mem n⟩
theorem tf32_repr (n i) : tf32.repr (s32 n) i = b2 (n.testBit i) := subB_repr n i
theorem card32 : Fintype.card B32 = 2 ^ 32 := by rw [Module.card_fintype tf32]; simp
theorem rank32 : finrank B32 F = 4 := by
  have := finrank_mul_finrank F2 B32 F
  rw [finrank_eq_card_basis tf32, rankF, Fintype.card_fin] at this; omega
theorem trB_eq (a : F) : algebraMap B32 F (Algebra.trace B32 F a) = trB a := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, rank32, Nat.card_eq_fintype_card, card32, trB]
  simp only [frob_eq, add_pow_char_pow, sum_range_succ, sum_range_zero, ← pow_mul, ← pow_add, pow_zero, pow_one]
  norm_num; ring
theorem ths_dual (j i : Fin 4) : Algebra.trace B32 F (THS[j.1]! * F.xb i) = if i = j then 1 else 0 := (algebraMap B32 F).injective (F.toNat_inj (by
  rw [trB_eq, trB]
  simp only [frob_eq, F.toNat_add, toNat_frob, F.toNat_mul, THS, arr_get, toNat_xb (i.2.trans (by decide : 4 < 128)), apply_ite, map_one, map_zero]
  revert i j; decide +kernel))
noncomputable def x4 : Basis (Fin 4) B32 F := basisOfLinearIndependentOfCardEqFinrank (li_of_dual ths_dual) (by rw [rank32]; rfl)
theorem x4_apply (i) : x4 i = F.xb i := by simp [x4]
theorem x4_dual (j i : Fin 4) : Algebra.trace B32 F (THS[j.1]! * x4 i) = if i = j then 1 else 0 := by rw [x4_apply, ths_dual]
theorem tf_mul {a i} (ha : a < 4) (hi : i < 32) : TF[i]! * F.xb a = TF[32 * a + i]! := F.toNat_inj (by
  simp only [F.toNat_mul, TF, arr_get, toNat_xb (ha.trans (by decide : 4 < 128))]
  exact beq_iff_eq.mp (of_all (of_all (p := fun a => (List.range 32).all fun i => F.mulN (gN TFN i) (2 ^ a) == gN TFN (32 * a + i))
    (by decide +kernel) ha) hi))
/-- A word is four symbols. -/
theorem tf_syms (a : F) : tf a = ∑ l : Fin 4, s32 (a.toNat >>> (32 * l.1)) • F.xb l := by
  rw [tf, linMap_span, span_eq, show 128 = 4 * 32 from rfl, sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  show _ = span _ _ _ * _
  rw [span_eq, sum_range, sum_mul]
  exact sum_congr rfl fun u _ => by rw [smul_mul_assoc, tf_mul l.2 u.2, Nat.testBit_shiftRight, add_comm (32 * l.1)]; rfl
theorem x4_repr (a l) : x4.repr (tf a) l = s32 (a.toNat >>> (32 * l.1)) := by
  rw [tf_syms]; simp only [← x4_apply]; rw [Basis.repr_sum_self]
end ByteValidator
