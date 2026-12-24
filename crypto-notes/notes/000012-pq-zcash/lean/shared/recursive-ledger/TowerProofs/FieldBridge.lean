import TowerProofs.FieldCardinality
import BlakeMatrices.Field
/-! The bridge from GF(2^192) to any field of characteristic 2 with a root x of X^64 + X^4 + X^3 + X + 1 (for Q: xe_root). -/
open Finset
namespace TowerProofs
open TowerField in
theorem iK_surj : Function.Surjective iK := fun a => by
    induction a using AdjoinRoot.induction_on with | _ p => ?_
    induction p using Polynomial.induction_on with
    | C c => fin_cases c; exacts [⟨0#64, iK_zero.trans (map_zero ((AdjoinRoot.mk fK).comp Polynomial.C)).symm⟩, ⟨1#64, iK_one.trans (map_one ((AdjoinRoot.mk fK).comp Polynomial.C)).symm⟩]
    | add p q a b => obtain ⟨x, a⟩ := a; obtain ⟨y, b⟩ := b; exact ⟨x ^^^ y, by rw [iK_xor, a, b, map_add]⟩
    | monomial n c a => obtain ⟨x, a⟩ := a; exact ⟨kmul x 2#64, by rw [iK_mul, a, pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, iK, io_two]; rfl⟩
open TowerField in
theorem iF_surj : Function.Surjective iF := fun a => by
  induction a using AdjoinRoot.induction_on with | _ p => ?_
  induction p using Polynomial.induction_on with
  | C c => obtain ⟨x, rfl⟩ := iK_surj c; exact ⟨⟨x, 0#64, 0#64⟩, by simp [iF, iK_zero, oF]⟩
  | add p q a b => obtain ⟨x, a⟩ := a; obtain ⟨y, b⟩ := b; exact ⟨fadd x y, by rw [iF_add, a, b, map_add]⟩
  | monomial n c a => obtain ⟨x, a⟩ := a; exact ⟨fmul x ⟨0#64, 1#64, 0#64⟩, by rw [iF_mul, a, pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X]; simp [iF, iK_zero, iK_one, yF]⟩
open TowerField in
/-- the embedding of 64-bit words, and the coordinates of GF(2^192) -/
theorem brQ {R : Type} [Field R] [CharP R 2] {x : R} (rt : x ^ 64 = x ^ 4 + x ^ 3 + x + 1) : ∃ B : Bridge R FF, B.Y = yF ∧ ∀ t k, B.co k (iF t) = io x ([t.c0, t.c1, t.c2].getD k 0#64) := by
  have q2 : (2 : R) = 0 := CharTwo.two_eq_zero
  choose s hs using iF_surj
  have si : ∀ t, s (iF t) = t := fun t => iF_inj (hs _)
  let co : ℕ → T → R := fun k t => io x ([t.c0, t.c1, t.c2].getD k 0#64)
  have ca : ∀ k a b, co k (fadd a b) = co k a + co k b := fun k a b => by
    simp only [co, ← io_xor x q2]; refine congrArg (io x) ?_; rcases k with _ | _ | _ | _ <;> simp only [fadd, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, BitVec.xor_self]
  have y1 : yF = iF ⟨0#64, 1#64, 0#64⟩ := by simp [iF, iK_zero, iK_one]
  refine ⟨⟨yF, fun k => AddMonoidHom.mk' (fun a => co k (s a)) fun a b => by rw [← ca, ← si (fadd _ _), iF_add, hs, hs], fun a h => ?_, fun a b j => ?_⟩, rfl, fun t k => by simp [si, co]⟩
  · have z : ∀ w, io x w = 0 → w = 0#64 := fun w e => by
      by_contra n
      obtain ⟨t, ht⟩ := iK_surj (iK w)⁻¹
      have := congrArg (io x) (iK_inj (((iK_mul w t).trans ((congrArg (iK w * ·) ht).trans (mul_inv_cancel₀ (mt (iK_eq_zero w).mp n)))).trans iK_one.symm) : kmul w t = 1#64)
      rw [io_mul x q2 rt, e, zero_mul, io_one] at this; exact zero_ne_one this
    rw [← hs a, iF_eq_zero]; exact T.ext (z _ (h 0 (by norm_num))) (z _ (h 1 (by norm_num))) (z _ (h 2 (by norm_num)))
  · rw [← hs a, ← hs b]
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, sq, mul_one, y1, ← iF_mul, AddMonoidHom.mk'_apply, si, co]
    rcases j with _ | _ | _ | _ <;> simp only [fmul, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, io_xor x q2, io_mul x q2 rt, io_zero, io_one] <;> ring
#print axioms brQ
end TowerProofs
