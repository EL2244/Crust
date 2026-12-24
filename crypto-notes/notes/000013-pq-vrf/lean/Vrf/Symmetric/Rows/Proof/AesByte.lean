import Vrf.Symmetric.Rows.Statement.Aes
import Faest.Proof.CSKey
import Faest.Proof.Bits
import Faest.Proof.CSByte
/-! # Bytes of bits are note 000006's field -/
noncomputable section
namespace Vrf.Symmetric.Rows.Aes
open Vole Faest

def ofB (b : B8) : Byte F2 := ofVec b.val
theorem ofVec_xor {n : ℕ} (a b : BitVec n) : ofVec (a ^^^ b) = ofVec a + ofVec b := by
  ext i; simp only [ofVec, BitVec.getLsbD_xor, Pi.add_apply]; cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
theorem ofVec_toVec {n : ℕ} (x : Bits (Fin n)) : ofVec (toVec x) = x := by
  ext i; simp only [ofVec, toVec, getLsbD_bvOfFn, i.2, decide_true, Bool.true_and, dite_true]
  generalize x i = c; revert c; decide
theorem ofVec_inj {n : ℕ} : Function.Injective (ofVec (n := n)) := fun a b h => BitVec.eq_of_getLsbD_eq fun i hi => by
  have := congrFun h ⟨i, hi⟩
  simp only [ofVec] at this
  revert this; cases a.getLsbD i <;> cases b.getLsbD i <;> simp
theorem ofB_add (a b : B8) : ofB (a + b) = ofB a + ofB b := ofVec_xor _ _
theorem ofB_zero : ofB 0 = 0 := by decide
theorem ofB_inj : Function.Injective ofB := fun ⟨_⟩ ⟨_⟩ h => congrArg _ (ofVec_inj h)
theorem ofB_surj (x : Byte F2) : ∃ b, ofB b = x := ⟨⟨toVec x⟩, ofVec_toVec x⟩
theorem ofB_eq_zero {a : B8} : ofB a = 0 ↔ a = 0 := ofB_zero ▸ ofB_inj.eq_iff
theorem span {P : B8 → Prop} (h0 : P 0) (hb : ∀ i : Fin 8, P (byte 2 ^ i.val)) (ha : ∀ a b, P a → P b → P (a + b)) (b : B8) : P b := by
  have t (i : Fin 8) : P (if b.val.getLsbD i then byte 2 ^ i.val else 0) := by split; exacts [hb i, h0]
  rw [← decompB_eq b]
  exact ha _ _ (ha _ _ (ha _ _ (ha _ _ (ha _ _ (ha _ _ (ha _ _ (t 0) (t 1)) (t 2)) (t 3)) (t 4)) (t 5)) (t 6)) (t 7)
section
variable {A : Type} [CommRing A]
theorem lin_add (f) (x y : Byte A) : lin f (x + y) = lin f x + lin f y := by
  ext o; simp only [lin, Pi.add_apply, ← Finset.sum_add_distrib]; congr; ext j; split <;> simp
theorem lin_zero (f) : lin f (0 : Byte A) = 0 := by ext o; simp [lin]
theorem bmul_add (x y z : Byte A) : bmul x (y + z) = bmul x y + bmul x z := by
  ext o; simp only [bmul, Pi.add_apply, ← Finset.sum_add_distrib]; congr; ext i; congr; ext j; split <;> simp [mul_add]
theorem add_bmul (x y z : Byte A) : bmul (x + y) z = bmul x z + bmul y z := by
  ext o; simp only [bmul, Pi.add_apply, ← Finset.sum_add_distrib]; congr; ext i; congr; ext j; split <;> simp [add_mul]
end
theorem bmul_ofB (a b : B8) : bmul (ofB a) (ofB b) = ofB (a * b) := by
  have base : ∀ i j : Fin 8, bmul (ofB (byte 2 ^ i.val)) (ofB (byte 2 ^ j.val)) = ofB (byte 2 ^ i.val * byte 2 ^ j.val) := by
    decide +kernel
  induction a using span with
  | h0 => rw [GF.zero_mul, ofB_zero]; ext o; simp [bmul]
  | ha a a' h h' => rw [ofB_add, add_bmul, h, h', GF.add_mul, ofB_add]
  | hb i =>
    induction b using span with
    | h0 => rw [GF.mul_zero, ofB_zero]; ext o; simp [bmul]
    | ha b b' h h' => rw [ofB_add, bmul_add, h, h', GF.mul_add, ofB_add]
    | hb j => exact base i j
theorem lin_ofB {f : ℕ → ℕ} {g : B8 → B8} (ha : ∀ a b, g (a + b) = g a + g b)
    (hb : ∀ i : Fin 8, lin f (ofB (byte 2 ^ i.val)) = ofB (g (byte 2 ^ i.val))) (a : B8) : lin f (ofB a) = ofB (g a) := by
  induction a using span with
  | h0 => rw [ofB_zero, lin_zero, show g 0 = 0 by have := ha 0 0; grind, ofB_zero]
  | hb i => exact hb i
  | ha a a' h h' => rw [ofB_add, lin_add, h, h', ha, ofB_add]
theorem sq_ofB (a : B8) : lin (fun x => gm x x) (ofB a) = ofB (a * a) :=
  lin_ofB (g := fun a => a * a) (fun a b => by grind) (by decide +kernel) a
theorem frob_succ (n : ℕ) (x : Byte F2) : frob (n + 1) x = lin (fun x => gm x x) (frob n x) := Function.iterate_succ_apply' ..
theorem frob1 (a : B8) : frob 1 (ofB a) = ofB (a * a) := sq_ofB a
theorem frob2 (a : B8) : frob 2 (ofB a) = ofB (a ^ 4) := by rw [frob_succ, frob1, sq_ofB]; exact congrArg ofB (by grind)
theorem frob4 (a : B8) : frob 4 (ofB a) = ofB (a ^ 16) := by rw [frob_succ, frob_succ, frob2, sq_ofB, sq_ofB]; exact congrArg ofB (by grind)
theorem scale_ofB {c : ℕ} (hc : c ∈ [1, 2, 3, 9, 11, 13, 14]) (a : B8) : lin (gm c) (ofB a) = ofB (byte c * a) :=
  lin_ofB (g := (byte c * ·)) (fun a b => GF.mul_add ..) (by revert c; decide +kernel) a
theorem binv_ofB (a : B8) : binv (ofB a) = ofB (a ^ 254) := by
  simp only [binv, frob1, frob2, frob4, bmul_ofB]; exact congrArg ofB (by grind)
theorem half_ofB (a b : B8) : half (ofB a) (ofB b) = ofB (a * a * b + a) := by
  simp only [half, frob1, bmul_ofB, ofB_add]
theorem aff_ofB (a : B8) : aff (ofB a) + const 0x63 = ofB (sboxAffine a) := by
  simpa using allB8k (p := fun a => decide (aff (ofB a) + const 0x63 = ofB (sboxAffine a))) (by decide +kernel) a
theorem unaff_aff (x : Byte F2) : unaff (aff x) = x ∧ aff (unaff x) = x := by
  obtain ⟨a, rfl⟩ := ofB_surj x
  simpa using allB8k (p := fun a => decide (unaff (aff (ofB a)) = ofB a ∧ aff (unaff (ofB a)) = ofB a)) (by decide +kernel) a
theorem binv_binv (x : Byte F2) : binv (binv x) = x := by
  obtain ⟨a, rfl⟩ := ofB_surj x
  rw [binv_ofB, binv_ofB, Enc.pow254, Enc.pow254, Enc.inv8_inv8]
theorem ofFn_zero {n : ℕ} {f : Fin n → F2} : (∀ c ∈ List.ofFn f, c = 0) ↔ f = 0 := by simp [funext_iff]
/-- Exactness at zero, on bits. -/
theorem pair_zero (x v : Byte F2) : (∀ c ∈ pair x v, c = 0) ↔ v = binv x := by
  obtain ⟨a, rfl⟩ := ofB_surj x; obtain ⟨b, rfl⟩ := ofB_surj v
  rw [pair, List.forall_mem_append, ofFn_zero, ofFn_zero, half_ofB, half_ofB, ofB_eq_zero, ofB_eq_zero, binv_ofB, ofB_inj.eq_iff,
    ← pair_iff, GF.mul_comm a (b * b)]
theorem hinted_eq {x : Byte F2} {h} (e : half x (hinted x h) = 0) : hinted x h = binv x := by
  obtain ⟨a, rfl⟩ := ofB_surj x; obtain ⟨b, hb⟩ := ofB_surj (norm h)
  rw [hinted, ← hb, frob4, bmul_ofB] at e ⊢
  rw [half_ofB, ofB_eq_zero] at e
  rw [binv_ofB]; refine congrArg ofB ?_
  by_cases h : a = 0
  · subst h; rw [zero_pow254]; grind
  · have hi := mul_pow254 a h
    generalize a ^ 254 = c, a ^ 16 * b = v at *; grind
theorem hinted_hint (x : Byte F2) : hinted x (hint x) = binv x := by
  obtain ⟨a, rfl⟩ := ofB_surj x
  have h : norm (hint (ofB a)) = ofB ((a * a ^ 16) ^ 254) := by
    rw [hint, frob4, bmul_ofB, binv_ofB, Enc.pow254]
    simpa using allB8k (p := fun a => decide (norm (ofB (Enc.inv8 (a * a ^ 16)) ∘ ![0, 2, 6, 7]) = ofB (Enc.inv8 (a * a ^ 16))))
      (by decide +kernel) a
  rw [hinted, h, frob4, bmul_ofB, binv_ofB, Enc.pow254, Enc.pow254]; refine congrArg ofB ?_
  simpa using allB8k (p := fun a => decide (a ^ 16 * Enc.inv8 (a * a ^ 16) = Enc.inv8 a)) (by decide +kernel) a
theorem half_binv (x : Byte F2) : half x (binv x) = 0 := ofFn_zero.1 (List.forall_mem_append.1 ((pair_zero x _).2 rfl)).1
end Vrf.Symmetric.Rows.Aes
