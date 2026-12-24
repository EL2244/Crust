import CommitFirst.CertifiedShapeInstance
import CommitFirst.BinaryFieldModel
import CommitFirst.ConstantsRuntimeTests
import Verifier.ProofLayers.ExtensionLiftQuotients

/-! GF(2^32) inside TerminalVerifier.F, bases, traces, points; polynomials over GF(2) as numbers. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Polynomial Module
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F)
open SampledLists SampledLists.BuiltInstances SampledLists.FlatHiding
noncomputable def S32 : Subfield F := (iterateFrobenius F 2 32).eqLocusField (.id F)
def E : Type := ↥S32
noncomputable instance : Field E := inferInstanceAs (Field S32)
instance : Finite E := inferInstanceAs (Finite S32)
instance : CharP E 2 := inferInstanceAs (CharP S32 2)
noncomputable instance : Algebra E F := S32.subtype.toAlgebra
lemma mem32 {a : F} : a ∈ S32 ↔ a ^ 2 ^ 32 = a := by rw [← iterateFrobenius_def]; rfl
noncomputable instance : Fintype E := .ofFinite _
noncomputable instance : Algebra (ZMod 2) E := ZMod.algebra E 2
instance : IsScalarTower (ZMod 2) E F := .of_algebraMap_eq' (Subsingleton.elim _ _)
open Classical in
/-- the element of GF(2^32), 0 if there is none -/
noncomputable def toE (a : F) : E := if h : a ∈ S32 then ⟨a, h⟩ else 0
lemma toE_eq {a : F} (h : a ∈ S32) : algebraMap E F (toE a) = a := congrArg _ (dif_pos h)
lemma sub_eq (a b : F) : a - b = a + b := CharTwo.sub_eq_add a b
lemma pw128 (a : F) : a ^ 2 ^ 128 = a := by rw [← cardF, FiniteField.pow_card]
lemma fr_pow (n) (a : F) : fr n a = a ^ 2 ^ n := by
  rw [fr_eq]; conv_rhs => rw [← Nat.mod_add_div n 128, pow_add, pow_mul a, pow_mul 2, ← cardF, FiniteField.pow_card_pow]
lemma fq_eq (t) (a : F) : fq t a = a ^ 2 ^ (32 * t) := by
  have e : ∀ a, f32.ap a = a ^ 2 ^ 32 := fun a =>
    (lin_eq (fun a b => by simp only [fr_pow, add_pow_char_pow]) a).trans (fr_pow _ _)
  have : ∀ k, Nat.repeat f32.ap k a = a ^ 2 ^ (32 * k) := fun k => by
    induction k with
    | zero => simp [Nat.repeat]
    | succ k ih => rw [Nat.repeat, e, ih, ← pow_mul, ← pow_add]; rfl
  rw [fq, this, ← fr_pow (32 * t), fr_eq, show 32 * t % 128 = 32 * (t % 4) by omega]
lemma trm_eq (a : F) : trm a = ∑ i ∈ range 128, a ^ 2 ^ i := by
  have : ∀ k (a : F), Nat.repeat (fun p : F × F => (p.1 + p.2, p.2 * p.2)) k (0, a) =
      (∑ i ∈ range k, a ^ 2 ^ i, a ^ 2 ^ k) := fun k a => by
    induction k with
    | zero => simp [Nat.repeat]
    | succ k ih => rw [Nat.repeat, ih, sum_range_succ, pow_succ 2, pow_mul, sq]
  rw [trm, lin_eq fun a b => by simp only [this, add_pow_char_pow, sum_add_distrib], this]
lemma rk128 : finrank (ZMod 2) F = 128 := Nat.pow_right_injective (le_refl 2) (by
  have := Module.card_eq_pow_finrank (K := ZMod 2) (V := F); rw [ZMod.card, cardF] at this; exact this.symm)
lemma tr2 (a : F) : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F a) = trm a := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, rk128, trm_eq]; simp
lemma bitsum_eq (n c) (f : ℕ → F) : bitsum n c f = ∑ i ∈ range n, if c.testBit i then f i else 0 := sum_eq _ _
lemma sk_eq (k) (z : F) : sk k z = aeval z (sb E k) := by
  induction k with
  | zero => simp [sk, Nat.repeat, sb]
  | succ k ih => rw [sb, map_add, map_pow, ← ih, sq]; rfl
lemma Xn_XX {m e : ℕ} (h : e < 2 ^ m) : Xn E m e = XX E e := by
  have k : ∀ a b, a ≤ b → e < 2 ^ a → Xn E a e = Xn E b e := fun a b l h => prod_subset (range_mono l) fun i _ n => by
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by simpa using n)))]; rfl
  exact (k _ _ (le_max_left m e) h).trans (k _ _ (le_max_right m e) Nat.lt_two_pow_self).symm
lemma nov_eq (z : F) {n e} (h : e < 2 ^ n) : (nov z n)[e]! = aeval z (XX E e) := by
  rw [nov, (ten_ok _ _ n).2 e h, ← Xn_XX h, Xn, map_prod]
  exact prod_congr rfl fun b hb => by rw [tab_get _ (mem_range.1 hb), sk_eq, apply_ite (aeval z), map_one]
lemma pows_eq (a : F) {n j} (h : j < n) : (pows a n)[j]! = a ^ j := by
  have : ∀ k, let r := Nat.repeat (fun p : A × F => (p.1.push p.2, gf.mul p.2 a)) k (#[], 1)
      r.1.size = k ∧ r.2 = a ^ k ∧ ∀ j < k, r.1[j]! = a ^ j := fun k => by
    induction k with
    | zero => simp [Nat.repeat]
    | succ k ih =>
      obtain ⟨a1, a2, a3⟩ := ih
      refine ⟨by simp [Nat.repeat, a1], by rw [Nat.repeat, pow_succ, ← a2]; rfl, fun j l => ?_⟩
      rw [Nat.repeat, getElem!_pos _ _ (by simp [a1]; omega), Array.getElem_push]
      split
      · rw [← getElem!_pos, a3 j (by omega)]
      · rw [a2]; congr 1; omega
  exact (this n).2.2 j h
lemma deg4_iff (a : F) : deg4 a = true ↔ a ∈ Aset F := by simp [deg4, fq_eq, Aset]

variable [c : Fact (cOk = true)]
lemma cs : (∀ i < 32, BS[i]! ∈ S32) ∧ (∀ i < 28, CB[i]! ∈ S32 ∧ CB[i + 1]! * CB[i + 1]! + CB[i + 1]! = CB[i]!) ∧
    (∀ i < 128, ∀ j < 128, trm (DU[i]! * EB[j]!) = dl i j) ∧ (∀ i < 4, ∀ j < 4, trf (UA[i]! * KA[j]!) = dl i j) ∧
    (CB[0]! = 1 ∧ KA = nov et 2 ∧ DU.size = 128) ∧ deg4 et = true := by
  have := c.out
  simp only [cOk, Bool.and_eq_true, Nat.all_eq_finRange_all, List.all_eq_true, List.mem_finRange, true_imp_iff,
    decide_eq_true_eq, fq_eq, mul_one, ← mem32, Fin.forall_iff] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
lemma li_dual {k L I : Type} [Field k] [Field L] [Algebra k L] [Fintype I] [DecidableEq I] {u e : I → L}
    (h : ∀ i j, Algebra.trace k L (u i * e j) = if i = j then 1 else 0) : LinearIndependent k e :=
  Fintype.linearIndependent_iff.2 fun g z i => by
    simpa [mul_sum, h] using congrArg (fun a => Algebra.trace k L (u i * a)) z
lemma du (i j : Fin 128) : Algebra.trace (ZMod 2) F (DU[i.1]! * EB[j.1]!) = if i = j then 1 else 0 :=
  (algebraMap (ZMod 2) F).injective (by rw [tr2, cs.2.2.1 _ i.2 _ j.2]; simp [dl, Fin.ext_iff])
lemma EB_eq {i} (h : i < 128) : EB[i]! = KA[i / 32]! * BS[i % 32]! := tab_get _ h
lemma rk32 : finrank (ZMod 2) E = 32 := by
  classical
  refine le_antisymm ((Nat.pow_le_pow_iff_right one_lt_two).1 ?_) ?_
  · have e := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
    rw [ZMod.card] at e
    have g := FiniteField.X_pow_card_pow_sub_X_ne_zero E (p := 2) (n := 32) (by norm_num) one_lt_two
    rw [← e, ← FiniteField.X_pow_card_pow_sub_X_natDegree_eq E (p := 2) (n := 32) (by norm_num) one_lt_two]
    refine le_trans (card_le_card (t := (roots _).toFinset) fun a _ => ?_)
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
    rw [Multiset.mem_toFinset, mem_roots g, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact (algebraMap E F).injective ((map_pow _ _ _).trans (mem32.1 a.2))
  · have := (LinearIndependent.of_comp (IsScalarTower.toAlgHom (ZMod 2) E F).toLinearMap
      (v := fun i : Fin 32 => toE BS[i.1]!) (by
        convert (li_dual du).comp (Fin.castLE (show 32 ≤ 128 by omega)) (Fin.castLE_injective _) using 1
        funext i
        have := i.2
        show algebraMap E F _ = EB[i.1]!
        rw [toE_eq (cs.1 _ i.2), EB_eq (by omega), Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
        exact (one_mul _).symm)).fintype_card_le_finrank
    simpa using this
lemma rk4 : finrank E F = 4 := by
  have := Module.finrank_mul_finrank (ZMod 2) E F
  rw [rk32, rk128] at this; omega
lemma cardE : Nat.card E = 2 ^ 32 := by rw [Nat.card_eq_fintype_card, SampledLists.BuiltInstances.cardF rk32]
lemma trE (a : F) : algebraMap E F (Algebra.trace E F a) = trf a := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, rk4, cardE, trf, sum_eq]
  simp only [fq_eq, pow_mul]
lemma ua (i j : Fin 4) : Algebra.trace E F (UA[i.1]! * KA[j.1]!) = if i = j then 1 else 0 :=
  (algebraMap E F).injective (by rw [trE, cs.2.2.2.1 _ i.2 _ j.2]; simp [dl, Fin.ext_iff])
lemma prm_eq (a : F) : prm a = algebraMap E F (prj E UA[0]! a) :=
  (lin_eq (fun a b => by simp only [← trE, mul_add, map_add]) a).trans (trE _).symm
/-- bits of a symbol -/
noncomputable def bit1 : BitD (ZMod 2) F F (Fin 128) 7 where
  e := basisOfLinearIndependentOfCardEqFinrank (li_dual du) (by simp [rk128])
  es i := DU[i.1]!
  dual := by simpa using du
  fr := frobeniusEquiv F 2
  hfr a := by simp [frobenius_def]
  rk := rk128
/-- chunks of a symbol -/
noncomputable def bit2 : BitD E F F (Fin 4) 2 where
  e := basisOfLinearIndependentOfCardEqFinrank (li_dual ua) (by simp [rk4])
  es i := UA[i.1]!
  dual := by simpa using ua
  fr := iterateFrobeniusEquiv F 2 32
  hfr a := by rw [cardE]; exact iterateFrobeniusEquiv_def ..
  rk := rk4
lemma e1 (i) : bit1.e i = EB[i.1]! := by simp [bit1]
lemma e2 (i) : bit2.e i = KA[i.1]! := by simp [bit2]
lemma repr2 (a : F) (i) : bit2.e.repr a i = Algebra.trace E F (UA[i.1]! * a) := by
  conv_rhs => rw [← bit2.e.sum_repr a]
  simp only [mul_sum, mul_smul_comm, map_sum, map_smul, e2, ua]
  simp
lemma sv_mem (x) : sv x ∈ S32 := by
  rw [sv, svm, map_eq]
  exact sum_mem fun i h => by
    split
    exacts [cs.1 i (by simpa [BS] using h), zero_mem _]
lemma om_mem (x) : om x ∈ S32 := by
  rw [om, bitsum_eq]
  exact sum_mem fun i h => by
    split
    exacts [(cs.2.1 i (mem_range.1 h)).1, zero_mem _]
lemma om_inj : Set.InjOn om (Set.Iio (2 ^ 28)) := by
  have k : ∀ n ≤ 28, ∀ x < 2 ^ n, ∀ y < 2 ^ n, bitsum n x (CB[·]!) = bitsum n y (CB[·]!) → x = y := fun n => by
    induction n with
    | zero => omega
    | succ n ih =>
      intro l x hx y hy e
      let g : F →+ F := .mk' (fun a => a * a + a) fun a b => by
        have := CharTwo.add_self_eq_zero (a * b); linear_combination this
      have s : ∀ x, g (bitsum (n + 1) x (CB[·]!)) = bitsum n (x / 2) (CB[·]!) := fun x => by
        rw [bitsum_eq, bitsum_eq, map_sum, sum_range_succ', cs.2.2.2.2.1.1, apply_ite g,
          show g 1 = 0 by simp [g, CharTwo.add_self_eq_zero], map_zero, ite_self, add_zero]
        refine sum_congr rfl fun i h => ?_
        rw [Nat.testBit_succ, apply_ite g, map_zero, ← (cs.2.1 i (by have := mem_range.1 h; omega)).2]; rfl
      have h := ih (by omega) _ (by omega) _ (by omega) ((s x).symm.trans ((congrArg g e).trans (s y)))
      simp only [bitsum_eq, sum_range_succ', Nat.testBit_succ, h, add_right_inj, cs.2.2.2.2.1.1, Nat.testBit_zero,
        decide_eq_true_eq] at e
      split_ifs at e <;> first | omega | simp at e
  exact fun x a y b => k 28 le_rfl x a y b
end CommitFirst.ByteVerifier
