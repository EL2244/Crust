import CommitFirst.KernelConstantRuns
/-! cOk = true. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option maxRecDepth 100000
open Finset
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F)
open TerminalVerifier.F (ofNat bit_ofNat)
open SampledLists (fc fc_eq allN allN_spec)
attribute [local irreducible] cb eb dn iv0 hs rwN gaussN TerminalVerifier.Ext.gauss nm sqN trN xN' gN
lemma n_d (i j) : ofNat (dN i j) = dl i j := by unfold dN dl; split <;> rfl
lemma n_tr : ∀ n a r, ofNat (trN n a r) = ofNat r + ∑ i ∈ range n, ofNat a ^ 2 ^ i
  | 0, _, _ => by simp [trN]
  | n + 1, a, r => by
    have := n_tr n (nm a a) (r ^^^ a)
    simp only [trN, fc_eq] at this ⊢
    rw [Nat.xor_eq, this, n_xor, n_mul, sum_range_succ']
    simp only [← sq, ← pow_mul, ← pow_succ']; ring
lemma tr_add (a b) : trm (a + b) = trm a + trm b := by simp only [trm_eq, add_pow_char_pow, sum_add_distrib]
lemma tr_pow {c} (m : c < 128) : trm (.pow2 c) = dl c 121 + dl c 127 := by
  have z : ∀ a : F, trm (a ^ 2 ^ 1) = trm a := fun a => by
    have := (sum_range_succ (fun i => a ^ 2 ^ i) 128).symm.trans (sum_range_succ' _ _)
    simp only [trm_eq, ← pow_mul, ← pow_add, add_comm 1]
    rw [pw128, pow_zero, pow_one] at this; exact (add_right_cancel this).symm
  rw [← n_pow m, ← beq_iff_eq.1 (allN_spec kTrace.2 c m), n_xor, n_xor, n_sq, tr_add, tr_add, z, CharTwo.add_self_eq_zero, zero_add, trm_eq]
  split <;> rename_i h
  · rw [← zero_add (∑ _ ∈ _, _), show (0 : F) + _ = _ from (n_tr 128 _ 0).symm, kTrace.1]
    rcases h with rfl | rfl <;> rfl
  · simp [dl, not_or.1 h, show ofNat 0 = 0 from rfl]
lemma n_t (a) : trm (ofNat a) = ofNat (tN a) ∧ (tN a = 0 ∨ tN a = 1) := by
  have b : ∀ c < 128, (if (ofNat a).bit c then (1 : F) else 0) = ofNat (a / 2 ^ c % 2) := fun c h => by
    rw [bit_ofNat _ h, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ c) with h | h <;> rw [h] <;> rfl
  rw [tN]
  refine ⟨?_, by rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ 121) with h | h <;> rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ 127) with g | g <;> rw [h, g] <;> decide⟩
  rw [← lin_eq (f := trm) tr_add, lin, map_eq, tab_size, Nat.xor_eq, n_xor, ← b _ (by omega), ← b _ (by omega),
    sum_congr rfl (g := fun c => (if c = 121 then if (ofNat a).bit c then 1 else 0 else 0) + if c = 127 then if (ofNat a).bit c then 1 else 0 else 0) fun c m => by
      have m := mem_range.1 m
      rw [tab_get _ m, tr_pow m]
      split <;> simp [dl]]
  simp [sum_add_distrib]
lemma n_tf (a) : trf (ofNat a) = ofNat (tf a) := by
  simp only [trf, sum_eq, fq_eq, tf, fc_eq, n_xor, n_sq, sum_range_succ, sum_range_zero, zero_add, ← pow_mul, ← pow_add, mul_zero, pow_zero, pow_one]
lemma n_col : ∀ n a, ∀ c < n, c < 128 → trm (.pow2 c * ofNat a) = if (colN n a).testBit c then 1 else 0
  | n + 1, a, c, h, l => by
    rw [show colN (n + 1) a = tN a + 2 * colN n (mxN a) from fc_eq a fun a => tN a + 2 * colN n (mxN a)]
    have := n_t a
    cases c with
    | zero => rw [show TerminalVerifier.F.pow2 0 = 1 from rfl, one_mul, this.1]; rcases this.2 with h | h <;> simp [h] <;> rfl
    | succ c =>
      rw [Nat.testBit_succ, show (tN a + 2 * colN n (mxN a)) / 2 = colN n (mxN a) by omega, ← n_col n _ c (by omega) (by omega)]
      exact congrArg _ (i_i (by rw [i_m, i_m, n_mx, i_pow2 l, i_pow2 (show c < 128 by omega)]; ring))
lemma x_bit (f j) : ∀ n, (if (xN' f n).testBit j then (1 : F) else 0) = ∑ c ∈ range n, if (f c).testBit j then 1 else 0
  | 0 => by simp [xN']
  | n + 1 => by
    rw [sum_range_succ, ← x_bit f j n, show xN' f (n + 1) = xN' f n ^^^ f n by unfold xN'; rfl, Nat.testBit_xor]
    cases (xN' f n).testBit j <;> cases (f n).testBit j <;> simp [CharTwo.add_self_eq_zero]
lemma cb_eq : ∀ i < 32, CB[i]! = ofNat (gN cb i) := fun i h => by
  have k := kGauss
  rw [fc_eq, Bool.toNat_eq_one] at k
  rw [CB, gauss_n (f := fun k => if k = 0 then 2 ^ 121 else sqN 1 (2 ^ k) ^^^ 2 ^ k) fun k l => by
    split; exacts [(n_pow (by omega)).symm, by rw [n_xor, n_sq, n_pow l, fr_pow]]]
  refine ((TerminalVerifier.FieldLiftQuotients.iter_get _ _ 0 32).2.2 i h).trans ?_
  induction i with
  | zero => rw [kCantor.2.2.1]; rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), map_eq, tab_size, ← beq_iff_eq.1 (allN_spec k i (by omega)), n_sum]
    exact sum_congr rfl fun c m => by rw [bit_ofNat _ (mem_range.1 m), tab_get _ (mem_range.1 m)]; split <;> rfl
lemma eb_eq : ∀ i < 128, EB[i]! = ofNat (gN eb i) := fun i h => by
  rw [EB, tab_get _ h, BS, tab_get _ (by omega), ← beq_iff_eq.1 (allN_spec kaTab i h), n_mul, kCantor.2.2.2.2.2 _ (by omega)]
  split; exacts [by rw [cb_eq _ (by omega)], by rw [n_mul, cb_eq _ (by omega), cb_eq _ (by omega)]]
lemma rw_eq {c j} (m : c < 128) (l : j < 128) : trm (.pow2 c * EB[j]!) = if (gN rwN c).testBit j then 1 else 0 := by
  have k := allN_spec kCols j l
  rw [beq_iff_eq, fc_eq, Bool.toNat_eq_one] at k
  rw [eb_eq j l, n_col 128 _ c m m, beq_iff_eq.1 (allN_spec k c m)]
lemma du_eq : DU.size = 128 ∧ ∀ i < 128, DU[i]! = ofNat (gN dn i) := by
  have k := kRows
  rw [fc_eq, Bool.toNat_eq_one] at k
  rw [DU, gauss_n (f := gN rwN) fun i l => by
    rw [sum_eq, bits_eq (ofNat _)]
    refine sum_congr rfl fun j m => ?_
    rw [rw_eq l (mem_range.1 m), bit_ofNat _ (mem_range.1 m)]
    cases (gN rwN i).testBit j <;> simp]
  exact ⟨tab_size _ _, fun i h => by rw [tab_get _ h, beq_iff_eq.1 (allN_spec k i h)]⟩
theorem cOk_true : cOk = true := by
  obtain ⟨a, b, c, d, e, f⟩ := kCantor
  have a : ∀ i < 28, CB[i]! ^ 2 ^ (32 * 1) = CB[i]! ∧ sk 1 CB[i + 1]! = CB[i]! := fun i h => by
    have := allN_spec a i h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    rw [cb_eq i (by omega), cb_eq _ (by omega), ← n_sq, this.1]
    exact ⟨rfl, by rw [← this.2, n_xor, n_sq, pow_one, sq]; rfl⟩
  simp only [cOk, Bool.and_eq_true, TerminalVerifier.FieldLiftQuotients.nall, decide_eq_true_eq, fq_eq, deg4]
  refine ⟨⟨⟨⟨fun i h => ?_, a⟩, fun i h j l => ?_⟩, fun i h j l => ?_⟩, ⟨by rw [cb_eq 0 (by omega), c]; rfl, d, du_eq.1⟩, by rwa [n_sq] at e⟩
  · rw [BS, tab_get _ h]
    split; exacts [(a i (by omega)).1, by rw [mul_pow, (a _ (by omega)).1, (a _ (by omega)).1]]
  · rw [du_eq.2 i h, bits_eq (ofNat _), sum_mul, show trm _ = _ from map_sum (AddMonoidHom.mk' trm tr_add) _ _,
      show dl i j = if (2 ^ i).testBit j then 1 else 0 by simp [dl, Nat.testBit_two_pow], ← beq_iff_eq.1 (allN_spec kDual i h), x_bit]
    refine sum_congr rfl fun c m => ?_
    rw [bit_ofNat _ (mem_range.1 m)]
    split; exacts [rw_eq (mem_range.1 m) l, by rw [zero_mul, map_zero]; simp]
  · rw [UA, tab_get _ h, du_eq.2 _ (by omega), du_eq.2 _ (by omega), n_tf, inv_eq_of_mul_eq_one_right (b := ofNat iv0) (by rw [← n_mul, b]; rfl), f j l,
      ← n_mul, ← n_mul, n_tf, beq_iff_eq.1 (allN_spec (allN_spec kIv i h) j l), n_d]
instance : Fact (cOk = true) := ⟨cOk_true⟩
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.cOk_true
