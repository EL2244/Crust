import Authority.ApprovalTables.TableWords
import Validator.ValidatorProofs.WordChecks
import Validator.ValidatorProofs.LeafBasis
import Join.FrobeniusParts
/-! Constants, Lagrange weights, traces, and the values of the true parts. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator.ApprovalWords
attribute [local irreducible] tab ByteValidator.sum ByteValidator.prod WT lagWith lagDen
theorem tab_mem {S : IntermediateField F2 F} {n} {f : ℕ → F} (h : ∀ i < n, f i ∈ S) (i : ℕ) : (tab n f)[i]! ∈ S := by
  rw [tab_get']; split; exacts [h _ ‹_›, S.zero_mem]
theorem up16 {x : F} (h : x ∈ Sub 8) : x ∈ Sub 16 := by
  rw [mem_Sub] at *; rw [show 2 ^ 16 = 2 ^ 8 * 2 ^ 8 from rfl, pow_mul, h, h]
theorem sy_mem (n) : sy n ∈ Sub 16 := span_mem ze_mem n
theorem sy_split (n) : sy n = span ZE 8 n + Y1 * span ZE 8 (n / 256) := by
  rw [sy, span_eq, span_eq, span_eq, show 16 = 8 + 8 from rfl, sum_range_add, mul_sum]
  exact congrArg _ (sum_congr rfl fun u m => by
    rw [mul_smul_comm, Y1, ze_mul8 (j := 1) (by decide) (mem_range.1 m), show 256 = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, add_comm u])
theorem sy_low {c} (h : c < 256) : sy c = span ZE 8 c := by rw [sy_split, Nat.div_eq_of_lt h]; simp [span_eq, b2]
theorem sy_mem8 {c} (h : c < 256) : sy c ∈ Sub 8 := sy_low h ▸ span_mem (a := ZE) (mem_chk (by decide +kernel)) c
theorem sy_two {a b} (ha : a < 256) (hb : b < 256) : sy (a + 256 * b) = sy a + Y1 * sy b := by
  rw [sy_split, sy_low ha, sy_low hb, show (a + 256 * b) / 256 = b by omega, span_eq, span_eq ZE 8 a]
  refine congrArg (· + _) (sum_congr rfl fun u m => ?_)
  rw [add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ ha, if_pos (mem_range.1 m)]
theorem S8_mem (c : ℕ) : S8[c]! ∈ Sub 8 := tab_mem (fun _ => sy_mem8) c
theorem s21 : sy 0x21 = ZE[0]! + ZE[5]! := by simp [sy_low, span_eq, sum_range_succ, b2, Nat.testBit_eq_decide_div_mod_eq]
theorem Y1_mem : Y1 ∈ Sub 16 := ze_mem 8 (by decide)
theorem Y1_eq : Y1 ^ 2 ^ 8 = y2 ∧ y2 * Y1 = 1 ∧ sy 0x21 ≠ 0 ∧ trB ZE[64]! + trB ZE[64]! ^ 2 ^ 16 = Y1 := by
  simp only [y2, s21, trB, Y1, Ne, ← F.toNat_inj.eq_iff, frob_eq, F.toNat_add, toNat_frob, F.toNat_mul, ZE, arr_get]
  decide +kernel
theorem y2_mem : y2 ∈ Sub 16 := add_mem Y1_mem (sy_mem _)
theorem CC_mem : CC ∈ Sub 8 := inv_mem (sy_mem8 (by decide))
theorem la_mem (j : ℕ) : la[j]! ∈ Sub 8 := tab_mem (fun _ _ => by
  rw [sum_eq]
  exact sum_mem fun v m => mul_mem (sy_mem8 (Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
    (Nat.mod_lt _ (by decide)))) (frob_eq _ _ ▸ pow_mem (inv_mem (sy_mem8 (mem_range.1 m))) _)) j
attribute [local irreducible] la S8 sy
theorem fi_eq {j} (h : j < 16) (x) : fi j x = x ^ 2 ^ ((128 - j) % 128) := by rw [fi, FI, tab_get _ h, app_frobT]
theorem fi_pow {j} (h : j < 16) (x) : fi j x ^ 2 ^ j = x := by
  rw [fi_eq h, ← pow_mul, ← pow_add]
  cases j
  · simp
  · rw [show (128 - (_ + 1)) % 128 + (_ + 1) = 128 by omega, ← F.card, FiniteField.pow_card]
theorem jq_lt (q) : jq q < 16 := by unfold jq; split <;> omega
/-! ## Bytes of lifts -/
theorem hi_add (a b) : hi (a + b) = hi a + hi b := by simp only [hi, frob_eq, add_pow_char_pow]; ring
theorem hi_mul {e} (h : e ∈ Sub 8) (a) : hi (e * a) = e * hi a := by simp only [hi, frob_eq, mul_pow, mem_Sub.1 h]; ring
theorem hi_Y1 : hi Y1 = 1 := by rw [hi, frob_eq, Y1_eq.1, y2, CharTwo.add_cancel_left, CC, inv_mul_cancel₀ Y1_eq.2.2.1]
theorem hi_low {e} (h : e ∈ Sub 8) : hi e = 0 := by rw [hi, frob_eq, mem_Sub.1 h, CharTwo.add_self_eq_zero, mul_zero]
theorem hi_pow (a : F) (j) : hi a ^ 2 ^ j = CC ^ 2 ^ j * (a ^ 2 ^ j + a ^ 2 ^ (8 + j)) := by
  rw [hi, frob_eq, mul_pow, add_pow_char_pow, ← pow_mul, ← pow_add]
theorem hi_mem {a} (h : a ∈ Sub 16) : hi a ∈ Sub 8 := by rw [mem_Sub, hi_pow, mem_Sub.1 h, mem_Sub.1 CC_mem, hi, frob_eq, add_comm]
theorem hi_two {a b} (ha : a ∈ Sub 8) (hb : b ∈ Sub 8) : hi (a + Y1 * b) = b ∧ hi (y2 * (a + Y1 * b)) = a := by
  rw [mul_add, ← mul_assoc, Y1_eq.2.1, y2, add_mul, mul_comm Y1, mul_comm Y1]
  simp only [hi_add, hi_mul ha, hi_mul hb, hi_Y1, hi_low ha, hi_low hb, hi_low (mul_mem (sy_mem8 (by decide : 0x21 < 256)) ha), one_mul]
  simp
theorem hi_lift {v b : V} (h : ∀ i : ℕ, hi v[i]! = b[i]!) (f) : hi (lift v f) = lift b f := by
  simp only [lift, lsum_map]
  induction f with
  | nil => exact hi_low (zero_mem _)
  | cons z f ih => simp only [List.map_cons, List.sum_cons, hi_add, ih, hi_mul (S8_mem _), h]
theorem lift_mem {v : V} (h : ∀ i : ℕ, v[i]! ∈ Sub 16) (f) : lift v f ∈ Sub 16 := by
  rw [lift, lsum_map]; exact list_sum_mem fun x m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact mul_mem (up16 (S8_mem _)) (h _)
theorem linv_mem {b} (h : b ∈ Sub 8) : linv b ∈ Sub 8 := by rw [linv, sum_eq]; exact sum_mem fun j _ => mul_mem (la_mem j) (frob_eq _ _ ▸ pow_mem h _)
theorem fold16 (κ : ℕ → F) (a : F) : ∑ j ∈ range 16, CC ^ 2 ^ (j % 8) * κ (j % 8) * a ^ 2 ^ j = ∑ j ∈ range 8, κ j * hi a ^ 2 ^ j := by
  rw [show 16 = 8 + 8 from rfl, sum_range_add, ← sum_add_distrib]
  exact sum_congr rfl fun j m => by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.1 m), hi_pow]; ring
theorem sum_ga (a : F) : ∑ j ∈ range 16, ga j * a ^ 2 ^ j = Y1 * linv (hi a) := by
  simp only [ga, frob_eq, linv, sum_eq, mul_sum, mul_assoc _ Y1, fold16 fun j => Y1 * la[j]!, mul_assoc Y1]
theorem sum_al {a : F} (h : a ∈ Sub 16) : ∑ j ∈ range 16, al j * a ^ 2 ^ j = linv (hi a) ^ 2 ^ 7 + Y1 * linv (hi a) ^ 2 ^ 1 := by
  have := fold16 (fun j => la[(j + 1) % 8]! ^ 2 ^ 7 + Y1 * la[(j + 7) % 8]! ^ 2 ^ 1) a
  have e : ∀ j, hi a ^ 2 ^ (8 + j) = hi a ^ 2 ^ j := fun j => by rw [pow_add, pow_mul, mem_Sub.1 (hi_mem h)]
  simp only [Nat.mod_add_mod] at this
  simp only [al, frob_eq, this, linv, sum_eq, sum_pow_char_pow, mul_pow, ← pow_mul, ← pow_add]
  rw [sum_range_succ' (fun j => la[j]! ^ 2 ^ 7 * hi a ^ 2 ^ (j + 7)) 7, sum_range_succ (fun j => la[j]! ^ 2 ^ 1 * hi a ^ 2 ^ (j + 1)) 7, e 0]
  simp only [show ∀ j, j + 1 + 7 = 8 + j from fun _ => by omega, e]
  generalize hi a = b
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceMod]
  ring
/-! ## Points -/
theorem pd_zero {M f} (h : PD M f) (s : Finset ℕ) (z : ∀ p ∈ s, p < 2 ^ 16 ∧ f (wt p) = 0) (c : M < #s) (x : F) : f x = 0 := by
  obtain ⟨P, d, e⟩ := h
  rw [← e, eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := fun p : s => wt p)
    (fun p q k => Subtype.ext (wt_inj (z _ p.2).1 (z _ q.2).1 k)) (fun p => (e _).trans (z _ p.2).2) (by simpa using d.trans_lt c), eval_zero]
theorem pd_eq {M f g} (h : PD M f) (k : PD M g) (s : Finset ℕ) (z : ∀ p ∈ s, p < 2 ^ 16 ∧ f (wt p) = g (wt p)) (c : M < #s) (x : F) : f x = g x :=
  CharTwo.add_eq_zero.1 (pd_zero (h.add k) s (fun p m => ⟨(z p m).1, CharTwo.add_eq_zero.2 (z p m).2⟩) c x)
theorem pd_sb (n) : PD (2 ^ n) (sb · n) := ⟨(sP n).map (algebraMap F2 F), natDegree_map_le.trans (sP_monic n).2.le, fun z => by
  rw [eval_map_algebraMap, ← sb_eq]⟩
theorem pd_X (i) : PD i fun x : F => aeval x (Xp i) := ⟨Xr F i, natDegree_map_le.trans (Xp_monic i).2.le, fun _ => eval_map_algebraMap _ _⟩
theorem pd_lg {n i M} {ρ : F → F} (hn : n ≤ 2 ^ 16) (l : i < n) (h : PD M ρ) : PD ((n - 1) * M) fun z => Lg wt n i (ρ z) :=
  (h.comp _).mono (by rw [Lagrange.natDegree_basis (wt_injOn hn) (mem_range.2 l), card_range])
theorem lg_at {n i j} (hn : n ≤ 2 ^ 16) (l : i < n) (k : j < n) : Lg wt n i (wt j) = if i = j then 1 else 0 := by
  unfold Lg; split
  exacts [‹i = j› ▸ Lagrange.eval_basis_self (wt_injOn hn) (mem_range.2 l), Lagrange.eval_basis_of_ne ‹_› (mem_range.2 k)]
theorem lag67 (y) {b} (h : b < 67) : (lagWith D67 y 67)[b]! = Lg wt 67 b y := by have := lag_get' y h; rw [lag] at this; rw [D67, this]; unfold Lg; congr
theorem lag67_size (y) : (lagWith D67 y 67).size = 67 := lag_size y 67
/-- The Lagrange weight of w(p) on its coset of 2^n points. -/
def el (n p : ℕ) (x : F) : F := ∏ b ∈ range n, (sb x b + (wt (p >>> b) + 1))
theorem pd_el (n p) : PD (2 ^ n - 1) (el n p) := (PD.prod (range n) fun b _ => (pd_sb b).add (PD.const _ _)).mono (Nat.geomSum_eq le_rfl n ▸ by simp)
theorem wt_odd (a) : wt (2 * a + 1) = wt (2 * a) + 1 := by rw [← Nat.xor_one_of_even (even_two_mul a), wt_xor, wt_one]
theorem el_at {p q} (h : q < 2 ^ 16) : ∀ n, p >>> n = q >>> n → el n p (wt q) = if p = q then 1 else 0
  | 0, e => (if_pos e).symm
  | n + 1, e => by
    rw [el, prod_range_succ, wt_sb h]
    by_cases k : p >>> n = q >>> n
    · rw [k, CharTwo.add_cancel_left, mul_one]; exact el_at h n k
    · rw [if_neg fun x => k (by rw [x])]
      rw [Nat.shiftRight_succ, Nat.shiftRight_succ] at e
      generalize p >>> n = a, q >>> n = b at *
      obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ : ∃ c, (a = 2 * c ∧ b = 2 * c + 1) ∨ (b = 2 * c ∧ a = 2 * c + 1) := ⟨a / 2, by omega⟩ <;>
        simp [wt_odd, CharTwo.add_self_eq_zero, add_assoc, CharTwo.add_cancel_left]
theorem lagx_get (x) : ∀ n (v : V) i, i < v.size * 2 ^ n → v.size * 2 ^ n ≤ 2 ^ 16 → (lagx x n v)[i]! = v[i >>> n]! * el n i x
  | 0, _, _, _, _ => (mul_one _).symm
  | n + 1, v, i, h, k => by
    have e : 2 * v.size * 2 ^ n = v.size * 2 ^ (n + 1) := by ring
    have l : i >>> n < 2 * v.size := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, e])
    have := Nat.le_mul_of_pos_right (2 * v.size) (Nat.two_pow_pos n)
    rw [lagx, lagx_get x n _ i (by rwa [tab_size, e]) (by rwa [tab_size, e]), tab_get _ l, tab_get _ (by omega), WT_get (by omega), el, el, prod_range_succ,
      Nat.shiftRight_succ]
    generalize i >>> n = a
    obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a
    · rw [if_neg (by omega), show 2 * c / 2 = c by omega]; ring
    · rw [if_pos (by omega), show (2 * c + 1) / 2 = c by omega, wt_odd, CharTwo.add_cancel_right]; ring
theorem lagv_get (r) {u} (h : u < 2144) : (lagv r)[u]! = Lg wt 2144 u r := by
  have l : u >>> 5 < 67 := by omega
  rw [lagv, lagx_get _ _ _ _ (by rwa [lag67_size]) (by rw [lag67_size]; decide), lag67 _ l]
  refine pd_eq ((pd_lg (by decide) l (pd_sb 5)).mul (pd_el 5 u)) (pd_lg (by decide) h PD.id') (range 2144) (fun p m => ?_) (by simp) r
  have := mem_range.1 m
  refine ⟨by omega, ?_⟩
  simp only [wt_sb (by omega : p < _), lg_at (by decide) h this, lg_at (by decide) l (by omega : p >>> 5 < _)]
  split
  · rw [el_at (by omega) 5 ‹_›, one_mul]
  · rw [zero_mul, if_neg (by omega)]
theorem Zy_eq (y) : Zy y = ∏ b ∈ range 67, (y + wt b) := by rw [Zy, prod_eq]; exact prod_congr rfl fun b m => by rw [WT_get (by have := mem_range.1 m; omega)]
theorem pd_Z : PD 2144 fun x => Zy (sb x 5) := by simp only [Zy_eq]; exact (PD.prod (range 67) fun b _ => (pd_sb 5).add (PD.const _ _)).mono (by simp)
theorem Zy_at {p} (h : p < 2 ^ 16) : Zy (wt p) = 0 ↔ p < 67 := by
  simp only [Zy_eq, prod_eq_zero_iff, mem_range, CharTwo.add_eq_zero]
  exact ⟨fun ⟨b, l, e⟩ => wt_inj h (by omega) e ▸ l, fun l => ⟨p, l, rfl⟩⟩
theorem Qv_eq (t r) : Qv t r = ∑ b ∈ range 67, Lg wt 67 b (sb r 5 + wt 128) * ∑ g ∈ range 32, t[2176 + 32 * b + g]! * aeval r (Xp g) := by
  rw [Qv, sum_eq, WT_get (by decide)]
  exact sum_congr rfl fun b m => by
    rw [lag67 _ (mem_range.1 m), dotAt_eq]; exact congrArg _ (sum_congr rfl fun g k => by rw [zero_add, Xt_get _ _ (mem_range.1 k), one_mul])
theorem pd_Q (t) : PD 2143 (Qv t) := funext (Qv_eq t) ▸ PD.sum _ fun b m => (pd_lg (by decide) (mem_range.1 m) ((pd_sb 5).add (PD.const _ _))).mul
  (PD.sum (n := 31) _ fun g k => ((PD.const 0 _).mul (pd_X g)).mono (by have := mem_range.1 k; omega))
/-! ## Traces -/
theorem tr16 (a : F) : (Algebra.trace B16 F a : B16) = trB a + trB a ^ 2 ^ 16 := by
  refine (FiniteField.algebraMap_trace_eq_sum_pow B16 F a).trans ?_
  rw [rank16, Nat.card_eq_fintype_card, card16, trB]
  simp only [frob_eq, add_pow_char_pow, sum_range_succ, sum_range_zero, ← pow_mul, ← pow_add, pow_zero, pow_one]
  norm_num; ring
theorem tr_Y41 : Algebra.trace B16 F Y41 = 1 := by
  rw [show Y41 = (⟨Y1, Y1_mem⟩ : B16)⁻¹ • ZE[64]! from mul_comm _ _, map_smul, show Algebra.trace B16 F ZE[64]! = ⟨Y1, Y1_mem⟩ from
    Subtype.ext ((tr16 _).trans Y1_eq.2.2.2)]
  exact inv_mul_cancel₀ fun e => by simpa [show Y1 = 0 from congrArg Subtype.val e] using Y1_eq.2.1
theorem rs_size (c) : (rs c).size = 4 := tab_size _ _
/-- The low three bits of the trace of r_s are s + 1. -/
theorem rs_tag (c) {s} (h : s < 4) (i : Fin 16) (l : i.1 < 3) : ze16.repr (Algebra.trace B16 F (rs c)[s]!) i = b2 ((s + 1).testBit i) := by
  rw [rs, tab_get _ h]
  simp only [frob_eq, ← tr16]
  erw [map_add, map_smul (Algebra.trace B16 F) (syB _) Y41]
  rw [tr_Y41, smul_eq_mul, mul_one, map_add, Finsupp.add_apply, ze16_repr, ze16_phiInv, show 8 = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, decide_eq_true l,
    Bool.true_and, Nat.testBit_xor, b2_xor, F.bit, if_pos (by omega), ubit, CharTwo.add_cancel_left]
theorem rs_apart (c) : LoggedLedger.ApprovalProof.Apart B16 fun s : Fin 4 => (rs c)[s.1]! := by
  have k := fun s : Fin 4 => And.intro (rs_tag c s.2 0 (by decide)) (And.intro (rs_tag c s.2 1 (by decide)) (rs_tag c s.2 2 (by decide)))
  refine LoggedLedger.ApprovalProof.apart_of_trace (e := 3) rank16 (fun s e => ?_) fun s s' (e : _ = _) => ?_
  · have := k s; simp only [e, map_zero, Finsupp.zero_apply] at this; clear k e; revert s; decide
  · have a := k s; have b := k s'; simp only [e, b.1, b.2.1, b.2.2] at a; clear k e b; revert s s'; decide
theorem lag_spec {G : Type} [Fintype G] (p : G ↪ B16) (g) : PD (Fintype.card G - 1) (LoggedLedger.ApprovalProof.lag (L := F) p g) ∧
    ∀ z, LoggedLedger.ApprovalProof.lag p g (p z : F) = if g = z then 1 else 0 := by
  refine ⟨⟨.map (algebraMap B16 F) _, natDegree_map_le.trans (Lagrange.natDegree_basis p.injective.injOn (mem_univ g)).le,
    fun z => eval_map_algebraMap _ _⟩, fun z => (aeval_algebraMap_apply F (p z) _).trans ?_⟩
  rw [coe_aeval_eq_eval]; split
  · rw [← ‹g = z›, Lagrange.eval_basis_self p.injective.injOn (mem_univ _), map_one]
  · rw [Lagrange.eval_basis_of_ne ‹_› (mem_univ _), map_zero]
/-- The pad gates are seen at the four points. -/
theorem pads_inj (c) {x y : ℕ → F} (hx : ∀ a, x a ∈ Sub 16) (hy : ∀ a, y a ∈ Sub 16) (h : ∀ s < 4, ∑ a ∈ range 32, (lagv (rs c)[s]!)[2112 + a]! * x a =
    ∑ a ∈ range 32, (lagv (rs c)[s]!)[2112 + a]! * y a) {a} (l : a < 32) : x a = y a := by
  let p : Fin 2112 ⊕ Fin 32 ↪ B16 := finSumFinEquiv.toEmbedding.trans ⟨fun i => wtB i, fun i j e => Fin.ext (wt_inj (by omega) (by omega) (congrArg Subtype.val e))⟩
  have e : ∀ (g : Fin 32) r, LoggedLedger.ApprovalProof.lag p (.inr g) r = (lagv r)[2112 + g.1]! := fun g r => by
    rw [lagv_get _ (by omega)]
    refine pd_eq (M := 2143) ((lag_spec p _).1.mono (by simp)) (pd_lg (n := 2144) (by decide) (by omega) PD.id') (range 2144) (fun q m => ?_) (by simp) r
    have := mem_range.1 m
    obtain ⟨z, rfl⟩ : ∃ z : Fin 2112 ⊕ Fin 32, (finSumFinEquiv z).1 = q := ⟨finSumFinEquiv.symm ⟨q, this⟩, by simp⟩
    rw [lg_at (by decide) (by omega) this]
    exact ⟨by omega, ((lag_spec p _).2 z).trans (by congr 1; exact propext ⟨fun k => k ▸ rfl, fun u => finSumFinEquiv.injective (Fin.ext u)⟩)⟩
  refine congrArg Subtype.val (congrFun ((LoggedLedger.ApprovalProof.cauchy p (by rw [rank16]; decide) (by rw [rank16]; rfl) (rs_apart c)).1
    (a₁ := fun g => ⟨x g, hx g⟩) (a₂ := fun g => ⟨y g, hy g⟩) (funext fun s => ?_)) ⟨a, l⟩)
  have := h s s.2
  simp only [sum_range, mul_comm (lagv _)[_]!] at this
  simp only [e]; exact this
/-! ## Values -/
variable (T : ApTab) {t : V} (ht : ∀ g : ℕ, t[g]! ∈ Sub 16)
theorem xts_get (i : ℕ) : (xts T t)[i]! = lift (vts t) T.forms[i]! := by
  by_cases h : i < T.forms.size
  · exact get_map _ h
  · rw [get_ge (by simpa [xts] using h), getElem!_neg T.forms i h]; rfl
theorem parts_pow {r : V} (hr : r.size = 4) {s q} (h : s < 4) (l : q < 34) :
    (parts T t r)[34 * s + q]! ^ 2 ^ jq q = raw T t (vts t) (xts T t) r[s]! (lagv r[s]!) q := by
  rw [parts, tab_get _ (by omega), show (34 * s + q) % 34 = q by omega, show (34 * s + q) / 34 = s by omega, fi_pow (jq_lt _), get_map _ (by omega)]
theorem dot_g (L : V) (f g : ℕ → F) : dot L (tab 2144 fun u => if u < 2112 then f u else g (u - 2112)) 2144 =
    ∑ a ∈ range 32, L[2112 + a]! * g a + ∑ u ∈ range 2112, L[u]! * f u := by
  rw [dot_eq, show 2144 = 2112 + 32 from rfl, sum_range_add, add_comm]
  congr 1 <;> refine sum_congr rfl fun u m => ?_ <;> have := mem_range.1 m <;> rw [tab_get _ (by omega)]
  exacts [by rw [if_neg (by omega), Nat.add_sub_cancel_left], by rw [if_pos this]]
include ht
theorem vts_mem (i : ℕ) : (vts t)[i]! ∈ Sub 16 := tab_mem (fun i _ => by split_ifs; exacts [ht _, mul_mem y2_mem (ht _), Y1_mem]) i
theorem xts_mem (i : ℕ) : (xts T t)[i]! ∈ Sub 16 := xts_get T i ▸ lift_mem (vts_mem ht) _
theorem pad_mem (q a) : pad t q a ∈ Sub 16 := by rw [pad, frob_eq]; exact pow_mem (ht _) _
theorem pads_mem (o n a) : pads t o n a ∈ Sub 16 := by rw [pads, sum_eq]; exact sum_mem fun _ _ => pad_mem ht _ _
theorem g_mem (u : ℕ) : (gX T t)[u]! ∈ Sub 16 ∧ (gB t)[u]! ∈ Sub 16 ∧ (gC T t)[u]! ∈ Sub 16 := by
  have x := fun u => up16 (hi_mem (xts_mem T ht u))
  have y := fun u => up16 (linv_mem (hi_mem (vts_mem ht u)))
  refine ⟨tab_mem (fun u _ => ?_) u, tab_mem (fun u _ => ?_) u, tab_mem (fun u _ => ?_) u⟩ <;> split <;> try simp only [frob_eq]
  exacts [x u, pads_mem ht .., add_mem (pow_mem (y u) _) (mul_mem Y1_mem (pow_mem (y u) _)), pads_mem ht ..,
    add_mem (pow_mem (x u) _) (mul_mem Y1_mem (y u)), pads_mem ht ..]
/-- **True parts** give X(r), B(r) and (C + Z Q)(r) + the claims, on any cells. -/
theorem vals {r : V} (hr : r.size = 4) {s} (h : s < 4) : let p := parts T t r; let L := lagv r[s]!
    up p s 0 2 = dot L (gX T t) 2144 ∧ up p s 2 16 = dot L (gB t) 2144 ∧ up p s 18 16 = dot L (gC T t) 2144 + Zy (sb r[s]! 5) * Qv t r[s]! +
      ∑ i ∈ range T.cl.size, rho r[s]! T.cl[i]! * (mu T i * ∑ k ∈ range 16, ZE[8 * k]! * hi (xts T t)[2112 + 16 * i + k]!) := by
  intro p L
  have u : ∀ o n, o + n ≤ 34 → up p s o n = ∑ j ∈ range n, raw T t (vts t) (xts T t) r[s]! L (o + j) := fun o n l => by
    rw [up, sum_eq]; exact sum_congr rfl fun j m => by rw [frob_eq, parts_pow T hr h (by have := mem_range.1 m; omega)]
  have w : ∀ (o n) (f : ℕ → F) (y : F), ∑ j ∈ range n, f j = y → ∑ j ∈ range n, (∑ a ∈ range 32, L[2112 + a]! * pad t (o + j) a + f j) =
      ∑ a ∈ range 32, L[2112 + a]! * pads t o n a + y := fun o n f y e => by simp only [sum_add_distrib, e, pads, sum_eq, mul_sum]; rw [sum_comm]
  have c : ∀ (κ : ℕ → F) (a : V), ∑ j ∈ range 16, κ j * ∑ u ∈ range 2112, L[u]! * a[u]! ^ 2 ^ j =
      ∑ u ∈ range 2112, L[u]! * ∑ j ∈ range 16, κ j * a[u]! ^ 2 ^ j := fun κ a => by simp only [mul_sum, mul_left_comm (κ _)]; rw [sum_comm]
  rw [u 0 2 (by decide), u 2 16 (by decide), u 18 16 (by decide), gX, gB, gC, dot_g, dot_g, dot_g, add_assoc, add_assoc]
  simp only [raw, sum_eq, frob_eq]
  refine ⟨w _ _ _ _ ?_, w _ _ _ _ ?_, w _ _ _ _ ?_⟩
  · simp only [sum_range_succ _ 1, sum_range_one, jq, hi, frob_eq, mul_add, sum_add_distrib, mul_sum, mul_left_comm CC]; simp
  · simp only [← sum_al (vts_mem ht _), ← c]
    exact sum_congr rfl fun j m => by
      have := mem_range.1 m; rw [if_neg (by omega), if_pos (by omega), show jq (2 + j) = j by unfold jq; split <;> omega]
  · rw [sum_congr rfl fun j m => by
      have := mem_range.1 m; rw [if_neg (by omega), if_neg (by omega), show jq (18 + j) = j by unfold jq; split <;> omega]]
    simp only [sum_add_distrib, c, sum_ga, mul_add, hi_pow, ← sum_filter]
    rw [show filter (· % 8 = 7) (range 16) = {7, 15} by decide, show filter (· % 8 = 0) (range 16) = {0, 8} by decide,
      show filter (· = 0) (range 16) = {0} by decide, sum_pair (by decide), sum_pair (by decide), sum_singleton]
    simp only [hi, frob_eq, mul_add, sum_add_distrib, mul_sum, mul_left_comm (CC ^ _), mul_left_comm CC, mul_assoc, pow_zero, pow_one]
    ring
end ByteValidator.ApprovalWords
