import NextBlock.Proofs.SwitchStepWords
import Acceptance.AcceptanceProofs.Top
/-! The fourth step, switch and first table fit. -/
open Finset Module
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator.SealLevels
open PP _root_.Seal
open SealFront (ml_mle ml_const ml_add ml_apply)
theorem ft_switch : ∀ m e (s : V) v, e * 2 ^ m = 128 → v = BlockRowFolds.tot (2 ^ e) (2 ^ m) (s[·]!) →
    Ft (fun o sg => o.1 = sg ∧ o.2 = ∑ i ∈ range (2 ^ m), sg[i]! * s[i]!) (switch m e v) (swP m e s) (17 * m)
  | 0, e, s, v, _, h => .pure ⟨rfl, by simp [h, BlockRowFolds.tot]⟩
  | m + 1, e, s, v, l, h => by
    have f := iterateFrobenius_def (R := F) 2 e
    rw [switch, swP]
    refine .send' rfl (show 1 + (16 + (17 * m + 0)) ≤ _ by omega) (.round (by decide) fun x _ _ => (ft_switch m (e * 2) _ _ (by rw [mul_assoc, ← pow_succ', l]) ?_).bind
      fun a b ⟨p, q⟩ => .pure ⟨by rw [p], q.trans ?_⟩)
    · have t : ∀ {u w : ℕ → F}, (∀ i < 2 ^ m, u i = w i) → BlockRowFolds.tot (2 ^ (e * 2)) (2 ^ m) u = BlockRowFolds.tot ((2 ^ e) ^ 2) (2 ^ m) w := fun k =>
        sum_congr rfl fun i n => by rw [k i (mem_range.1 n), pow_mul]
      rw [t fun i n => by rw [tab_get _ n, frob_eq, pow_mul, pow_succ'], BlockRowFolds.BlockRowProofs.step _ f fun a => by rw [← pow_mul, ← pow_succ', l, ← F.card, FiniteField.pow_card],
        h, pow_succ', BlockRowFolds.BlockRowProofs.split _ f, show (#[ByteValidator.sum (2 ^ m) fun i => s[2 * i + 1]!.frob (e * 2 * i)] : V)[0]! = BlockRowFolds.tot ((2 ^ e) ^ 2) (2 ^ m) fun i => s[2 * i + 1]! from
          (sum_eq ..).trans (sum_congr rfl fun i _ => by rw [frob_eq, pow_mul, pow_mul]), frob_eq, CharTwo.add_cancel_right]
    · rw [pow_succ' 2 m, BlockRowFolds.BlockRowProofs.sum_two]
      refine sum_congr rfl fun i n => ?_
      have := mem_range.1 n
      rw [tab_get _ this, tab_get _ (by omega), tab_get _ (by omega), if_pos (by omega), if_neg (by omega), show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]
      ring
variable {E : Ent} {R : ℕ} (h : E.Shape) (w : E.lv0.w ≤ 2 ^ R) {In : ℕ → St}
theorem back_at {s n} (u : n < 1600) (q : rho E s n < 2 ^ R) : let x := 2 ^ R * ion E s n + rho E s n
    cellOf E.g R x % 200 = n / 8 ∧ runOf E.g R E.lv0.k x = s / 16 := by
  have g := Nat.mod_lt (cel E s n) (Nat.two_pow_pos E.g)
  dsimp only
  rw [runOf, cellOf, mod_of q, div_of q, ion, mod_of g, div_of g, rho, Nat.div_add_mod, cel, div_of (by omega), mod_of (by omega), Nat.div_add_mod]
  exact ⟨rfl, rfl⟩
theorem at_lt {a b i r : ℕ} (u : r < a) (v : i < b) : a * i + r < a * b := (Nat.add_lt_add_left u _).trans_le (Nat.mul_le_mul_left _ v)
include h w
theorem table_ok : let T := tableOf (toE E) R In; (T.size = 2 ^ R * E.lv0.k ∧ ∀ x, E.lv0.w ≤ x % 2 ^ R → T[x]! = 0) ∧ ∀ s n, rho E s (eno n) < E.lv0.w ∧ ion E s (eno n) < E.lv0.k →
    tfB.repr T[2 ^ R * ion E s (eno n) + rho E s (eno n)]! (jno s (eno n)) = bits (mid (In s) 3) n := by
  rw [tableOf, show (toE E).ins.headD (toE E).top = toX E.lv0 from head_eq _ _]
  refine ⟨⟨tab_size .., fun x u => by rw [tab_get']; split; exacts [if_neg u.not_gt, rfl]⟩, fun s n q => ?_⟩
  have r := q.1.trans_le w
  have b := back_at (eno_lt n) r
  have u := n.2.2.2
  rw [show (toX E.lv0).k = E.lv0.k from rfl, tab_get _ (at_lt r q.2), if_pos (by rw [mod_of r]; exact q.1)]
  erw [b.1, b.2]
  simp only [sum_eq, sum_range, ← tfB_apply, ← b2_smul, Basis.repr_sum_self, jno]
  rw [tab_get _ (by omega), show 16 * (s / 16) + (8 * (s % 16) + eno n % 8) / 8 = s by omega, ptab_eq, ite_congr rfl (fun k => tab_get _ k) fun _ => rfl, ite_self,
    show 8 * (eno n / 8) / 64 = lno n by unfold eno; omega, show 8 * (eno n / 8) % 64 + (8 * (s % 16) + eno n % 8) % 8 = n.2.2 by unfold eno; omega]; rfl
theorem wsum (c : V × V) (G : ℕ → ℕ → F) : ∑ x ∈ range (2 ^ R * E.lv0.k), wAt (toE E) R E.lv0.k c x * G (x % 2 ^ R) (x / 2 ^ R) =
    ∑ s ∈ range (E.J / 16), ∑ n ∈ range 200, c.1[n]! * c.2[s]! * G (rho E (16 * s) (8 * n)) (ion E (16 * s) (8 * n)) := by
  have p := fun (z : ℕ × ℕ) (m : z ∈ range (E.J / 16) ×ˢ range 200) => place_lt h (s := 16 * z.1) (n := 8 * z.2) (by simp at m; omega) (by simp at m; omega)
  have b := fun z m => back_at (s := 16 * z.1) (n := 8 * z.2) (by simp at m; omega) ((p z m).1.trans_le w)
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 8), Nat.mul_div_cancel_left _ (by decide : 0 < 16)] at b
  have k : ∀ x < 2 ^ R * E.lv0.k, rho E (16 * runOf E.g R E.lv0.k x) (8 * (cellOf E.g R x % 200)) = x % 2 ^ R ∧ ion E (16 * runOf E.g R E.lv0.k x) (8 * (cellOf E.g R x % 200)) = x / 2 ^ R := fun x l => by
    have g := Nat.mod_lt (x / 2 ^ R) (Nat.two_pow_pos E.g)
    have : x / 2 ^ R / 2 ^ E.g < E.lv0.k / 2 ^ E.g := Nat.div_lt_div_of_lt_of_dvd ((pow_dvd_pow 2 h.2.1.2.2.1).mul_right _) (Nat.div_lt_of_lt_mul l)
    rw [rho, ion, cel, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide), runOf, div_of this, mod_of this, Nat.div_add_mod, cellOf, div_of g, mod_of g, Nat.div_add_mod]
    exact ⟨rfl, rfl⟩
  simp only [wAt, ite_mul, zero_mul]
  rw [← sum_filter, ← sum_product', show (toE E).g = E.g from rfl, show (toE E).J = E.J from rfl]
  refine sum_nbij' (fun x => (runOf E.g R E.lv0.k x, cellOf E.g R x % 200)) (fun z => 2 ^ R * ion E (16 * z.1) (8 * z.2) + rho E (16 * z.1) (8 * z.2))
    (fun x m => mem_product.2 ⟨mem_range.2 (mem_filter.1 m).2, mem_range.2 (Nat.mod_lt _ (by decide))⟩)
    (fun z m => mem_filter.2 ⟨mem_range.2 (at_lt ((p z m).1.trans_le w) (p z m).2), (b z m).2.trans_lt (mem_range.1 (mem_product.1 m).1)⟩) (fun x m => ?_) (fun z m => Prod.ext (b z m).2 (b z m).1) fun x m => ?_
  all_goals have := k x (mem_range.1 (mem_filter.1 m).1); rw [this.1, this.2]
  exact Nat.div_add_mod ..
theorem wconj (r U : V) (u : U.size = 1600) (e) (G : ℕ → ℕ → F) : ∑ x ∈ range (2 ^ R * E.lv0.k), wAt (toE E) R E.lv0.k
    (conjW E.J U (eqt (r[·]!) 1 4) (eqt (fun b => r[4 + b]!) 1 (lg E.J - 4)) e) x * G (x % 2 ^ R) (x / 2 ^ R) =
    ∑ s ∈ range E.J, ∑ n ∈ range 1600, DB[8 * (s % 16) + n % 8]! * (eqN (r[·]!) (lg E.J) s * U[n]!) ^ 2 ^ e * G (rho E s n) (ion E s n) := by
  rw [wsum h w]
  obtain ⟨J, j⟩ := h.1.1
  have := h.1.2.1
  obtain ⟨l, e2⟩ : ∃ l, lg E.J = 4 + l := Nat.exists_eq_add_of_le (by
    rw [← Nat.pow_le_pow_iff_right one_lt_two]; have := lt_lg (show 15 < E.J by omega); omega)
  have d : E.J / 16 = J := by omega
  rw [show range E.J = range (16 * J) by rw [j], sum_mul_range, conjW, d, e2, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun x k => ?_
  rw [mem_range] at k
  have : x < 2 ^ l := by have := lt_lg (show 16 * x < E.J by omega); rw [e2, pow_add] at this; omega
  rw [sum_comm, show 1600 = 8 * 200 from rfl, sum_mul_range]
  refine sum_congr rfl fun i m => ?_
  rw [mem_range] at m
  dsimp only
  rw [tab_get _ m, tab_get _ k, eqt_N _ this, dotAt_eq, sum_mul, sum_mul]
  refine sum_congr rfl fun b n => ?_
  rw [mem_range] at n
  rw [zero_add, tab_get _ n, sum_eq, sum_mul, sum_mul, sum_mul, get_map _ (by omega)]
  refine sum_congr rfl fun v o => ?_
  rw [mem_range] at o
  simp only [rho, ion, cel, frob_eq, pw_get, eqN_add, show 2 ^ 4 = 16 from rfl, mod_of o, div_of o, mod_of n, div_of n, eqt_N (n := 4) _ o,
    Nat.mul_div_cancel_left _ (by decide : 0 < 8), Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
  ring
theorem ft_first (p : ∀ s, E.J ≤ s → In s = padIn) {a : Front} (x : ∃ o : ((Fin (lg E.J) → F) × Dual F (KN ⊕ KN → F)) × F, a.Is o ∧
    o.2 = o.1.2 (mle (fun c => Seal.up F (ioB (In (Nat.ofBits c)))) o.1.1)) : let T := tableOf (toE E) R In
    Ft (TC R E.lv0.lm E.lv0.k T) (first (toE E) a) (firstP (toE E) R In T a) 4600 := by
  intro T
  have t := (table_ok h w (In := In)).2
  have l21 : lg E.J ≤ 21 := lg_eq _ ▸ (Nat.clog_le_iff_le_pow one_lt_two).2 h.1.2.2
  obtain ⟨o, i, x⟩ := x
  obtain ⟨h1, h2, h3⟩ := Has.of i
  rw [first, firstP, show (toE E).ins.headD (toE E).top = toX E.lv0 from head_eq _ _, show (toE E).J = E.J from rfl, show (toX E.lv0).k = E.lv0.k from rfl]
  simp only [ptab_eq]
  refine ((ft_tower 4 le_rfl a ⟨by simp [h2], ?_⟩).along (m := 17 * 7 + 0) fun b _ ⟨s, v⟩ => ?_).le (by omega)
  · rw [h1, x, ← ml_mle (ξ := o.1.1) (by simp [h2]) fun i => by simp [h2], mle, mle, map_sum]
    exact sum_congr rfl fun c _ => by rw [map_smul, h3, tab_get _ (Nat.ofBits_lt_two_pow c), ioB, perm_st]; rfl
  have k := wconj h w b.r (vadd b.UF b.UB 1600) (tab_size ..)
  have k' := fun e => k e fun r I => T[2 ^ R * I + r]!
  simp only [Nat.div_add_mod] at k'
  have W : ∀ (sg : V) (G : ℕ → F), ∑ x ∈ range (2 ^ R * E.lv0.k), (tab (2 ^ R * E.lv0.k) fun x => ByteValidator.sum 128 fun i => sg[i]! * wAt (toE E) R E.lv0.k (tab 128 fun i => conjW E.J (vadd b.UF b.UB 1600)
      (eqt (b.r[·]!) 1 4) (eqt (fun j => b.r[4 + j]!) 1 (lg E.J - 4)) (128 - i))[i]! x)[x]! * G x = ∑ i ∈ range 128, sg[i]! * ∑ x ∈ range (2 ^ R * E.lv0.k), wAt (toE E) R E.lv0.k
      (conjW E.J (vadd b.UF b.UB 1600) (eqt (b.r[·]!) 1 4) (eqt (fun j => b.r[4 + j]!) 1 (lg E.J - 4)) (128 - i)) x * G x := fun sg G => by
    rw [sum_congr rfl fun x m => by rw [tab_get _ (mem_range.1 m), sum_eq, sum_mul], sum_comm]
    exact sum_congr rfl fun i m => by simp only [tab_get _ (mem_range.1 m), mul_sum, mul_assoc]
  refine (ft_switch 7 1 _ _ rfl ?_).bind fun c sg ⟨e, y⟩ => .pure ⟨tab_size .., y.trans (Eq.trans (sum_congr rfl fun i m => ?_) (W ..).symm), fun eY y g => ?_⟩
  · have := BlockRowFolds.BlockRowProofs.switch_identity tfB (fun j => DB[j.1]!) (fun j j' => by convert tfB_dual j j') (X := Fin E.J × KN)
      (fun j z => if j = jno z.1 (eno z.2) then eqN (b.r[·]!) (lg E.J) z.1 * (vadd b.UF b.UB 1600)[eno z.2]! else 0) fun j z => tfB.repr T[2 ^ R * ion E z.1 (eno z.2) + rho E z.1 (eno z.2)]! j
    rw [sum_comm, rankF, ZMod.card] at this
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, tfB.sum_repr, BlockRowFolds.firstW, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, ite_pow,
      zero_pow (Nat.two_pow_pos _).ne', mul_ite, mul_zero, Fintype.sum_prod_type (α₁ := Fin E.J)] at this
    refine Eq.trans ?_ (this.trans (sum_congr rfl fun i m => congrArg (· ^ _) ?_))
    · rw [v, ← ml_const b.r.toList (urc ..), ← ml_add, ml_apply, Array.length_toList, s, ← sum_subset (range_mono (SealLevels.le_lg E.J)) fun c m n => ?_, sum_range]
      · refine sum_congr rfl fun c _ => ?_
        dsimp only
        rw [tab_get _ (lt_lg c.2), add_right_comm, ip_rc, if_pos (by decide), ip, ip, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [t _ _ (place_lt h c.2 (eno_lt n)), vadd, tab_get _ (eno_lt n), ← add_mul, ← mul_assoc]
        simp only [Array.getElem!_toList]; rfl
      · have := mid_In (bitsE.symm 0) 3
        rw [show bits (bitsE.symm 0) = 0 from bitsE.apply_symm_apply _] at this
        dsimp only
        rw [tab_get _ (mem_range.1 m), add_right_comm, ip_rc, if_pos (by decide), p c (by simpa using n), padIn, this, ub, show bits (bitsE.symm 0) = 0 from bitsE.apply_symm_apply _, up_zero]
        simp
    · dsimp only
      rw [tab_get (n := 128) _ (mem_range.1 m), tab_get (n := 128) _ (mem_range.1 m), sum_eq]
      refine Eq.trans ?_ (k' _).symm
      rw [sum_range]
      exact sum_congr rfl fun _ _ => (sum_vec fun n => DB[(jno _ n).1]! * (_ * _[n]!) ^ _ * T[2 ^ R * ion E _ n + rho E _ n]!).symm
  · rw [tab_get (n := 128) _ (mem_range.1 m), tab_get (n := 128) _ (mem_range.1 m), sum_eq]
  · refine (ev1_eq h.1.1 (by have := h.1.2.1; omega : 0 < E.J) h.2.1.2.2.1 h.2.1.2.2.2 _ _ _ _ _ _ (tab_size _ _)).trans (Eq.trans (sum_congr rfl fun i _ => ?_) (W ..).symm)
    rw [k, e]; rfl
end ByteValidator.SealLevels
#print axioms ByteValidator.SealLevels.ft_first
#print axioms ByteValidator.SealLevels.table_ok
