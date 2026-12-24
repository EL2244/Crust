import CommitFirst.IdealPrimitiveSwitch
import CommitFirst.VerifierLogView
import CommitFirst.GoodEventOnLog

/-! The protocol's step in the ideal cipher (CipherLift.bun), asked both ways. -/
open Finset Classical
set_option autoImplicit false
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD
  TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut
namespace CommitFirst
open TowerProofs RecursiveGate RecursiveGate.CipherLift Rows
open TowerProofs.BlakeCipher (outp card_O eI)
def vIn (y : In) : ByteVerifier.In := ⟨⟨y.ct.c⟩, eD4 y.cv, eD4 y.m0, eD4 y.m1⟩
/-- the slice: length 64, flags 27, counter >> 54 = 4, no set-up kind -/
def Tg (y : In) : Prop := eIn (vIn y) = y ∧ y.ct.c.toNat / 2 ^ 54 = 4 ∧ y.ct.c.toNat / 2 ^ 44 % 16 ∉ [0, 7, 8, 10]
noncomputable def tv (e : In × ChildLayoutSteps.Cell) : Option (ByteVerifier.In × ByteVerifier.Out) :=
  if Tg e.1 then some (vIn e.1, eOut (outp e.1.cv (e.2 0))) else none
theorem own_tg {p : In} (h : Tg (own p).1) : own p = (p, 0) := by
  unfold own at h ⊢; split
  · rw [dif_pos ‹_›] at h; exact absurd h.2 (by simp [RecursiveVerifier.Tag.sc])
  · rfl
theorem tg_den (k) : (#{x | Tg (bun.own (k, x)).1} : ℝ) ≤ 1 / 2 ^ 202 * Fintype.card Rows.Out := by
  have : #{x | Tg (bun.own (k, x)).1} ≤ #((univ : Finset D) ×ˢ range (2 ^ 54)) :=
    card_le_card_of_injOn (fun x => (x.lo, x.hi.c.toNat % 2 ^ 54)) (fun x _ => mem_coe.2 (mem_product.2
      ⟨mem_univ _, mem_range.2 (Nat.mod_lt _ (by positivity))⟩)) fun x m y o e => by
      have f : ∀ x, Tg (bun.own (k, x)).1 → x = ⟨x.lo, 0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, x.hi.c, lfK 64 27⟩ ∧
          x.hi.c.toNat / 2 ^ 54 = 4 := fun x t => by
        have u := t; rw [show (bun.own (k, x)).1 = _ from congrArg Prod.fst (own_tg t)] at u
        exact ⟨congrArg (Rows.Out.mk x.lo) (congrArg In.ct u.1).symm, u.2.1⟩
      obtain ⟨a, b⟩ := f x (mf.1 m).2; obtain ⟨c, d⟩ := f y (mf.1 o).2
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [a, c, e1, show x.hi.c = y.hi.c from BitVec.eq_of_toNat_eq (by omega)]
  refine (Nat.cast_le.mpr this).trans (le_of_eq ?_)
  rw [card_product, card_range, card_univ, card_O, BlakeCipher.card_D]
  set_option exponentiation.threshold 600 in norm_num
noncomputable def rr : ℝ := (1 - 1 / 2 ^ 366)⁻¹
theorem rr1 : 1 ≤ rr := by set_option exponentiation.threshold 600 in norm_num [rr]
theorem hit (T : In → Prop) (y : Rows.Out) {u : ℝ} (h1 : 1 ≤ u * Fintype.card Rows.Out)
    (h2 : ∀ k, (#{x | T (bun.own (k, x)).1} : ℝ) ≤ u * Fintype.card Rows.Out) (D q) (hD : #D < 2 ^ 129) :
    (#{ω ∈ bun.ideal.con D | bun.ideal.ans ω q ∉ D ∧ T (bun.ideal.ans ω q).1 ∧ (bun.ideal.ans ω q).2 0 = y} : ℝ) ≤
      rr * u * #(bun.ideal.con D) := by
  have ro : 2 ^ 129 * 257 < Fintype.card Rows.Out ∧
      (Fintype.card Rows.Out : ℝ) ≤ rr * (Fintype.card Rows.Out - (2 ^ 129 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [rr]
  have rp := rho_pow ro.1 (by omega) ro.2 (zero_le_one.trans rr1)
  have k : ∀ (D' : Finset (In × ChildLayoutSteps.Cell)) (e : In × ChildLayoutSteps.Cell), ¬ (∃ e ∈ D', e ∉ D ∧ T e.1 ∧ e.2 0 = y) → (∃ e' ∈ insert e D', e' ∉ D ∧ T e'.1 ∧ e'.2 0 = y) →
      T e.1 ∧ e.2 0 = y := fun D' e n r => (((exists_mem_insert ..).1 r).resolve_right n).2
  have := bun.step (R := fun D' => ∃ e ∈ D', e ∉ D ∧ T e.1 ∧ e.2 0 = y) (u := u) (v := 0)
    (nonneg_of_mul_nonneg_left (zero_le_one.trans h1) (by rw [card_O]; positivity)) le_rfl ro.1 rp.1 rp.2
    (fun D' z n => by
      rw [zero_mul, add_zero]
      have := cell_density (J := 257) 0 (· = y) (p := u) (le_trans (Nat.cast_le_one.2 (card_le_one.2 fun a m b o =>
          (mf.1 m).2.trans (mf.1 o).2.symm)) h1)
      exact le_trans (Nat.cast_le.2 (card_le_card fun c m => mf.2 ⟨mem_univ _, (k _ _ n (mf.1 m).2).2⟩)) this)
    (fun D' c z _ n => by
      rw [zero_mul, add_zero]
      exact le_trans (Nat.cast_le.2 (card_le_card fun c m => mf.2 ⟨mem_univ _,
        have ⟨_, _, _, r⟩ := (mf.1 m).2; (k _ _ n r).1⟩)) (h2 c)) D q hD fun ⟨_, a, b, _⟩ => b a
  rw [mul_zero, zero_mul, add_zero] at this
  exact le_trans (Nat.cast_le.2 (card_le_card fun ω m => mf.2 ⟨(mf.1 m).1, _, mem_insert_self _ _, (mf.1 m).2⟩)) this
theorem st : OracleSwitch.St bun.ideal tv (2 ^ 129) rr (rr * (1 / 2 ^ 202)) := by
  have r0 := zero_le_one.trans rr1
  have N0 : (0 : ℝ) < Fintype.card Rows.Out := by rw [card_O]; positivity
  have tg : ∀ e, tv e ≠ none → Tg e.1 := fun e h => by_contra fun n => h (if_neg n)
  rintro D (z | ⟨⟨k, r⟩, y⟩) hD
  · by_cases c : Tg z ∧ ∀ e ∈ D, e.1 ≠ z
    · refine .inl ⟨vIn z, fun e m y t => c.2 e m ?_, fun e => eOut (outp z.cv (e.2 0)), fun ω => if_pos c.1, fun y => ?_⟩
      · have g := tg e (by simp [t])
        rw [tv, if_pos g] at t
        rw [← g.1, ← c.1.1]; exact congrArg eIn (congrArg Prod.fst (Option.some.inj t))
      · have := hit (· = z) ((outp z.cv).symm (eOut.symm y)) (u := (Fintype.card Rows.Out : ℝ)⁻¹) (inv_mul_cancel₀ N0.ne').ge
          (fun k => by
            rw [inv_mul_cancel₀ N0.ne']
            refine Nat.cast_le_one.2 (card_le_one.2 fun a m b o => ?_)
            have e : ∀ a, (bun.own (k, a)).1 = z → a = (eI z).2 := fun a e => by
              have := congrArg Prod.fst (own_tg (e.symm ▸ c.1 : Tg (bun.own (k, a)).1))
              rw [← e, show (bun.own (k, a)).1 = _ from this]; rfl
            exact (e a (mf.1 m).2).trans (e b (mf.1 o).2).symm) D (.inl z) hD
        rw [← Fintype.card_congr eOut, ← le_div_iff₀ N0, div_eq_mul_inv, mul_right_comm]
        exact le_trans (Nat.cast_le.2 (card_le_card fun ω m => mf.2 ⟨(mf.1 m).1, fun d => c.2 _ d rfl, rfl,
          (Equiv.eq_symm_apply _).2 ((Equiv.eq_symm_apply _).2 (mf.1 m).2)⟩)) this
    · refine .inr ?_
      rw [filter_false_of_mem fun ω m ⟨a, b⟩ => c ⟨tg _ b, fun e d x => a (by
        rw [show bun.ideal.ans ω (.inl z) = e from Prod.ext x.symm (show bun.cell ω z = e.2 from x ▸ (Ideal.mem_con _).1 m e d)]; exact d)⟩,
        card_empty, Nat.cast_zero]
      positivity
  · refine .inr (le_trans (Nat.cast_le.2 (card_le_card fun ω m => mf.2 ⟨(mf.1 m).1, (mf.1 m).2.1, tg _ (mf.1 m).2.2, ?_⟩))
      (hit Tg y (by rw [card_O]; set_option exponentiation.threshold 600 in norm_num) tg_den D _ hD))
    · have o := congrArg Prod.snd (own_tg (tg _ (mf.1 m).2.2))
      have := bun.own_pt k ((ω k)⁻¹ y) r
      rw [show (bun.own (k, (ω k)⁻¹ y)).2 = 0 from o] at this
      show ω (bun.pt (bun.own (k, (ω k)⁻¹ y)).1 0).1 (bun.pt (bun.own (k, (ω k)⁻¹ y)).1 0).2 = y
      rw [this]; simp
def cv {α : Type} : OP ByteVerifier.In ByteVerifier.Out α → ByteVerifier.OP α
  | .ret a => .ret a
  | .ask z k => .ask z fun y => cv (k y)
theorem cv_ok {α : Type} : ∀ p : OP ByteVerifier.In ByteVerifier.Out α, (∀ G, (cv p).trace G = p.calls G) ∧ ∀ n, OracleSwitch.Dep p n → (cv p).Dep n
  | .ret _ => ⟨fun _ => rfl, fun _ _ => trivial⟩
  | .ask _ k => ⟨fun G => congrArg _ ((cv_ok (k _)).1 G), fun _ d => ⟨d.1, fun c => (cv_ok (k c)).2 _ (d.2 c)⟩⟩
/-- any event on the asked pairs with the protocol's bound for a random function -/
theorem to_ic {Q : ℕ} {β : ℚ} (hβ : Q ^ 2 / 2 ^ 258 ≤ β) (E : ByteVerifier.Hs → Prop) (rf : ∀ B : ByteVerifier.OP Unit, B.Dep Q →
      UniformProbability.Pr (fun G => E (B.trace G)) ≤ β) {α : Type} (A : OP _ _ α)
    (a : ∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) : bun.ideal.PrC ∅ (fun ω => E (OracleSwitch.view bun.ideal tv ω A)) ≤
      (1 + 1 / 2 ^ 235) * (β + Q / 2 ^ 202) := by
  have r0 := zero_le_one.trans rr1
  have hβ : (Q : ℝ) ^ 2 / 2 ^ 258 ≤ β := by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hβ
  have β0 : (0 : ℝ) ≤ β := le_trans (by positivity) hβ
  rcases le_total Q (2 ^ 129) with q | q; swap
  · have : (2 ^ 129 : ℝ) ≤ Q := by exact_mod_cast q
    exact (div_le_one_of_le₀ (Nat.cast_le.2 (card_le_card fun _ m => (mf.1 m).1)) (by positivity)).trans
      (one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_le_of_nonneg (le_trans (by rw [← pow_mul, div_self (by positivity)])
        ((show ((2 : ℝ) ^ 129) ^ 2 / 2 ^ 258 ≤ _ by gcongr).trans hβ)) (by positivity)))
  refine (OracleSwitch.switch E rr1 (by positivity) st q (fun B d => by
    have := rf (cv B) ((cv_ok B).2 _ d)
    simp only [(cv_ok B).1] at this
    convert this) A a).trans ?_
  have p : rr ^ (Q + 1) ≤ 1 + 1 / 2 ^ 235 := by
    have b := one_add_mul_le_pow (a := - (1 / 2 ^ 366 : ℝ)) (by
      set_option exponentiation.threshold 600 in norm_num) (Q + 1)
    have : ((Q + 1 : ℕ) : ℝ) ≤ 2 ^ 130 := by exact_mod_cast (by omega : Q + 1 ≤ 2 ^ 130)
    have c : (1 : ℝ) - 1 / 2 ^ 236 ≤ 1 + (Q + 1 : ℕ) * - (1 / 2 ^ 366) := by
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 366)
      rw [show (2 : ℝ) ^ 130 * (1 / 2 ^ 366) = 1 / 2 ^ 236 by set_option exponentiation.threshold 600 in norm_num] at this
      linarith
    rw [rr, inv_pow, sub_eq_add_neg]
    exact (inv_anti₀ (by norm_num) (c.trans b)).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p (by positivity))
  rw [pow_succ rr, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_right rr1 β0
  linarith
theorem sq_le (lam Q : ℕ) {c : ℚ} (h : Q ≤ c) : (Q : ℚ) ^ 2 / 2 ^ 258 ≤ Q * (1 / 2 ^ lam + c / 2 ^ 256) := by
  rw [sq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) (by
    have := (Nat.cast_nonneg Q).trans h; gcongr <;> norm_num)) (by positivity)
variable [Fact (ByteVerifier.cOk = true)] {lane lam : ℕ} {Adm img Wit}
/-- **the protocol's step for the cipher**, any Q, both directions -/
theorem goodF_ic (H : ∀ c, Adm c → ByteVerifier.Img.Ok (img c) ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧
      ∀ x v, RelF (img c).b (parseF (img c).b) (LayoutChecks.cnOf (img c).l) v x → Wit c x v) {α : Type} {Q : ℕ} (A : OP _ _ α)
    (a : ∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.PrC ∅ (fun ω => ¬ ByteVerifier.GoodF lane Adm img Wit (OracleSwitch.view bun.ideal tv ω A)) ≤
      (1 + 1 / 2 ^ 235) * (Q * (1 / 2 ^ lam + 1 / 2 ^ 202) + 4 * Q ^ 2 / 2 ^ 256) :=
  (to_ic (sq_le _ _ (by linarith [Nat.cast_nonneg (α := ℚ) Q])) (¬ ByteVerifier.GoodF lane Adm img Wit ·) (ByteVerifier.goodF_rom H) A a).trans_eq
    (by push_cast; ring)
end CommitFirst
#print axioms CommitFirst.goodF_ic
