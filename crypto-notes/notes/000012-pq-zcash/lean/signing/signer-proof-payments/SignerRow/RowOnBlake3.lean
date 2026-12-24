import WordProgramProof.Hiding
import RowVerifier.RowOnCells
/-! Lemmas for the key proof on BLAKE3: symbols, codecs, and the hypotheses (ho, holds) that later files use for completeness and hiding. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open PT
section
variable {K : Type} [Field K] [CharP K 2]
theorem fix_up {y : K} {i} (h : y ^ 2 ^ 2 ^ i = y) : ∀ n, y ^ 2 ^ 2 ^ (i + n) = y
  | 0 => h
  | n + 1 => by rw [← add_assoc, pow_succ 2 (i + n), mul_two, pow_add, pow_mul, fix_up h n, fix_up h n]
/-- the trace of a product along the tower -/
theorem tr_prod (f : ℕ → K) (δ : ℕ → Bool) : ∀ n, (∀ i < n, f i ^ 2 ^ 2 ^ i = f i + bK (δ i)) → ∑ k ∈ range (2 ^ n), (∏ i ∈ range n, f i) ^ 2 ^ k = bK (∀ i < n, δ i)
  | 0, _ => by simp [bK]
  | n + 1, h => by
    have y : (∏ i ∈ range n, f i) ^ 2 ^ 2 ^ n = ∏ i ∈ range n, f i := by
      rw [← prod_pow]; refine prod_congr rfl fun i m => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 m)
      rw [add_right_comm]; refine fix_up ?_ j
      rw [pow_succ 2 i, mul_two, pow_add, pow_mul, h i (by omega), add_pow_char_pow, h i (by omega)]; cases δ i <;> simp [bK, add_assoc, CharTwo.add_self_eq_zero]
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, prod_range_succ]
    simp only [pow_add, pow_mul, ← add_pow_char_pow, mul_pow _ _ (2 ^ 2 ^ n), y, h n n.lt_succ_self, ← mul_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, Nat.forall_lt_succ_right]
    have := tr_prod f δ n fun i l => h i (by omega)
    cases δ n <;> simp [bK] at this ⊢; exact this
end
section
variable {K Cell α β X : Type}
/-- the last act is a message -/
inductive Ends : PT K Cell α → Prop
  | abort : Ends .abort
  | last {m a} : Ends (.send m (.ret a))
  | send {m k} : Ends k → Ends (.send m k)
  | coin {k} : (∀ y, Ends (k y)) → Ends (.coin k)
theorem Ends.bind {p : PT K Cell β} {f : β → PT K Cell α} (h : ∀ a, Ends (f a)) : Ends (p.bind f) := by
  induction p with
  | ret => exact h _
  | abort => exact .abort
  | send _ _ ih => exact .send ih
  | coin _ ih => exact .coin ih
theorem Ends.chal {π : Cell → Option X} {k : X → PT K Cell α} (h : ∀ c, Ends (k c)) : Ends (chal π k) := .send (.coin fun y => by cases π y; exacts [.abort, h _])
theorem Ends.check {c} {k : PT K Cell α} (h : Ends k) : Ends (check c k) := by unfold PT.check; split; exacts [h, .abort]
theorem Ends.congr {S S'} {p : PT K Cell α} (n : Ends p) {o} (s : ∀ h, h <+: o.1.dropLast → S h = S' h) : ∀ h, play S p h = some o → h <+: o.1.dropLast ∧ play S' p h = some o := by
  induction n with
  | abort => exact nofun
  | last => rintro h ⟨⟩; exact ⟨by simp, rfl⟩
  | send _ ih => exact fun h e => ⟨(List.prefix_append _ _).trans (ih _ e).1, (ih _ e).2⟩
  | coin _ ih => exact fun h e => ⟨(ih _ _ e).1, by rw [play, ← s h (ih _ _ e).1]; exact (ih _ _ e).2⟩
/-- the release less its last message -/
def cut (S : List (List K) → Cell) (p : PT K Cell α) := (play S p []).map fun o => (o.1.dropLast, o.2)
theorem Ends.fx {p : PT K Cell α} (n : Ends p) (S o) : cut S p = some o ↔ cut (fx fun n => S (o.1.take n)) p = some o := by
  simp only [cut, Option.map_eq_some_iff]
  refine ⟨fun ⟨y, e, z⟩ => ⟨y, (n.congr (fun h u => ?_) _ e).2, z⟩, fun ⟨y, e, z⟩ => ⟨y, (n.congr (fun h u => ?_) _ e).2, z⟩⟩ <;> simp only [PT.fx, ← z, ← List.prefix_iff_eq_take.mp u]
theorem pr_sum {A : Type} [Fintype A] (V : A → Option X) (E : A → Prop) {c : ℝ} (h : ∀ o, pr (fun a => V a = some o ∧ E a) = pr (V · = some o) * c) (u : pr E = c) : pr (fun a => V a = none ∧ E a) = pr (V · = none) * c := by
  have k : ∀ E : A → Prop, pr E = pr (fun a => V a = none ∧ E a) + ∑ o ∈ (univ.image V).erase none, pr fun a => V a = o ∧ E a := fun E => by
    unfold pr; rw [← sum_div, ← add_div]; congr 1; norm_cast
    rw [card_eq_sum_card_fiberwise (f := V) (t := insert none ((univ.image V).erase none)) fun a _ => by by_cases V a = none <;> simp [*], sum_insert (notMem_erase _ _)]
    simp only [filter_filter, and_comm]
  rcases isEmpty_or_nonempty A with e | e; · simp [pr]
  have a := k E; have b := k fun _ => True
  rw [sum_congr rfl fun o m => show _ = pr (V · = o) * c by cases o; exact absurd rfl (mem_erase.1 m).1; exact h _, ← sum_mul, u] at a
  rw [show pr (fun _ : A => True) = 1 by simp [pr]] at b; simp only [and_true] at b
  linear_combination c * b - a
end
variable {K Msg Cell Qq S : Type} [Field K]
namespace Fr
variable {F : Fr K Msg Cell} {C : PC K Qq Msg Cell S} {W : ℕ → K}
theorem ends (M : Ms C) : Ends (F.gp M) := .coin fun _ => .send (.chal fun _ => .bind fun _ => .bind fun _ => .send (.chal fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .check (.send (.chal fun _ => .check (.send (.chal fun _ => .last))))))
variable (h : F.HO C) [Fintype K] [CharP K 2] (r : F.P.Holds (wds fun j => bitT F.τ (W j)) F.u) (tn : C.t < C.n)
include h r tn
theorem cut_col (St o x0) (Z : (Fin (F.w + 1) → K) → Prop) : pr (fun ω : F.Om C => cut St (F.gp (F.hon C (F.mask W ω))) = some o ∧ Z fun i => (cmb C.B C.k (F.tb (F.mask W ω) i)).eval (C.pt x0)) =
    pr (fun τ : F.Tp C => cut St (F.gp (F.sim τ)) = some o) * pr Z := by
  simp only [(ends _).fx St o, ← pr_and]
  generalize (fun n => St (o.1.take n)) = cs
  rcases F.runs (C := C) cs with n | ⟨c, q, ln, e⟩
  · simp only [cut, n, Option.map_none, reduceCtorEq, false_and, pr_false fun _ => id]
  simp only [cut, e, put_hon h, Option.map_if, Option.ite_none_right_eq_some, Option.some.injEq]
  have k : ∀ {x1}, (∀ j, C.ps q j ≠ x1) → ∀ Y : F.Tp C × _ → Prop, (∀ ω, let d := F.mask W ω; Z (F.cU C d.D d.r d.lo x0) ↔ Y (F.tape W c (C.seed (cs 0)) q ω, F.cU C d.D d.r d.lo x1)) → pr (fun ω : F.Om C => (F.Gd c (F.w1 W c ω.1.1.1.1.1.1.2) ∧
      ((F.ser (F.hon C (F.mask W ω)) (C.seed (cs 0)) (cw c (F.w1 W c ω.1.1.1.1.1.1.2)) q).dropLast, q) = o) ∧ Z fun i => (cmb C.B C.k (F.tb (F.mask W ω) i)).eval (C.pt x0)) =
      pr fun z => (F.Gd c z.1.1 ∧ ((F.ser (F.sim z.1) (C.seed (cs 0)) (cw c z.1.1) q).dropLast, q) = o) ∧ Y z := fun hx Y y => by
    rw [← (uni h r ln (C.seed (cs 0)) q hx).pr fun x y => y.1.1]
    exact congrArg pr (funext fun ω => propext (and_congr (and_congr_right fun t => (congrArg (fun v => (List.dropLast v, q) = o) (same h r ln _ q ω t.2).1).to_iff)
      ((congrArg Z (funext fun i => by rw [tb_U _ (Nat.le_of_lt_succ i.2)]; rfl)).to_iff.trans (y ω))))
  by_cases hx : ∀ j, C.ps q j ≠ x0; exact k hx (Z ·.2) fun _ => .rfl
  obtain ⟨j, rfl⟩ : ∃ j, C.ps q j = x0 := by simpa using hx
  obtain ⟨x1, y⟩ : ∃ x, ∀ j, C.ps q j ≠ x := by simpa [Function.Surjective] using mt (Fintype.card_le_of_surjective (C.ps q)) (by simpa using tn)
  refine (k y (fun z => Z (z.1.2.2.2.2.1 j)) fun _ => .rfl).trans (.trans ?_ (pr_equiv (Function.Involutive.toPerm (fun z => ((z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, Function.update z.1.2.2.2.2.1 j z.2, z.1.2.2.2.2.2), z.1.2.2.2.2.1 j)) fun z => by simp) _))
  simp only [ser, List.dropLast_concat]; rfl
theorem stop_col (St x0) (Z : (Fin (F.w + 1) → K) → Prop) : pr (fun ω : F.Om C => play St (F.gp (F.hon C (F.mask W ω))) [] = none ∧ Z fun i => (cmb C.B C.k (F.tb (F.mask W ω) i)).eval (C.pt x0)) =
    pr (fun ω : F.Om C => play St (F.gp (F.hon C (F.mask W ω))) [] = none) * pr Z := by
  have := pr_sum (fun ω : F.Om C => cut St (F.gp (F.hon C (F.mask W ω)))) _ (fun o => (cut_col h r tn St o x0 Z).trans (congrArg (· * _) (by
    have := cut_col h r tn St o x0 fun _ => True; rw [show pr (fun _ : Fin (F.w + 1) → K => True) = 1 by simp [pr], mul_one] at this; simpa only [and_true] using this.symm))) ((col_unif h _).pr Z)
  simpa only [cut, Option.map_eq_none_iff] using this
end Fr
end TowerProofs.SlotPrograms
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms TowerProofs.SqueezeOracle TowerProofs.PT
attribute [local irreducible] instFintypeQ TowerProofs.SqueezeOracle.fK
set_option maxRecDepth 8000
noncomputable def tq (i : ℕ) : Q := eQ.k (tw i)
noncomputable abbrev τ3 : List Q := [4, 5, 6, 0, 1, 2, 3].map tq
noncomputable def tp (b : ℕ) : Q := ∏ i ∈ range 7, if b.testBit ((i + 3) % 7) then tq i else 1
def bit2 (a : KK) (b : ℕ) : Bool := if b < 64 then a.1.getLsbD b else a.2.getLsbD (b - 64)
noncomputable def val (a : KK) : Q := ∑ b ∈ range 128, tp b * bK (bit2 a b)
theorem dual {b I} (hb : b < 128) (hI : I < 128) : bitT τ3 (tp b) I = bK (I = b) := by
  have e : SlotPrograms.ten τ3 I * tp b = ∏ i ∈ range 7, (if I.testBit ((i + 3) % 7) then 1 else tq i + 1) * if b.testBit ((i + 3) % 7) then tq i else 1 := by
    rw [prod_mul_distrib, tp]
    simp only [SlotPrograms.ten, List.map, prod_range_succ, prod_range_zero, Nat.reduceAdd, Nat.reduceMod, Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq, ← Nat.mod_two_not_eq_zero, ite_not, mul_one, one_mul]; ac_rfl
  have := tr_prod (fun i => (if I.testBit ((i + 3) % 7) then 1 else tq i + 1) * if b.testBit ((i + 3) % 7) then tq i else 1) (fun i => I.testBit ((i + 3) % 7) == b.testBit ((i + 3) % 7)) 7 fun i l => by
    cases I.testBit _ <;> cases b.testBit _ <;> simp [bK, mul_pow, add_pow_char_pow, show tq i ^ _ = tq i + 1 from eQ.tower i l, add_assoc, CharTwo.add_self_eq_zero, mul_comm]
  refine .trans ?_ (this.trans (congrArg bK (decide_eq_decide.2 ⟨fun x => Nat.eq_of_testBit_eq fun j => ?_, fun e => by simp [e]⟩)))
  · rw [bitT, e, ← sum_range_reflect, sum_range_succ, show 2 ^ 7 = 127 + 1 from rfl, sum_range_succ' _ 127]
    refine congrArg₂ (· + ·) (sum_congr rfl fun k m => ?_) ((eQ.fr _).trans (pow_one _).symm)
    have := mem_range.1 m; rw [SlotPrograms.fi, show 128 - (128 - 1 - k) = k + 1 by omega]
  · by_cases l : j < 7
    · simpa [show ((j + 4) % 7 + 3) % 7 = j by omega] using x ((j + 4) % 7) (by omega)
    · have := Nat.pow_le_pow_right two_pos (not_lt.1 l); rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
theorem bit_val (y : KK) {I} (hI : I < 128) : bitT τ3 (val y) I = bK (bit2 y I) := by
  have : bitT τ3 (val y) I = ∑ b ∈ range 128, bitT τ3 (tp b) I * bK (bit2 y b) := by
    simp only [bitT, val, SlotPrograms.fi, mul_sum, sum_mul, sum_pow_char_pow, ← mul_assoc, mul_pow _ (bK _)]; rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => by cases bit2 y b <;> simp [bK]
  rw [this, sum_eq_single_of_mem I (mem_range.2 hI) fun b m n => by rw [dual (mem_range.1 m) hI, decide_eq_false n.symm]; exact zero_mul _, dual hI hI, decide_eq_true rfl]; exact one_mul _
theorem val_xor (a b : KK) : val (a.1 ^^^ b.1, a.2 ^^^ b.2) = val a + val b := by
  rw [val, val, val, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, show bit2 _ i = (bit2 a i ^^ bit2 b i) by unfold bit2; split <;> exact BitVec.getLsbD_xor ..]; cases bit2 a i <;> cases bit2 b i <;> simp [bK, CharTwo.add_self_eq_zero]
attribute [local irreducible] val bitT in
theorem val_onto : Function.Surjective val := (Finite.injective_iff_surjective_of_equiv (eQ.kE card_Q)).1 fun a b e =>
  have h := fun i l => bK_inj (K := Q) ((bit_val a (I := i) l).symm.trans ((congrArg (bitT τ3 · i) e).trans (bit_val b l)))
  Prod.ext (BitVec.eq_of_getLsbD_eq fun i l => by simpa [bit2, l] using h i (by omega)) (BitVec.eq_of_getLsbD_eq fun i l => by simpa [bit2, l] using h (64 + i) (by omega))
/-- the symbols of the words y -/
noncomputable def sym (y : ℕ → K) (j : ℕ) : Q := val (y (2 * j), y (2 * j + 1))
theorem wds_sym (x) : (wds fun j => bitT τ3 (sym x j)) = x := funext fun i => BitVec.eq_of_getLsbD_eq fun l m => bK_inj (K := Q) (by
  rw [wds_bit (fun _ => bit_bit eQ.fr _ _) _ m, sym, bit_val _ (by omega), bit2]
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rw [e]
  · rw [if_pos (by omega), show 2 * (i / 2) = i by omega, Nat.mul_zero, Nat.zero_add]
  · rw [if_neg (by omega), show 2 * (i / 2) + 1 = i by omega, Nat.add_sub_cancel_left])
/-- an element as two words; a message as words; four elements from n on as a block -/
noncomputable def un (y : Q) : KK := (eQ.kE card_Q).symm y
theorem k_un (y) : eQ.k (un y) = y := (eQ.kE card_Q).apply_symm_apply y
noncomputable def enc (m : List Q) : List K := m.flatMap fun y => [(un y).1, (un y).2]
noncomputable def blk (l : List Q) (n : ℕ) : TowerProofs.SqueezeOracle.Out := let u := fun i => un (SlotPrograms.gd l (n + i)); (⟨(u 0).1, (u 0).2, (u 1).1, (u 1).2⟩, ⟨(u 2).1, (u 2).2, (u 3).1, (u 3).2⟩)
theorem dK_enc : ∀ m i, eQ.dK (enc m) i = SlotPrograms.gd m i
  | [], _ => by simp [Emb.dK, enc, SlotPrograms.gd, Emb.k, Emb.φ0']
  | y :: _, 0 => k_un y
  | _ :: m, i + 1 => dK_enc m i
theorem dK_blk (l n) : ∀ i < 4, eQ.dK (ol (blk l n)) i = SlotPrograms.gd l (n + i) := fun i u => by interval_cases i <;> exact k_un _
theorem dU_col (s : Dg) (l) : ∀ i < 8, let u := s.l ++ ol (blk l 0) ++ ol (blk l 4); eQ.k (u.getD (4 + 2 * i) 0, u.getD (5 + 2 * i) 0) = SlotPrograms.gd l i := fun i u => by interval_cases i <;> exact k_un _
variable {c : Par}
noncomputable abbrev FF (c : Par) (x : List K) := (eQ.row c 0 x).F
noncomputable abbrev CC (c : Par) (x : List K) := (eQ.row c 0 x).C
/-- an extra symbol; four or five rows; a shut column -/
def Par.hz (c : Par) : Bool := c.P.NW / 2 < c.s.w * c.s.m ∧ c.P.NW / 2 + 63 + 2 * c.s.LR ≤ c.s.NS ∧ 4 ≤ c.s.w ∧ c.s.w ≤ 5 ∧ 0 < c.s.d
variable (o : c.ok = true) (z : c.hz = true) (x : List K)
include o z
theorem shut : c.s.t < c.s.t * 2 ^ c.s.d := (Nat.lt_mul_iff_one_lt_right (Par.el o).1.2.2.2.2.2.2.2.1).2 (Nat.one_lt_two_pow (of_decide_eq_true z).2.2.2.2.ne')
theorem ho : (FF c x).HO (CC c x) := by
  have := (Par.el o).1; have z := of_decide_eq_true z; have n := Par.N o
  exact ⟨eQ.fr, this.1, ⟨rfl, this.2.1, this.2.2.1, z.1, by show c.P.NW / 2 + (1 + 2 * c.s.LR) + 62 ≤ c.s.NS; omega⟩, ⟨rfl, rfl, rfl⟩, fun a b e => Fin.ext (om_inj eQ.cantor 13 (by omega) _ (a.2.trans_le n) _ (b.2.trans_le n) e),
    fun q a b e => congrArg Prod.fst (finProdFinEquiv.injective e), XP_mon⟩
variable {y : ℕ → K} (r : c.P.Holds y fun n => x.getD (4 + n) 0)
include r
theorem holds : (FF c x).P.Holds (wds fun j => bitT (FF c x).τ (sym y j)) (FF c x).u := (wds_sym y).symm ▸ r
#print axioms holds
end CompiledCircuits.BlakeRowVerifier
