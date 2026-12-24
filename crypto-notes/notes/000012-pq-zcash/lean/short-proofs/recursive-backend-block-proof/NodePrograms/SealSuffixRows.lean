import NodePrograms.ProgramSoundness
/-! In a cycle program with a suffix (Section 5.3), the constraints after the seal's are a BLAKE3 chain on rank 40, the suffix rounds and the final constraint. -/
set_option linter.deprecated false
namespace NodeLayerPrograms
open TowerField RowChecker CompiledCircuits Leaf LayoutChecks Finset
open TowerProofs (Q)
/-- monomial (q = false) or eq weight (q = true) number s -/
noncomputable def mn (q : Bool) (x : Nat → FF) (n s : Nat) : FF := ∏ j ∈ range n, if s.testBit j then x j else if q then 1 + x j else 1
theorem mn_lo {q x n j} (h : j < 2 ^ n) : mn q x (n + 1) j = mn q x n j * if q then 1 + x n else 1 := by
  rw [mn, prod_range_succ, Nat.testBit_lt_two_pow h]; rfl
theorem mn_hi {q x n j} (h : j < 2 ^ n) : mn q x (n + 1) (2 ^ n + j) = mn q x n j * x n := by
  rw [mn, prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
  exact congrArg (· * _) (prod_congr rfl fun i e => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 e)])
theorem mn_pow (p : FF) : ∀ n, ∀ i < 2 ^ n, mn false (fun j => p ^ 2 ^ j) n i = p ^ i
  | 0, i, h => by simp [mn, show i = 0 by omega]
  | n + 1, i, h => by
    by_cases e : i < 2 ^ n
    · simp [mn_lo e, mn_pow p n i e]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 e)
      rw [mn_hi (by omega), mn_pow p n j (by omega)]; ring
theorem mn_mul (x n h) {j} (e : j < 8) : mn false x (3 + n) (8 * h + j) = mn false x 3 j * mn false (fun i => x (3 + i)) n h := by
  have := fun i => Nat.testBit_two_pow_mul_add h (show j < 2 ^ 3 from e) i
  rw [mn, prod_range_add]
  refine congrArg₂ _ (prod_congr rfl fun i y => ?_) (prod_congr rfl fun i _ => ?_) <;> rw [show 8 = 2 ^ 3 from rfl, this]
  · rw [if_pos (mem_range.1 y)]
  · rw [if_neg (show ¬ 3 + i < 3 by omega), Nat.add_sub_cancel_left]
variable {P : Pg} {W : Nat → Q} {inv : Array Q} {Lg} (S : Sat P W Lg) {has : RowChecker.Row → Bool} (hh : ∀ r, has r = true → r.Holds (val W inv)) {c0 : Nat}
local notation "ι" l => iF (lcv (val W inv) l)
theorem i_dot {α} (f g : α → Lc) : ∀ l : List α, iF (dotv (val W inv) (l.map fun j => (f j, g j))) = (l.map fun j => (ι f j) * ι g j).sum
  | [] => iF_zero
  | _ :: l => by rw [List.map_cons, dotv, iF_add, iF_mul, i_dot f g l]; rfl
def t3 (f : Nat → K) (i : Nat) : T := ⟨f i, f (i + 1), f (i + 2)⟩
theorem tri_ok {f : Nat → Lc} {g} (h : ∀ i, lcv (val W inv) (f i) = kT (g i)) (i) : lcv (val W inv) (tri f i) = t3 g i := by
  simp only [tri, lcv_append, lcv_scale, h]; simp [fadd, fmul, kT, yT, y2T, t3]
theorem hw_ok (w i) : lcv (val W inv) (hw w i) = kT (hf (i % 2) (W (w (i / 2)))) := by
  rw [hw, lcv_var, val_at (by omega), atom, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem bt_ok (w) {i} (h : i < 128) : lcv (val W inv) (var (256 * w + i)) = kT (bitK ((W w).bit i)) := by
  rw [lcv_var, val_at (by omega), atom, if_pos h]
theorem frb_ok (w s j) : (ι frb w s j) = (ι frb w s 0) ^ 2 ^ j := by
  have r : ∀ a j, iF (Nat.repeat (fun a => fmul a a) j a) = iF a ^ 2 ^ j := fun a j => by
    induction j with
    | zero => simp [Nat.repeat]
    | succ j ih => rw [Nat.repeat, iF_mul, ih]; ring
  have : ∀ b ∈ List.range (min s 128), b < 128 := fun b m => by have := List.mem_range.1 m; omega
  unfold frb
  generalize List.range _ = l at this
  induction l with
  | nil => simp [iF_zero]
  | cons b l ih =>
    simp only [List.map_cons, lcv_cons, iF_add, iF_mul, r, add_pow_char_pow, mul_pow, pow_zero, pow_one]
    rw [ih fun b m => this b (by simp [m]), ← lcv_var, bt_ok _ (this b (by simp))]
    cases (W w).bit b <;> simp [bitK, iF_kT, iK_zero, iK_one]
include S hh
theorem tens_ok {q H x} : ∀ n, tensOk has q H x n = true → ∀ j < 2 ^ n, (ι tens q H n j) = mn q (fun i => ι x i) n j
  | 0, _, _, _ => by rw [tens, cst_ok S]; exact iF_one
  | n + 1, h, j, e => by
    rw [tensOk, List.range_succ, List.all_append, Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at h
    have ih := tens_ok n h.1
    have p : ∀ j < 2 ^ n, (ι H n j) = mn q (fun i => ι x i) n j * ι x n := fun j e => by
      rw [← (holds_mul _ _ _ _).1 (hh _ (all_range h.2.1 j)), iF_mul, ih j e]
    rw [tens]; split
    · next y => rw [mn_lo y, lcv_append, iF_add, ih j y]; cases q <;> simp [p j y, iF_zero, mul_add]
    · next y =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 y)
      rw [Nat.add_sub_cancel_left, mn_hi (by omega), p j (by omega)]
theorem evm_ok {H t x n} (h : evmOk has H t x n = true) : (ι H 3 0 0) = ∑ i ∈ range (2 ^ (3 + n)), (ι t i) * mn false (fun i => ι x i) (3 + n) i := by
  simp only [evmOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  have k : ∀ (f : Nat → FF) N, ∑ i ∈ range (8 * N), f i = ∑ h ∈ range N, ∑ j ∈ range 8, f (8 * h + j) := fun f N => by
    induction N with
    | zero => rfl
    | succ N ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (n := N)]
  rw [← show _ = lcv _ (H 3 0 0) from hh _ d, i_dot, pow_add, show 2 ^ 3 = 8 from rfl, k]
  refine sum_congr (s₁ := range _) rfl fun h e => ?_
  have e := mem_range.1 e
  rw [← show _ = lcv _ (H 2 0 h) from hh _ (all_range c h), i_dot, tens_ok S hh _ b h e]
  refine (sum_mul (range 8) (fun j => (ι t (8 * h + j)) * ι tens false (H 0) 3 j) _).trans (sum_congr rfl fun j y => ?_)
  rw [tens_ok S hh _ a j (mem_range.1 y), mn_mul _ _ _ (mem_range.1 y), mul_assoc]
omit S hh
variable (P W c0) (m tv : Nat → K)
/-- half i of the message of group g -/
def yh (g i : Nat) : K := hf (i % 2) (W (yw P c0 g (i / 2)))
/-- m = header words, tv = V's table values (three parts each) -/
structure Suf (nb : Bool) : Prop where
  ctr : ctrOk P c0 nb = true
  cv : ∀ b < P.ca.size - c0, ∀ j < 4, hf (j % 2) (W (cw P (c0 + b) (j / 2))) =
    if b = 0 then n64 P.pre[j]! else hf (j % 2) (W (cw P (c0 + b - 1) (6 + j / 2)) + W (cw P (c0 + b - 1) (8 + j / 2)))
  label : yh P W c0 0 0 = n64 (0x6c637963 + P.G * 2 ^ 32) ∧ yh P W c0 0 1 = 0
  acc : ∀ i < 2 * pf P 0 - 6, yh P W c0 0 (6 + i) = m (10 + i)
  pad : ∀ g < ng P, ∀ i < mw P g / 4 * 8 + 6 - p0 P g, yh P W c0 g (p0 P g + i) = 0
  last : ∀ g < ng P, ∀ i < 128, let x := fun t => W (cw P (bg P c0 g + mw P g / 4) t)
    (24 ≤ i → (x 5).bit i = (tagW P g).testBit i) ∧ (i < P.G → (x 9 + x 1).bit i = false) ∧
    (W (3 + g)).bit i = (decide (i < 132 + kk P g - P.G) && (x 8 + x 0).bit i)
  fin : let a := fun i => iF (t3 m (10 + 3 * rot P i))
    a (na P / 3 - 1) + ∑ g ∈ range (ng P), ∑ i ∈ range (2 ^ kk P g - 1), iF (t3 (yh P W c0 g) (2 * pf P g + 3 * i)) *
      (iF (sp (W (3 + g))) ^ (i + 1) + mn false (fun j => a (oo P g + j)) (kk P g) (i + 1)) =
    if P.ib = 0 then iF (t3 tv 0) else ∑ i ∈ range (2 ^ P.ib), mn true (fun j => a (39 + j)) P.ib i *
      ∑ j ∈ range 32 with P.um[i]!.testBit j, mn true (fun j => a (34 + j)) 5 j * iF (t3 tv (3 * tix P (32 * i + j)))
variable {P W c0 tv}
include S in
/-- with seal_circuit_import's witness; V puts e(T) on the public words after the points -/
theorem suffix_sat {D ad tp md H zw zr nb} (h : suffix P inv tp D c0 H zw md zr nb = true) (hT : ∀ j, 3 + ng P + j < P.np → W (3 + ng P + j) = emb P (tv j)) :
    Suf P W c0 (fun i => wit D ad (val W inv) (mc (c0 - (17 + na P) / 8) i)) tv nb := by
  simp only [suffix, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨k, z⟩, c⟩, b⟩, a⟩ := h
  obtain ⟨k1, k2⟩ := okT_ok k
  have pT : ∀ j, 3 + ng P + j < P.np → val W inv (256 * (3 + ng P + j) + 130) = tv j ∧ val W inv (256 * (3 + ng P + j) + 131) = 0#64 := fun j e => by
    have := k1.inj true (fadd (un inv true (W (3 + ng P + j))) (kT (tv j))) (by
      rw [io_add, k1.un, hT j e]; simp [io, kT, emb_eq, TowerField.io_zero, CharTwo.add_self_eq_zero])
    rw [val_at (by omega), val_at (by omega)]
    exact ⟨BitVec.xor_eq_zero_iff.1 this.1, BitVec.xor_eq_zero_iff.1 this.2⟩
  have hz : ∀ w i, i / 256 = w → zv P zr i = true → val W inv i = 0#64 := fun w => by
    induction w using Nat.strong_induction_on with | _ w ih =>
    intro i e y
    simp only [zv, e, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at y
    obtain rfl : i = 256 * w + 131 := by omega
    rcases y.2 with y | y
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le y.1
      exact (pT j y.2).2
    · have := polys_ok k1 S k2 (fun i e => ih _ (of_decide_eq_true (Bool.and_eq_true_iff.1 e).2) i rfl (Bool.and_eq_true_iff.1 e).1) _ _
        (List.contains_iff_mem.1 ((Bool.or_eq_true_iff.1 (all_range z w y.1)).resolve_left (by simpa using y.2)))
      rw [lcv_var, mv, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), val0 S.one, one_kmul] at this
      exact congrArg T.c0 this
  have hh := has_ok (md := md) S k fun i => hz _ i rfl
  generalize hasB _ _ _ = has at *
  have hm : ∀ i, lcv (val W inv) (kl (D (mc (c0 - (17 + na P) / 8) i))) = kT (wit D ad (val W inv) (mc (c0 - (17 + na P) / 8) i)) :=
    fun i => by rw [wit_lo _ _ _ (by unfold mc; omega)]; exact kl_kT ..
  generalize e1 : (fun i => wit D ad (val W inv) (mc (c0 - (17 + na P) / 8) i)) = m, e2 : (fun i => kl (D (mc (c0 - (17 + na P) / 8) i))) = mL at a b ⊢
  replace hm : ∀ i, lcv (val W inv) (mL i) = kT (m i) := e1 ▸ e2 ▸ hm
  have E : ∀ {a b}, has ⟨[], a ++ b⟩ = true → lcv (val W inv) a = lcv (val W inv) b := fun e => (holds_eq _ _ _).1 (hh _ e)
  simp only [chnOk, algOk, Bool.and_eq_true] at a b
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := b
  obtain ⟨a1, a0⟩ := a
  refine ⟨c, fun b e j p => RowChecker.kT_inj ?_, ⟨RowChecker.kT_inj ((hw_ok ..).symm.trans ((E b2).trans (cst_ok S _))), RowChecker.kT_inj ((hw_ok ..).symm.trans (E b3))⟩,
    fun i e => RowChecker.kT_inj ((hw_ok ..).symm.trans ((E (all_range b4 i)).trans (hm _))),
    fun g e i p => RowChecker.kT_inj ((hw_ok ..).symm.trans (E (all_range (Bool.and_eq_true_iff.1 (all_range b5 g)).1 i))), fun g e i p => ?_, ?_⟩
  · rw [← hw_ok (inv := inv), E (all_range (all_range b1 b) j)]
    split
    · exact cst_ok S _
    · rw [lcv_append, hw_ok, hw_ok, RowChecker.kT_add, hf_add, show (12 + j) % 2 = j % 2 by omega, show (16 + j) % 2 = j % 2 by omega,
        show (12 + j) / 2 = 6 + j / 2 by omega, show (16 + j) / 2 = 8 + j / 2 by omega]
  · have := all_range (Bool.and_eq_true_iff.1 (all_range b5 g)).2 i
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨y1, y2⟩, y0⟩ := this
    have B := fun w => bt_ok (W := W) (inv := inv) w p
    refine ⟨fun q => bitK_inj (RowChecker.kT_inj ((B _).symm.trans ((E (y1.resolve_left (by omega))).trans (cst_ok S _)))), fun q => ?_, bitK_inj (RowChecker.kT_inj ?_)⟩
    · rw [TowerProofs.Q.bit_add, bitK_inj (RowChecker.kT_inj ((B _).symm.trans ((E (y2.resolve_left (by omega))).trans (B _)))), Bool.xor_self]
    · obtain ⟨y3, y4⟩ := y0
      rw [← B, E y4]
      split
      · next q => rw [E y3, lcv_append, B, B, RowChecker.kT_add, ← bitK_xor, TowerProofs.Q.bit_add, decide_eq_true q, Bool.true_and]
      · next q => rw [decide_eq_false q]; rfl
  intro a
  simp only [ctrOk, Bool.and_eq_true, decide_eq_true_eq] at c
  have ha : ∀ i, (ι aL P mL i) = a i := fun i => congrArg iF (tri_ok hm _)
  have st : ∀ n ≤ ng P, (ι vL P mL H n) = a (na P / 3 - 1) + ∑ g ∈ range n, ∑ i ∈ range (2 ^ kk P g - 1), iF (t3 (yh P W c0 g) (2 * pf P g + 3 * i)) *
      (iF (sp (W (3 + g))) ^ (i + 1) + mn false (fun j => a (oo P g + j)) (kk P g) (i + 1)) := fun g => by
    induction g with
    | zero => exact fun _ => (ha _).trans (add_zero _).symm
    | succ g ih =>
      intro e
      have := all_range a1 g
      simp only [Bool.and_eq_true] at this
      have y1 := evm_ok S hh this.1.1
      have y2 := evm_ok S hh this.1.2
      have y3 : lcv _ _ = sp (W (3 + g)) := (E this.2).trans (by rw [lcv_append, lcv_scale, hw_ok, hw_ok]; simp [fadd, fmul, kT, yT, sp])
      have k3 : 3 + (kk P g - 3) = kk P g := by have := of_decide_eq_true (all_range c.1.1.2 g); omega
      have p2 : 2 ^ kk P g = 2 ^ kk P g - 1 + 1 := by have := Nat.two_pow_pos (kk P g); omega
      have tt : ∀ t0 i, lcv (val W inv) (tL P c0 g t0 (i + 1)) = t3 (yh P W c0 g) (2 * pf P g + 3 * i) := fun _ i => tri_ok (hw_ok _) _
      rw [funext (frb_ok _ _), y3, k3, sum_congr rfl fun i e => by rw [mn_pow _ _ i (mem_range.1 e)]] at y2
      rw [k3] at y1
      rw [p2, sum_range_succ'] at y1 y2
      simp only [tt, ha, tL.eq_1 _ _ _ _ 0, ite_true, lcv_nil, iF_zero, zero_mul, add_zero, lcv_append, iF_add, pow_zero, mul_one] at y1 y2
      rw [sum_range_succ, ← add_assoc, ← ih (by omega), show vL P mL H (g + 1) = H (8 * g + 4 + 3) 0 0 from rfl, y2, y1]
      simp only [mul_add, sum_add_distrib]; ring
  rw [← st _ le_rfl]
  have np := c.1.1.1.2
  split at a0 <;> rename_i z <;> simp only [z, ite_true, ite_false] at np
  · rw [if_pos z, E a0, tri_ok (g := fun w => val W inv (256 * (3 + ng P + w) + 130)) fun _ => lcv_var ..]
    simp only [t3]
    rw [(pT _ (by omega)).1, (pT _ (by omega)).1, (pT _ (by omega)).1]
  simp only [Bool.and_eq_true] at a0
  obtain ⟨⟨⟨a2, a3⟩, a4⟩, a5⟩ := a0
  rw [if_neg z, ← show _ = lcv _ (vL P mL H (ng P)) from hh _ a5, i_dot]
  refine sum_congr (s₁ := range _) rfl fun i e => ?_
  have e := mem_range.1 e
  rw [tens_ok S hh _ a3 i e, ← show _ = lcv _ (H 58 0 i) from hh _ (all_range a4 i), i_dot]
  simp only [ha]
  rw [← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range]
  refine congrArg _ (sum_congr rfl fun j y => ?_)
  obtain ⟨y1, y2⟩ := mem_filter.1 y
  have y1 := mem_range.1 y1
  rw [tens_ok S hh _ a2 j y1, tri_ok (g := fun w => val W inv (256 * (3 + ng P + w) + 130)) fun _ => lcv_var ..]
  have : tix P (32 * i + j) < tix P (32 * 2 ^ P.ib) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 32 * i + j + 1 ≤ 32 * 2 ^ P.ib by omega)
    rw [hd, tix, tix, List.range_add (n := _ + 1), List.range_succ, List.filter_append, List.filter_append, List.filter_cons_of_pos (by
      rwa [show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega])]
    simp
  simp only [ha, t3]
  rw [(pT _ (by omega)).1, (pT _ (by omega)).1, (pT _ (by omega)).1]
end NodeLayerPrograms
#print axioms NodeLayerPrograms.suffix_sat
