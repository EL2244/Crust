import Validator.ValidatorProofs.EquationWeights
import Validator.ValidatorProofs.GlueIface
/-! The public words that V computes satisfy Low, and the block proof's equations on them imply the wallet proof's five checks (chk). -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
theorem Xp_half (j) (y : F) : aeval y (Xp j) = (if j % 2 = 1 then y else 1) * aeval (sb y 1) (Xp (j / 2)) := by
  have := Xp_split (m := 1) (u := j % 2) (j / 2) (Nat.mod_lt _ (by decide))
  rw [pow_one, Nat.div_add_mod] at this
  rw [this, map_mul, aeval_comp, ← sb_eq]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one j with e | e <;> simp [e, Xp, sP]
theorem Xp_at0 (j) : aeval (0 : F) (Xp j) = if j = 0 then 1 else 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases e : j = 0
    · simp [e, Xp]
    · rw [Xp_half, sb_zero, if_neg e]
      split
      · exact zero_mul _
      · rw [ih _ (by omega), if_neg (by omega), mul_zero]
/-- Over the first 2^n points only X_(2^n - 1) has a nonzero sum. -/
theorem sum_wt : ∀ n ≤ 16, ∀ j, ∑ a ∈ range (2 ^ n), aeval (wt a) (Xp j) = if j = 2 ^ n - 1 then 1 else 0
  | 0, _, j => by simp [wt_zero, Xp_at0]
  | n + 1, h, j => by
    have p := Nat.two_pow_pos n
    have q : 2 ^ n * 2 ≤ 2 ^ 16 := Nat.pow_le_pow_right (n := 2) (by decide) h
    rw [pow_succ', sum_blk, sum_congr rfl (g := fun a => (if j % 2 = 1 then 1 else 0) * aeval (wt a) (Xp (j / 2))) fun a m => ?_, ← mul_sum,
      sum_wt n (by omega)]
    · split_ifs <;> first | omega | simp
    · have := mem_range.mp m
      rw [sum_range_succ, sum_range_one, Xp_half j, Xp_half j (wt (2 * a + 1)), wt_sb (by omega), wt_sb (by omega), Nat.shiftRight_one,
        Nat.shiftRight_one, show (2 * a + 0) / 2 = a by omega, show (2 * a + 1) / 2 = a by omega, ← add_mul, ← Nat.xor_one_of_even (even_two_mul a),
        wt_xor, wt_one]
      split <;> simp [CharTwo.add_self_eq_zero, CharTwo.add_cancel_left]
theorem eval_nvP (n a) (y : F) : (nvP n a).eval y = ∑ i ∈ range n, a i * aeval y (Xp i) := by
  simp [nvP, eval_finset_sum, Xr, eval_map_algebraMap]
theorem sum_nvP {n N} (h : n ≤ 16) (l : 2 ^ n - 1 < N) (a) : ∑ i ∈ range (2 ^ n), (nvP N a).eval (wt i) = a (2 ^ n - 1) := by
  simp only [eval_nvP]
  rw [sum_comm]
  simp only [← mul_sum, sum_wt n h, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', if_pos (mem_range.mpr l)]
theorem nvP_nd {n d} (h : n = d + 1) (a : ℕ → F) : (nvP n a).natDegree ≤ d := by
  by_cases z : nvP n a = 0
  · simp [z]
  · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt z).mpr (h ▸ nov_deg n a))
theorem cf_nvP {n j} (h : j < n) (a : ℕ → F) : cf F j (nvP n a) = a j := (cf_sum n a j).trans (if_pos h)
theorem Sym_congr (ze x) {c c' : ℕ → F} (h : ∀ n < 192, c n = c' n) (y v) : Sym kp ze x c y v = Sym kp ze x c' y v := by
  have a : ∀ j < 3, addRc c j = addRc c' j := fun j l => funext fun S => funext fun n => by rw [addRc, addRc, h _ (by omega)]
  have f : fwd kp x c = fwd kp x c' := by rw [fwd, fwd, a 0 (by decide), a 1 (by decide), a 2 (by decide)]
  have w : ∀ n q, view kp x c n q = view kp x c' n q := fun n q => by
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> simp only [view, f]
  simp only [Sym, symz, pl, w]
theorem pw_eq {c1 : Str} (rt) (l : 1760 ≤ c1.length) {j} (h : j < 113) : img (poOf c1 rt >>> (128 * j)) = pw c1 rt j := by
  have e : (sl c1 64 1696).length = 8 * 212 := by simp [sl]; omega
  have a : ∀ i < 226, lane (sl c1 64 1696 ++ sl rt 0 112) i = if i < 212 then lane c1 (8 + i) else lane rt (i - 212) := fun i k => by
    rw [lane_append _ e, sl, sl]
    split
    · rw [lane_take _ (by omega), lane_drop c1 8]
    · rw [lane_take _ (by omega), List.drop_zero]
  rw [poOf, img_word, ckw, pw, F.word, a _ (by omega), a _ (by omega)]
  by_cases g : j < 106
  · rw [if_pos g, if_pos (by omega), if_pos (by omega), F.word]; congr 3 <;> omega
  · rw [if_neg g, if_neg (by omega), if_neg (by omega), F.word, show 2 * j - 212 = 2 * (j - 106) by omega,
      show 2 * j + 1 - 212 = 2 * (j - 106) + 1 by omega]
theorem add0 {a b : F} : a + b = 0 ↔ a = b := CharTwo.add_eq_zero
namespace Tables
attribute [local irreducible] tab Xt lag
theorem geo_eq (z r : F) (n) : geo z r n = tab (n + 1) fun i => z * r ^ i := by
  induction n with
  | zero => simp [geo, tab, Array.ofFn_succ]
  | succ n ih => rw [geo, ih, tab_get _ n.lt_succ_self, mul_assoc, ← pow_succ, tab, tab, Array.ofFn_succ (n := n + 1)]; rfl
theorem at_get (T : Tables) (A : AW) : T.awAt A 33 = A.y0 ∧ (∀ j < 113, T.awAt A (1447 + j) = A.la[j]!) ∧ (∀ j < 316, T.awAt A (1560 + j) = A.X1[j]!) ∧
    (∀ j < 156, T.awAt A (1876 + j) = A.X2[j]!) ∧ (∀ j < T.NP3, T.awAt A (2032 + j) = A.X3[j]!) ∧
    (∀ j < 112, T.awAt A (T.PW + j) = A.WE[j / 4]! * A.gz[j % 4]!) ∧ (∀ j < 1664, T.awAt A (T.PAL + j) = A.AL[(j + 1600) % 1664]!) ∧
    (∀ j < 192, T.awAt A (T.PRC + j) = sum 4 fun s => if ubit RC[3 * s + j / 64]! (j % 64) then A.rw[s]! else 0) ∧
    (∀ j < 1792, T.awAt A (T.PT + j) = A.Xth[j]!) ∧ (∀ j < T.DL, T.awAt A (T.PS + j) = A.Psi[j]!) ∧
    ∀ j < T.DL, T.awAt A (T.PU + j) = A.xi * A.Xth[j]! := by
  obtain ⟨a, b, c, d, e, f⟩ : T.PW = 2032 + T.NP3 ∧ T.PAL = T.PW + 112 ∧ T.PRC = T.PAL + 1664 ∧ T.PT = T.PRC + 192 ∧ T.PS = T.PT + 1792 ∧
    T.PU = T.PS + T.DL := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro j l <;> unfold awAt <;>
    simp (disch := omega) only [if_neg, if_pos, Nat.add_sub_cancel_left]
variable {T : Tables} (k : T.Ok)
theorem checks (N : T.NPW = 113) (n : Cn) (x : Stmt) {w c1 rt m} (h : ∀ j, j = 33 ∨ 1447 ≤ j ∧ j < T.PC → w j = T.awAt (T.aw T.pre n x) j)
    (len : 1760 ≤ c1.length) (a : Alg T w c1 rt m) : Checks lay (inner x (poOf c1 rt) k) (T.el n) (nvP 316 (kw (m 2))) (nvP 156 (kw (m 3)))
      (nvP T.NP3 (kw (m 4))) (n.r0, n.r1, n.r2) (nvP 1624 (kw (m 5))) (nvP T.DL fun j => kw (m 5) (1624 + j)) n.th n.xi (mz (m 6)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ : T.PW = 2032 + T.NP3 ∧ T.PAL = T.PW + 112 ∧ T.PRC = T.PAL + 1664 ∧ T.PT = T.PRC + 192 ∧ T.PS = T.PT + 1792 ∧
    T.PU = T.PS + T.DL ∧ T.PC = (T.PU + T.DL + 3) / 4 * 4 ∧ T.NP3 = 5 * (4 * T.be + 1) - 4 ∧ T.DL = 93 + (4 * T.be + 1) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have b := k.n.2.1
  have Z := T.wts_is n
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := T.at_get (T.aw T.pre n x)
  have X : ∀ {o N e} {y : F}, 1447 ≤ o → o + N ≤ T.PC → N ≤ 2 ^ e → (∀ j < N, T.awAt (T.aw T.pre n x) (o + j) = (Xt y 1 e)[j]!) → ∀ j < N,
      w (o + j) = aeval y (Xp j) := fun a b c d j l => by rw [h _ (.inr (by omega)), d j l, Xt_get _ _ (by omega), one_mul]
  have E : ∀ {o N} {y : F} (f : ℕ → F), (∀ j < N, w (o + j) = aeval y (Xp j)) → ∑ j ∈ range N, f j * w (o + j) = (nvP N f).eval y :=
    fun f e => by rw [eval_nvP]; exact sum_congr rfl fun j l => by rw [e j (mem_range.mp l)]
  have x1 := E (kw (m 2)) (X (y := n.r0) (e := 9) (by omega) (by omega) (by decide) g2)
  have x2 := E (kw (m 3)) (X (y := n.r1) (e := 8) (by omega) (by omega) (by decide) g3)
  have x3 := E (kw (m 4)) (X (y := n.r2) (e := 10) (by omega) (by omega) (by omega) g4)
  have x4 := X (y := n.th) (e := 11) (by omega) (by omega) (by decide) g8
  have D := (grid x (poOf c1 rt) k).sum_D
  refine ⟨nvP_nd rfl _, nvP_nd rfl _, nvP_nd (d := 5 * (4 * T.be)) (by omega) _, nov_deg _ _, (nov_deg _ _).trans_le (Nat.cast_le.mpr (by omega)),
    by rw [rankF]; exact nov_deg _ _, (D 0 _).trans ((sum_nvP (n := 6) (by decide) (by decide) _).trans ?_),
    (D 1 _).trans ((sum_nvP (n := 5) (by decide) (by decide) _).trans ((add0.mp a.c2a).trans x1)), (D 2 _).trans (Eq.trans ?_ ((add0.mp a.c2b).trans x2)),
    ?_, ?_⟩
  · refine (add0.mp ((add_assoc _ _ _).symm.trans a.c1)).trans (Eq.trans ?_ (sum_y k Z x _ N).symm)
    refine congrArg₂ (· + ·) ((h _ (.inl rfl)).trans g0) (sum_congr rfl fun j l => ?_)
    rw [mem_range] at l
    rw [h _ (.inr (by omega)), g1 j l, pw_eq rt len l, mul_comm]; rfl
  · simp only [eval_nvP, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _)
  · have e : (fun i => (grid x (poOf c1 rt) k).ent i (nvP 1624 (kw (m 5)))) = ent (m 5) := funext fun i => by
      show (entIx i).elim 0 (cf F) _ = (entIx i).elim 0 _
      unfold entIx; split_ifs <;> first | rfl | exact cf_nvP (by omega) _
    refine Eq.trans ?_ (congrArg (· + _) ((sum_tm k Z x (poOf c1 rt) (ent (m 5)) ((grid x (poOf c1 rt) k).cZ (n.r0, n.r1, n.r2))).symm.trans
      (by rw [← e]; rfl)))
    refine x3.symm.trans (add0.mp (((add_comm _ _).trans (add_right_comm _ _ _)).trans (Eq.trans ?_ a.c3)))
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun j l => ?_) ?_) rfl) ?_
    · rw [mem_range] at l
      rw [h _ (.inr (by omega)), g6 _ (Nat.mod_lt _ (by decide)), show ((j + 64) % 1664 + 1600) % 1664 = j by omega, mul_comm]; rfl
    · refine Eq.trans (sum_congr rfl fun y l => ?_) (sum_blk 4 _ 28).symm
      rw [mul_sum]
      refine sum_congr rfl fun v o => ?_
      rw [mem_range] at l o
      rw [h _ (.inr (by omega)), g5 _ (by omega), show (4 * y + v) / 4 = y by omega, show (4 * y + v) % 4 = v by omega, mul_assoc,
        show (T.aw T.pre n x).gz[v]! = n.c[64 + v]! from tab_get _ o]
      refine congrArg₂ (· * ·) (by rw [aw]) (congrArg _ (Sym_congr _ _ (fun i l => ?_) _ _))
      rw [h _ (.inr (by omega)), g7 i l, sum_eq]
      refine (sum_blk 4 _ T.be).trans (sum_comm.trans (sum_congr rfl fun s o => ?_))
      rw [mem_range] at o
      rw [show (T.aw T.pre n x).rw[s]! = _ from tab_get _ o, sum_eq, Z.Lc, sum_congr rfl fun h l => lag_get' _ (by have := mem_range.mp l; omega)]
      show ∑ h ∈ _, _ * rcw (4 * h + s) i = _
      simp only [rcw, show ∀ h, (4 * h + s) % 4 = s from fun h => by omega]
      split
      · simp only [mul_one]; rfl
      · simp
    · have q : ∀ j < T.DL, kw (m 5) (1624 + j) * w (T.PS + j) = (T.aw T.pre n x).Psi[j]! * cf F j (nvP T.DL fun j => kw (m 5) (1624 + j)) :=
        fun j l => by rw [h _ (.inr (by omega)), g9 j l, cf_nvP l, mul_comm]
      rw [sum_congr rfl fun j l => q j (mem_range.mp l), Grid.Ψ, mul_sum, mul_sum, mul_sum]
      generalize (nvP T.DL fun j => kw (m 5) (1624 + j)) = v
      rw [show T.DL = 63 + (31 + 4 * T.be) by omega, sum_range_add, sum_range_add, aw]
      simp only [geo_eq, pow_eq, Z.La, Z.Lb, Z.Lc, lag_get' _ (Nat.succ_pos _), get_append, tab_size, ← pow_mul]
      refine congrArg₂ (· + ·) (sum_congr rfl fun d l => ?_) (congrArg₂ (· + ·) (sum_congr rfl fun d l => ?_) (sum_congr rfl fun d l => ?_)) <;>
        rw [mem_range] at l
      · rw [if_pos l, tab_get _ l, ← mul_assoc]; rfl
      · rw [if_neg (by omega), Nat.add_sub_cancel_left, if_pos l, tab_get _ l, ← mul_assoc]; rfl
      · rw [if_neg (by omega), Nat.add_sub_cancel_left, if_neg (by omega), Nat.add_sub_cancel_left, tab_get _ (by unfold m3; omega), ← mul_assoc,
          ← add_assoc]; rfl
  · have c := a.c4
    rw [sum_congr rfl fun i l => by rw [x4 i ((mem_range.mp l).trans (by decide)), add_mul], sum_add_distrib, add_assoc, add0] at c
    rw [mz, rd_nov, eval_add, eval_mul, eval_C, eval_nvP, eval_nvP, mul_sum]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (c.trans (congrArg₂ (· + ·) ?_ (sum_congr rfl fun j l => ?_)))
    · rw [sl, val_take, val_drop, show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        show 0 + 8 * (32 + 2 * (4 * i + 3)) = 2 ^ 8 + 64 * i + 48 by omega]; rfl
    · rw [← sum_subset (range_mono (by decide : 1624 ≤ 1752)) fun i _ l => by rw [if_neg (mt mem_range.mpr l), zero_mul]]
      exact sum_congr rfl fun i l => by rw [if_pos (mem_range.mp l)]
    · rw [mem_range] at l
      rw [h _ (.inr (by omega)), g10 j l, show (T.aw T.pre n x).Xth[j]! = _ from Xt_get _ _ (by omega : j < 2 ^ 11), one_mul, mul_left_comm]; rfl
theorem PC_ge : 1447 ≤ T.PC := by unfold PC PU PS PT PRC PAL PW; omega
/-- Alg → Chk, in the words of LeafV. -/
theorem chk (N : T.NPW = 113) (i : Item) (b : Body) (a : Alg T ((T.gw T.pre i).w[·]!) b.c1 b.rt b.m) (len : 1760 ≤ b.c1.length) :
    Chk k i.st.norm (i.co.take T.n6) b.c1 b.rt (b.ms 6) := by
  have := checks k N (T.cn (i.co.take T.n6)) i.st (fun j l => (gw_low _ (by have := T.PC_ge; omega)).trans (if_neg (by omega))) len a
  rw [show T.el _ = T.cL _ from funext (T.cn_c _), cn_R, cn_th, cn_xi] at this
  exact ⟨len, this⟩
omit k
theorem low {i : Item} (o : T.okW i) : Low ((T.gw T.pre i).w[·]!) i.st ((i.pl T)[·]!) := by
  have g : ∀ j < 1447, j ≠ 33 → (T.gw T.pre i).w[j]! = rawAt i.st (i.pl T) j := fun j l e =>
    (gw_low _ (l.trans_le T.PC_ge)).trans (if_pos ⟨l, e⟩)
  simp only [okW, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at o
  refine ⟨fun a l k m => ?_, fun k l => ⟨?_, ?_⟩, fun t l k m => ?_, fun e => ?_, fun h l => ?_, fun q l => ⟨(o.2 q l).1, fun j m => ?_, fun j m => ?_⟩⟩ <;>
    rw [g _ (by omega) (by omega), rawAt] <;> simp (disch := omega) only [if_neg, if_pos, Nat.add_sub_cancel_left]
  · congr 3 <;> omega
  · congr 2 <;> omega
  · rw [e]; rfl
  · congr 3 <;> omega
  · rw [show (447 + 25 * q + j - 447) / 25 = q by omega, show (447 + 25 * q + j - 447) % 25 = j by omega]
theorem low' {i : Item} (o : T.okW i) : Low ((T.gw T.pre i).w[·]!) i.st ((i.oct T).places.getD · 0) := by
  have := low o
  rwa [show ((i.pl T)[·]! : ℕ → ℕ) = ((i.oct T).places.getD · 0) from funext fun q => by simp [Item.pl, Item.oct]] at this
end Tables
end ByteValidator
#print axioms ByteValidator.Tables.chk
#print axioms ByteValidator.Tables.low'
