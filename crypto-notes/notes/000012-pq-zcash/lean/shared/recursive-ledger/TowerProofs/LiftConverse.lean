import TowerProofs.LiftProgramChange
import TowerProofs.DisjointUnionConverse
import TowerProofs.UnionLaneProgram
/-! The converse of lx: if the program is the disjoint union of A and B and the rows of the lift, nothing more, two leaves that pass and a listed anchor within the bound meet all rows. -/
set_option synthInstance.maxSize 2000
namespace TowerProofs.KeccakPrograms.Prog
open SlotProgramsModel Finset
variable (U : Prog) (la x n : ℕ)
/-- past the n wires of the union: the range row of the index lane x, the rows of the bound, the two table rows, no other row; the union does not read x, x + 2 -/
def rest : Bool := let b := U.n0 la; let m := 2 ^ (la - la / 2); let G := b - (6 * la + 3) + 2 * la; let R := G + la + 1 + 2 * la; (U.cut n).only (· ∉ [x, x + 2]) &&
  (n + 1 < b ∧ (∀ k < la, 0 < k → (U.cut b).mon x 1 (G + k) = some [(32 + k, true)]) ∧ U.az.filter (n ≤ ·) = (n + 1) :: List.range' R la ++ [R + la + 1, b + (m + 1), b + (m + 2) + (m + 1)] ∧ U.w[n + 1]? = some (.sum 0 [(1, n)] [])) &&
  match U.w[n]? with | some (.view t a c) => a = [x] ∧ c = [x + 2] ∧ ∀ j ∈ List.range 128, (U.mp.getD t #[]).getD j 0 = if j % 16 < la ∧ j < 48 ∧ j ≠ 32 then 0 else Q.of (2 ^ j) | _ => false
variable {U la x n} {ln ln' pub : ℕ → K} {val : ℕ → Q}
theorem lanes {p} (o : U.only p = true) (e : ∀ i, p i → ln' i = ln i) (s : U.Sat ln pub val) : U.Sat ln' pub val ∧ ∀ c < U.ncall, gate ln' c = gate ln c := by
  simp only [only, Bool.and_eq_true, List.all_eq_true, List.mem_range, Array.all_eq_true_iff_forall_mem, List.forall_mem_append] at o
  have z := fun y (m : ∀ x ∈ y, p x = true) => Emb.xs_congr y fun x n => e x (m x n)
  refine ⟨⟨fun i y u => (s.1 i y u).trans ?_, s.2.1, fun r m => by rw [z _ (o.1.2 r m).1, z _ (o.1.2 r m).2]; exact s.2.2 r m⟩, fun c l => Prod.ext (funext fun i => e _ (o.2 _ (by omega))) (funext fun i => e _ (o.2 _ (by omega)))⟩
  have := o.1.1.1 _ (Array.mem_of_getElem? u); rcases y with _ | _ | _; rotate_left; rfl; rfl
  simp only [List.all_eq_true, List.forall_mem_append] at this; simp only [wv, z _ this.1, z _ this.2]
theorem lxC {u v T} (h : U.lfOk la x u v = true) (s : ∀ i y, (U.withT la T).w[i]? = some y → val i = wv (U.withT la T) ln pub val y) (c : (U.cut (U.n0 la)).Sat ln pub val) :
    ∀ e < 2, val (U.n0 la + e * (2 ^ (la - la / 2) + 2) + (2 ^ (la - la / 2) + 1)) = SlotProgramsModel.q2 (ln (16 + 4 * e)) (ln (18 + 4 * e)) + T (2 * ((ln x).toNat % 2 ^ la) + e) := fun e l => by
  simp only [lfOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv, hu⟩, i0⟩, h⟩ := h
  obtain ⟨⟨h1, h2, -⟩, h4⟩ := h e l
  have md : ∀ i < 2 ^ (la - la / 2) + 2, let j := U.n0 la + e * (2 ^ (la - la / 2) + 2) + i - U.n0 la; j % (2 ^ (la - la / 2) + 2) = i ∧ j / (2 ^ (la - la / 2) + 2) = e := fun i m => by
    rw [add_assoc, Nat.add_sub_cancel_left]; exact ⟨by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt m], by rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt m, zero_add]⟩
  have t : ∀ i < 2 ^ (la - la / 2), val (U.n0 la + e * (2 ^ (la - la / 2) + 2) + (i + 1)) = T (2 * (i * 2 ^ (la / 2) + (ln x).toNat / 2 ^ 0 % 2 ^ (la / 2)) + e) := fun i m => by
    have := s _ _ (re_get (h4 i m)); rw [(md _ (by omega)).1, (md _ (by omega)).2, if_pos (by omega)] at this
    rw [this, ← pick hv c fun k => T (2 * (i * 2 ^ (la / 2) + k) + e)]; simp only [Wire.re, wv, List.map_nil, dotV, ReferenceVerifier.Vk.dotV_eq, zero_add, List.sum_nil, add_zero]
    exact congrArg List.sum (List.ext_getElem (by simp) fun k _ _ => by simp [mul_comm])
  have r := s _ _ (re_get h2); rw [(md _ (by omega)).1, if_neg (by omega)] at r
  have w : val _ = wv U ln pub val (.view 0 [16 + 4 * e] [18 + 4 * e]) := (s _ _ (re_get h1)).trans (by split <;> rfl)
  simp only [Wire.re, wv, List.map_cons, List.map_nil, ReferenceVerifier.Vk.dotV_eq, List.map_map, Function.comp_def, Prod.map, List.sum_cons, List.sum_nil, one_mul, zero_add, add_zero, w, ap, xs, BitVec.xor_zero] at r
  rw [pick hu c, t _ (Nat.mod_lt _ (Nat.two_pow_pos _)), (Q.apl_congr _ _ i0).trans (Q.apl_id _), pow_zero, Nat.div_one, add_comm (_ * 2 ^ _), mul_comm _ (2 ^ (la / 2)), ← Nat.mod_mul, ← pow_add, Nat.add_sub_cancel' (Nat.div_le_self ..)] at r; simpa using r
theorem pub4 {e : Emb} {V r p} (h : e.ok V U r = true) (s : U.Sat ln pub val) (a : ∀ k < 4, p k = pub k) : U.Sat ln p val := ⟨fun i y u => (s.1 i y u).trans (by
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1 (y, i) (List.mem_zipIdx_iff_getElem?.2 (by simpa using u))
  rcases y with _ | _ | _; rfl; rfl
  dsimp only at this; generalize V.w[e.w0 + i]? = z at this; rcases z with _ | _ | _ | _ <;> simp only [Emb.w1, Bool.false_eq_true, decide_eq_true_eq] at this; simp only [wv, a _ this.1]), s.2⟩
/-- bits of the index j, of the bound u, borrows -/
def bts (la j u i : ℕ) : Bool := if i < 16 then j.testBit i else if i < 32 then u.testBit (i - 16) else i < 32 + la ∧ u % 2 ^ (i - 32) < j % 2 ^ (i - 32)
theorem bdC {j u} (h : U.bdOk la x = true) (g : ∀ k < la, 0 < k → U.mon x 1 (U.w.size - (6 * la + 3) + 2 * la + k) = some [(32 + k, true)]) (s : ∀ i y, U.w[i]? = some y → val i = wv U ln pub val y)
    (e : ∀ i < 64, (ln x).getLsbD i = bts la j u i) (l : j ≤ u ∧ u < 2 ^ la) (p : SlotProgramsModel.q2 (pub 8) 0 = Q.of u) : let R := U.w.size - (6 * la + 3) + 2 * la + la + 1 + 2 * la; (∀ k < la, val (R + k) = 0) ∧ val (R + la + 1) = 0 := by
  simp only [bdOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨n, g0, g1, w, r, -⟩, h⟩ := h; generalize U.w.size - (6 * la + 3) = b at *
  have bt : ∀ {i z}, U.mon x 1 i = some [(z, true)] → z < 64 → val i = if bts la j u z then 1 else 0 := fun m q => by
    rw [mon_ok (U := { U with az := [], fx := [] }) (x := x) ⟨s, nofun, nofun⟩ 1 _ _ m]; simp [e _ q]
  have a : ∀ k < la, val (b + k) = (if j.testBit k then 1 else 0) ∧ val (b + la + k) = if u.testBit k then 1 else 0 := fun k q =>
    ⟨by rw [bt (h k q).1 (by omega), bts, if_pos (show k < 16 by omega)], by rw [bt (h k q).2.1 (by omega), bts, if_neg (show ¬ 16 + k < 16 by omega), if_pos (show 16 + k < 32 by omega), Nat.add_sub_cancel_left]⟩
  have G : ∀ k ≤ la, val (b + 2 * la + k) = if u % 2 ^ k < j % 2 ^ k then 1 else 0 := fun k q => by
    rcases q.eq_or_lt with rfl | q; rw [s _ _ g1, Nat.mod_eq_of_lt l.2, Nat.mod_eq_of_lt (l.1.trans_lt l.2), if_neg l.1.not_gt]; rfl
    rcases k with _ | k; rw [s _ _ g0]; simp [Nat.mod_one, wv, dotV]
    rw [bt (g _ q k.succ_pos) (by omega), bts, if_neg (show ¬ 32 + (k + 1) < 16 by omega), if_neg (show ¬ 32 + (k + 1) < 32 by omega), Nat.add_sub_cancel_left]; simp [q]
  refine ⟨fun k q => ?_, ?_⟩
  · obtain ⟨-, -, x3, x4, x5, -⟩ := h k q; have := Nat.mod_lt u (Nat.two_pow_pos k); have := Nat.mod_lt j (Nat.two_pow_pos k)
    simp only [s _ _ x5, wv, dotV, List.map_cons, List.map_nil, Prod.map, s _ _ x3, s _ _ x4, one_mul, add_zero, a k q, G k q.le, G (k + 1) q, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases j.testBit k <;> cases u.testBit k <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero, Nat.add_lt_add_iff_right, Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]
  have : ∀ n ≤ la, ((List.range n).map fun k => Q.of (2 ^ k) * val (b + la + k)).sum = Q.of (u % 2 ^ n) := fun n => by
    induction n with
    | zero => intro _; rw [pow_zero, Nat.mod_one]; rfl
    | succ n i =>
      intro q; rw [List.range_succ, List.map_append, List.sum_append, i (by omega), List.map_singleton, List.sum_singleton, (a n q).2, Nat.mod_pow_succ, ← Nat.toNat_testBit]
      cases u.testBit n; simp
      rw [if_pos rfl, mul_one, add_comm, of_add (Nat.mod_lt _ (Nat.two_pow_pos n)), add_comm, Bool.toNat_true, mul_one]
  simp only [s _ _ r, wv, ReferenceVerifier.Vk.dotV_eq, List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.sum_cons, List.sum_nil, one_mul, zero_add, add_zero, s _ _ w, this la le_rfl, p, Nat.mod_eq_of_lt l.2, CharTwo.add_self_eq_zero]
/-- the converse of the lift: if the program is the disjoint union of A and B and the rows of the lift, nothing more, then two leaves that pass and a listed anchor within the bound meet all rows -/
theorem lc {k : ReferenceVerifier.Vk} (S : k.Sched) {u v T j b} (e : k.P = U.withT la T) (h : (U.lfOk la x u v && (U.cut (U.n0 la)).bdOk la x) = true) (r : U.rest la x n = true) (s : (U.cut n).Sat ln pub val) (c : 0 < U.ncall) (l : j ≤ b ∧ b < 2 ^ la) (p : SlotProgramsModel.q2 (pub 8) 0 = Q.of b)
    (a : ∀ e < 2, SlotProgramsModel.q2 (ln (16 + 4 * e)) (ln (18 + 4 * e)) = T (2 * j + e)) : ∃ ln', k.P.Sat ln' pub (k.wval ln' pub) ∧ ∀ c < U.ncall, gate ln' c = gate ln c := by
  simp only [rest, Bool.and_eq_true, decide_eq_true_eq] at r
  obtain ⟨⟨o, n1, n2, z, r1⟩, r⟩ := r; obtain ⟨h, bo⟩ := Bool.and_eq_true_iff.1 h; have n3 : la ≤ 15 := (of_decide_eq_true (Bool.and_eq_true_iff.1 bo).1).1
  have sz : (U.cut (U.n0 la)).w.size = U.n0 la := by simp [cut, n0]
  have tb : ∀ {a i}, a < 2 ^ la → la ≤ i → a.testBit i = false := fun a i => Nat.testBit_lt_two_pow (a.trans_le (Nat.pow_le_pow_right two_pos i))
  split at r; swap; cases r
  next t _ _ r0 =>
  obtain ⟨rfl, rfl, r2⟩ := of_decide_eq_true r
  obtain ⟨ln', e0, e1, e2⟩ : ∃ f : ℕ → K, (∀ i, i ∉ [x, x + 2] → f i = ln i) ∧ (∀ i < 64, (f x).getLsbD i = bts la j b i) ∧ f (x + 2) = 0 := ⟨fun i => if i = x then .ofNat 64 (Nat.ofBits fun i : Fin 64 => bts la j b i) else if i = x + 2 then 0 else ln i, fun i m => by simp_all,
    fun i m => by simp only [if_true, BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ m, m, decide_true, Bool.true_and], by simp⟩
  have e3 : (ln' x).toNat % 2 ^ la = j := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow]; by_cases m : i < la; exacts [by rw [decide_eq_true m, Bool.true_and]; exact (e1 i (by omega)).trans (if_pos (by omega)), by rw [decide_eq_false m, tb (l.1.trans_lt l.2) (by omega)]; rfl]
  obtain ⟨s, g⟩ := lanes o (fun i m => e0 i (of_decide_eq_true m)) s
  have w := fun i y => ReferenceVerifier.Vk.wval_eq S ln' pub (i := i) (x := y)
  have lo : ∀ i y, i < U.n0 la → U.w[i]? = some y → k.P.w[i]? = some y := fun i y l u => by rw [e, withT, re_get u, if_neg (by omega)]; cases y <;> rfl
  have ct : ∀ {m i y}, (U.cut m).w[i]? = some y ↔ i < m ∧ U.w[i]? = some y := fun {m i y} => by
    simp only [cut, Array.getElem?_extract, zero_add, Option.ite_none_right_eq_some]; exact and_congr_left fun u => by have := (Array.getElem?_eq_some_iff.1 u).1; omega
  have wu : ∀ y f, wv k.P ln' pub f y = wv U ln' pub f y := fun y f => by rw [e]; cases y <;> rfl
  have q : ∀ i < n, k.wval ln' pub i = val i := fun i => Nat.strong_induction_on i fun i ih m => by
    obtain ⟨y, u⟩ : ∃ y, U.w[i]? = some y := ⟨_, Array.getElem?_eq_getElem (by unfold n0 at n1; omega)⟩
    rw [w _ _ (lo i y (by omega) u), s.1 i y (ct.2 ⟨m, u⟩), wu]; rcases y with _ | _ | _; rfl; swap; rfl
    have := S.refs _ _ _ _ (lo i _ (by omega) u)
    simp only [wv]; congr 1; congr 1
    exacts [List.map_congr_left fun t b => have := this.1 t b; Prod.ext rfl (ih _ this (by omega)), List.map_congr_left fun t b => have := this.2 t b; Prod.ext (ih _ this.1 (by omega)) (ih _ this.2 (by omega))]
  have wc : ∀ i y, (U.cut (U.n0 la)).w[i]? = some y → k.wval ln' pub i = wv (U.cut (U.n0 la)) ln' pub (k.wval ln' pub) y := fun i y u => (w _ _ (lo i y (ct.1 u).1 (ct.1 u).2)).trans ((wu ..).trans (by cases y <;> rfl))
  have bd := bdC bo (sz.symm ▸ n2) wc e1 l p; rw [sz] at bd
  have az : ∀ i ∈ U.az, i < U.n0 la → k.wval ln' pub i = 0 := fun i m b' => by
    by_cases d : i < n; exact (q i d).trans (s.2.1 i (List.mem_filter.2 ⟨m, decide_eq_true d⟩))
    have : i ∈ _ := z ▸ List.mem_filter.2 ⟨m, decide_eq_true (not_lt.1 d)⟩
    simp only [List.mem_cons, List.mem_append, List.mem_range', List.not_mem_nil, or_false, one_mul] at this; generalize 2 ^ (la - la / 2) = M at this
    obtain (rfl | ⟨_, u, rfl⟩) | rfl | u := this; rotate_left; exact bd.1 _ u; exact bd.2; omega
    rw [w _ _ (lo _ _ b' r1)]; simp only [wv, List.map_cons, List.map_nil, ReferenceVerifier.Vk.dotV_eq, List.sum_cons, List.sum_nil, one_mul, zero_add, add_zero]
    rw [w _ _ (lo _ _ (by omega) r0), wu, wv, ap, Q.apl_congr _ _ fun j m => r2 j (List.mem_range.2 m), KL.apl_eq]
    refine sum_eq_zero fun i _ => ?_
    split; simp
    rw [KL.q2_bit]; simp only [xs, e2, BitVec.xor_zero]; split; swap; simp [toK]
    rw [show ln' x ^^^ 0 = ln' x from BitVec.xor_zero, e1 i ‹_›, show bts la j b i = false by
      unfold bts; split; exact tb (l.1.trans_lt l.2) (by omega)
      split; exact tb l.2 (by omega)
      exact decide_eq_false fun u => by rw [show i = 32 by omega] at u; simp [Nat.mod_one] at u]; simp [toK]
  have y := lxC (T := T) h (e ▸ w) ⟨wc, fun i m => az i (List.mem_filter.1 m).1 (of_decide_eq_true (List.mem_filter.1 m).2), s.2.2⟩
  have f : ∀ i : Fin 25, ln' (2 * i) = ln (2 * i) := fun i => by simpa only [gate, mul_zero, zero_add] using congrFun (congrArg Prod.fst (g 0 c)) i
  refine ⟨ln', ⟨w, fun i m => ?_, e ▸ s.2.2⟩, g⟩
  rw [e] at m; replace m : i ∈ U.az := m
  by_cases d : i < U.n0 la; exact az i m d
  have : i ∈ _ := z ▸ List.mem_filter.2 ⟨m, decide_eq_true (by omega : n ≤ i)⟩
  simp only [List.mem_cons, List.mem_append, List.mem_range', List.not_mem_nil, or_false, one_mul] at this
  obtain (b | ⟨_, u, rfl⟩) | rfl | rfl | rfl := this; omega; exact bd.1 _ u; exact bd.2
  · have := y 0 two_pos; rw [zero_mul, add_zero, e3, ← a 0 two_pos, show ln' (16 + 4 * 0) = ln (16 + 4 * 0) from f 8, show ln' (18 + 4 * 0) = ln (18 + 4 * 0) from f 9] at this; exact this.trans (CharTwo.add_self_eq_zero _)
  · have := y 1 one_lt_two; rw [one_mul, e3, ← a 1 one_lt_two, show ln' (16 + 4 * 1) = ln (16 + 4 * 1) from f 10, show ln' (18 + 4 * 1) = ln (18 + 4 * 1) from f 11] at this; exact this.trans (CharTwo.add_self_eq_zero _)
#print axioms lc
end TowerProofs.KeccakPrograms.Prog
