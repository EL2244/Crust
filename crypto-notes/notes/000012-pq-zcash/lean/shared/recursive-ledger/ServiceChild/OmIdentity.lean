import ServiceChild.PolynomialTest
/-! The test omOk gives the om identity on values. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildRows
open TowerProofs TowerProofs.KeccakLincheck TowerProofs.OracleLayers TowerProofs.IndexMaps CompiledCircuits.ServiceOmPolys
open CompiledCircuits.ServiceOmTransport (omG)
local notation "RR" => CompiledCircuits.SignatureRow.R
set_option maxRecDepth 8000
variable {F : Type} [Field F] [Fintype F] [CharP F 2] (v : ℕ → ℕ → F)
@[reducible] noncomputable def opF (X Y : F) : CompiledCircuits.ServiceOmTransport.Ops F := ⟨(· + ·), fun a b c _ => (a.zipWith (· * ·) b).sum + c, id, (Y * ·), id, fun c a => io X ⟨c⟩ * a, 0, 1, 0⟩
def mv (n : ℕ) : F := if n = 0 then 0 else (n.primeFactorsList.map fun p => v (PR.idxOf p / 32) (PR.idxOf p % 32)).prod
def den (a : Po) : F := (List.map (mv v) a).sum
variable {v}
theorem mv_mul (a b) : mv v (a * b) = mv v a * mv v b := by
  by_cases x : a = 0; simp [mv, x]
  by_cases y : b = 0; simp [mv, y]
  simp only [mv, x, y, mul_eq_zero, or_self, if_false, ((Nat.perm_primeFactorsList_mul x y).map _).prod_eq, List.map_append, List.prod_append]
theorem den_add (a b) : den v (a + b) = den v a + den v b := (congrArg _ List.map_append).trans List.sum_append
theorem den_0 : den v 0 = 0 := rfl
theorem den_1 : den v 1 = 1 := by simp [den, mv, show (1 : Po) = [1] from rfl]
theorem den_mul : ∀ a b, den v (a * b) = den v a * den v b
  | [], _ => (zero_mul _).symm
  | x :: a, b => (den_add (List.map _ b) (@HMul.hMul Po Po Po _ a b)).trans (by
    rw [den_mul a b, show den v (x :: a) = mv v x + den v a from rfl, add_mul]; exact congrArg (· + _) ((congrArg _ (List.map_map.trans (List.map_congr_left (f := mv v ∘ Nat.mul x) (g := fun y => mv v x * mv v y) fun y _ => mv_mul x y))).trans (List.sum_map_mul_left ..)))
theorem den_sL : ∀ l, den v (sL l) = (l.map (den v)).sum
  | [] => rfl
  | a :: l => (den_add a (sL l)).trans (congrArg _ (den_sL l))
theorem den_sm (n f) : den v (sm n f) = ∑ i ∈ range n, den v (f i) := by rw [sm, den_sL, List.map_map]; rfl
theorem paired_ok : ∀ l, paired l = true → den v l = 0
  | [], _ => rfl
  | [_], h => by cases h
  | a :: b :: l, h => by
    rw [paired] at h; split at h; swap; cases h
    show mv v a + (mv v b + den v l) = 0; rw [‹a = b›, paired_ok l h, add_zero, CharTwo.add_self_eq_zero]
theorem den_ite (b : Bool) (a) : den v (if b then a else 0) = den v a * bK b := by cases b <;> simp [bK, den_0]
variable (k : 512 ≤ PR.length)
include k
theorem den_at {s i} (a : s < 16) (b : i < 32) (e) : den v (atm s i e) = v s i ^ e := by
  have l : 32 * s + i < PR.length := by omega
  have p : PR[32 * s + i].Prime := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem l)).2
  rw [atm, show PA.getD _ 0 = PR[32 * s + i] by simp [PA, l]]
  refine (add_zero _).trans ?_
  induction e with
  | zero => simp [mv]
  | succ e ih => rw [pow_succ, mv_mul, ih, mv, if_neg p.ne_zero, Nat.primeFactorsList_prime p, List.map_singleton, List.prod_singleton, (show PR.Nodup from List.nodup_range.filter _).idxOf_getElem _ l, show (32 * s + i) / 32 = s by omega, show (32 * s + i) % 32 = i by omega, pow_succ]
theorem den_a1 {s i} (a : s < 16) (b : i < 32) : den v (atm s i) = v s i := (den_at k a b 1).trans (pow_one _)
theorem den_xk (c) : den v (xk c) = io (v 0 0) c := by simp only [xk, den_sm, den_ite, den_at k (show 0 < 16 by omega) (show 0 < 32 by omega), io]
theorem den_e1 {i} (a : i < 32) (b) : den v (e1 i b) = if b % 2 = 0 then 1 - v 0 i else v 0 i := by unfold e1; split <;> simp [den_add, den_1, den_a1 k _ a, CharTwo.sub_eq_add]
theorem den_hom : @CompiledCircuits.ServiceOmTransport.Hom Po F _ (opF (v 0 0) (v 0 1)) (den v) := @CompiledCircuits.ServiceOmTransport.Hom.mk Po F _ (opF (v 0 0) (v 0 1)) _ den_add
  (fun a b c _ => (den_add _ c).trans (congrArg (· + _) (by rw [den_sL, List.map_zipWith, List.zipWith_map]; simp only [den_mul]))) (fun _ => rfl) (fun a => (den_mul _ a).trans (by rw [den_a1 k (by omega) (by omega)]; rfl))
  (fun _ => rfl) (fun c a => (den_mul _ a).trans (by rw [den_xk k]; rfl)) rfl den_1 rfl
theorem den_R {s n} (a : s < 16) (b : n ≤ 32) : (RR n (atm s)).map (den v) = RR n (v s) := (CompiledCircuits.ServiceOmTransport.mR ..).trans (List.map_congr_left fun i m => den_a1 k a ((List.mem_range.mp m).trans_le b))
variable {u : ℕ → F} (hu : ∀ w < 512, ∀ z < 64, den v (Up w z) = u (z + 64 * w))
include hu
attribute [local irreducible] ip
theorem den_vw {e : Pd} (b : e.w < 512 ∧ (e.vw ≠ 0 → e.j < 64)) : den v (vwP e) = ev u (vw (v 0 0) e) := by
  rw [vwP, vw, map_smul, den_mul, den_xk k, smul_eq_mul]; refine congrArg _ ?_; split
  · rw [map_sum, den_sm]; exact sum_congr rfl fun z m => by have m := mem_range.mp m; rw [map_smul, ev_bt u ⟨b.1, m⟩, den_mul, den_ite, den_at k (by omega) (by omega), hu _ b.1 _ m, smul_eq_mul]
  · rw [ev_bt u ⟨b.1, b.2 ‹_›⟩, hu _ b.1 _ (b.2 ‹_›)]
theorem den_sv (s) (l : List Pd) (h : ∀ e ∈ l, e.w < 512 ∧ (e.vw ≠ 0 → e.j < 64)) : den v (svP s l) = ip 15 (sv (v 0 0) s l) u := by
  rw [← ev_ap, svP, den_sL, sv]
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, map_add]; rw [ih fun x m => h x (.tail _ m)]
    by_cases c : e.src = s; rw [if_pos c, if_pos c, den_vw k hu (h e (.head _))]; rw [if_neg c, if_neg c, map_zero, den_0]
theorem den_t3 (s t q) (e : v 0 6 = v 0 5 ^ 2) : den v (t3P s t q) = ∑ j ∈ range 3, v 0 5 ^ j * ip 15 (s3 (v 0 0) (v 0 1) s t j q) u := by
  have : ∀ j, den v (sm 3 fun c => atm 0 1 c * svP s (pk8 t q (3 * j + c))) = ip 15 (s3 (v 0 0) (v 0 1) s t j q) u := fun j => by
    rw [← ev_ap, s3, map_sum, den_sm]; exact sum_congr rfl fun c _ => by rw [den_mul, den_at k (by omega) (by omega), den_sv k hu _ _ fun e m => have := facts _ (pk8_mem m).2; ⟨this.1, this.2.1⟩, map_smul]; rfl
  simp only [t3P, den_add, den_mul, this, den_a1 k (show 0 < 16 by omega) (show 5 < 32 by omega), den_a1 k (show 0 < 16 by omega) (show 6 < 32 by omega), e, sum_range_succ, range_zero, sum_empty]; ring
omit k in
theorem den_br {p z} (l : p < 384 ∧ z < 64) : let y := br hv bt1 p z; let x := br hvP Up p z; ip 15 y.1 u = den v x.1 ∧ ip 15 y.2.1 u = den v x.2.1 ∧ ip 15 y.2.2 u = den v x.2.2 :=
  br_map (R := fun a b => ev u a = den v b) (map_zero _) (fun a b => (map_add ..).trans ((congrArg₂ _ a b).trans (den_add ..).symm))
    (nv_rel (R := fun (a : ℕ → ℕ → F) (b : ℕ → Po) => ∀ z < 32, ev u (a z) = den v (b z)) (fun h z l => by split; exacts [map_zero _, by rw [ev_bt u (by omega), hu _ (by omega) _ (by omega)]])
      fun a c a' c' r _ p q z _ => by rw [map_add, den_add, p _ (by omega), q _ (by omega)]) (fun w a z b => (ev_bt u ⟨a, b⟩).trans (hu w a z b).symm) l
theorem den_SP {r j pk cd} {a : F × List F × F × F} {s xz y : List F} (l : a.2.1.drop (r + j) = xz ++ y ∧ xz.length = 6 ∧ y.length = 9 ∧ s.length = 4) (e : v 0 2 = a.2.2.1 ∧ v 0 5 = a.1 ^ 2 ^ (r + j + 9) ∧ v 0 6 = v 0 5 ^ 2 ∧
    v 0 3 = mle (a.2.1.take (r + j)) (rf (r + j) a.1 1) ∧ v 0 4 = mle (a.2.1.take (r + j)) (rf (r + j) a.1 2) ∧ v 11 = eqT s) (hq : ∀ q < 512, den v (Eqq q) = eqT y q) (hz : ∀ z < 64, den v (Ez z) = eqT xz z) :
    den v SP = ip 15 ((hcChild (v 0 0) (v 0 1) r j pk cd).om a s (back (v 0 14) (v 8) (v 9) (v 10))) u := by
  set H := hcChild (v 0 0) (v 0 1) r j pk cd
  have sm' : ∀ {ι : Type} (r : List F) (T : Finset ι) (G : ι → ℕ → F), (mle r fun i => ∑ j ∈ T, G j i) = ∑ j ∈ T, mle r (G j) := fun r T G => by simpa [mle] using folds_sum T (fun _ => 1) G r 0
  have mr : ∀ (r : List F) (f : ℕ → F) c, (mle r fun i => f i * c) = mle r f * c := fun r f c => by simpa only [mul_comm] using mle_cmul r c f
  have ri : ip 15 (H.rd a) u = mle (a.2.1.drop H.o) fun y => let z := y % 2 ^ 6; let q := y / 2 ^ 6; let r := fun k => mle (a.2.1.take H.o) (rf H.o a.1 k)
      H.t3 a (fun j => ip 15 (H.C 0 j z q) u) + r 1 * H.t3 a (fun j => ip 15 (H.C 1 j z q) u) + r 2 * H.t3 a (fun j => ip 15 (H.C 2 j z q) u) + a.2.2.1 * ip 15 (H.A z q) u + a.2.2.1 ^ 2 * H.t3 a fun j => ip 15 (H.B j z q) u := by
    simp only [ip, RlS.rd, ← mr, ← sm', RlS.t3, add_mul, sum_add_distrib, mul_sum, sum_mul, mul_assoc, sum_comm (t := range 3)]
  have a0 := fun i (b : i < 32) => den_at (v := v) k (show 0 < 16 by omega) b
  rw [SP, den_add, den_add, show ip 15 (H.om a s _) u = ip 15 (fun i => mle s fun l => back (v 0 14) (v 8) (v 9) (v 10) (wire 15 (H.pl l) (Pi.single i 1))) u + ip 15 (H.rd a) u from map_add (ev u) _ _, ri]
  refine congrArg₂ _ ?_ ?_
  · rw [ip]; simp only [← mr, ← sm']; rw [mle_eq, l.2.2.2, ip, den_sm]
    refine sum_congr rfl fun i m => ?_
    have t := (back_lin (v 0 14) (v 8) (v 9) (v 10)).aff 15 (H.pl i); have t1 := t.1 u
    simp only [ip, cf, t.2, add_zero, zero_add] at t1
    rw [← t1, den_mul, den_a1 k (by omega) (by have := mem_range.mp m; omega), e.2.2.2.2.2, back, dt, sum_product, den_sm]
    refine congrArg _ (sum_congr rfl fun b n => (den_sm ..).trans (sum_congr rfl fun z o => ?_))
    have n := mem_range.mp n; have o := mem_range.mp o
    rw [den_mul, den_mul, den_mul, den_mul, a0 _ (by omega), den_a1 k (by omega) (by omega), den_a1 k (by omega) (by omega), den_a1 k (by omega) (by omega), ← KeccakPerm.linB_map (den v) den_add]
    refine congrArg _ (lin_congr (fun c _ z t => ?_) _ _)
    have : ∀ w, (if c < 21 then inSrc i c else none) = some w → w < 512 := fun w => by unfold inSrc; split_ifs <;> simp <;> omega
    show _ = Option.elim (if c < 21 then inSrc i c else none) _ _
    cases g : if c < 21 then inSrc i c else none with
    | none => rfl
    | some w => have := this w g; exact (hu w this z t).trans (if_pos (by omega)).symm
  rw [show H.o = r + j from rfl, l.1, mle_app, l.2.1, mle_eq, l.2.2.1, ip, show 2 ^ 9 = 128 + 384 from rfl, sum_range_add, den_sm, den_sm]
  refine congrArg₂ _ (sum_congr rfl fun q m => ?_) (sum_congr rfl fun p m => ?_) <;> have m := mem_range.mp m <;> rw [den_mul, hq _ (by omega)] <;> refine congrArg _ ?_
  · refine Eq.trans ?_ ((RlS.mc xz _).symm.trans (mle_congr fun z t => by rw [l.2.1] at t; simp only [dm t, H, hcChild, m, if_true, RlS.t3]; rfl))
    simp only [den_add, den_mul, den_t3 k hu _ _ _ e.2.2.1, a0, Nat.reduceLT, pow_one, den_sv k hu 0 _ fun x (m : x ∈ pk8 0 q 0) => have := facts _ (pk8_mem m).2; ⟨this.1, this.2.1⟩, e.1, e.2.1, e.2.2.2.1, e.2.2.2.2.1]
  · rw [mle_eq, l.2.1, ip, den_sm]
    refine sum_congr rfl fun z t => ?_
    have t : z < 2 ^ 6 := mem_range.mp t
    obtain ⟨b1, b2, b3⟩ := den_br hu ⟨m, t⟩
    simp only [den_add, den_mul, hz z t, a0, Nat.reduceLT, pow_one, e.1, ← b1, ← b2, ← b3, dm t, H, hcChild, show ¬ 128 + p < 128 by omega, if_false, RlS.t3, Nat.add_sub_cancel_left, sum_range_succ, range_zero, sum_empty]
    simp [show ip 15 0 u = 0 from map_zero (ev u)]
omit k hu
/-- The OM identity on values -/
theorem om_val {S} (h : omOk S = true) (X Y : F) {r j pk cd} {a : F × List F × F × F} {s a8 a4 zl z2 T : List F} {u0 y0 y1 y2 y3 y4 y5 y6 x y8 p0 p6 p7 p8 p9 c} {ey fl fh : ℕ → F} (e : a.2.1.drop (r + j) = a8 ++ (a4 ++ [u0]) ++ [y0, y1, y2, y3, y4, y5, y6, x, y8])
    (l : s.length = 4 ∧ a8.length = 3 ∧ a4.length = 2 ∧ zl.length = 3 ∧ z2.length = 2 ∧ T.length = 5) : let th := a.1 ^ 2 ^ (r + j + 9); let f := fun k => mle (a.2.1.take (r + j)) (rf (r + j) a.1 k)
    @omG F (opF X Y) S a.2.2.1 (f 1) (f 2) x y0 y1 u0 p0 p6 p7 c y8 y6 p9 [1, th, th ^ 2] (RR 4 (eqT [y0, y1])) (RR 4 (eqT [y2, y3])) (RR 8 (eqT [y4, y5, y6])) (RR 16 (eqT s)) (RR 8 (eqT zl)) (RR 4 (eqT z2)) (RR 2 (eqT [p0])) (RR 4 (eqT [p6, p7])) (RR 4 (eqT [p8, p9])) (RR 32 (eqT T))
      (RR 8 (eqT a8)) (RR 4 (eqT a4)) (RR 5 ey) (RR 8 fl) (RR 8 fh) (RR 4 (eqT [y1, y2])) (RR 8 (eqT [y3, y4, y5])) (RR 4 (eqT [p7, p8])) (RR 4 (eqT [u0, y0])) = mle (zl ++ (z2 ++ p0 :: p6 :: p7 :: p8 :: p9 :: T)) ((hcChild X Y r j pk cd).om a s (back c ey fl fh)) := by
  intro th f
  simp only [omOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, h⟩ := h; obtain ⟨l0, l1, l2, l5, l6, l8⟩ := l
  let v : ℕ → ℕ → F := ([([X, Y, a.2.2.1, f 1, f 2, th, th ^ 2, x, y0, y1, u0, p0, p6, p7, c, y8, y6, p9].getD · 0), eqT zl, eqT z2, eqT [p8, p9], eqT [y2, y3], eqT [y4, y5, y6], eqT a8, eqT a4, ey, fl, fh, eqT s, eqT T, eqT [y1, y2], eqT [y3, y4, y5], eqT [p7, p8]].getD · 0)
  have z : den v (CompiledCircuits.ServiceOmPolys.OP S + SP) = 0 := ((List.mergeSort_perm _ _).map _).sum_eq.symm.trans (paired_ok (v := v) _ h)
  rw [den_add, CharTwo.add_eq_zero, CompiledCircuits.ServiceOmPolys.OP, @CompiledCircuits.ServiceOmTransport.Hom.omG _ _ _ (opF _ _) _ (den_hom k), den_SP k (u := eqT (zl ++ (z2 ++ p0 :: p6 :: p7 :: p8 :: p9 :: T))) ?_ (pk := pk) (cd := cd) ⟨e, by simp [*], by simp [*], l0⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_] at z
  · rw [mle_eq, ip_comm, show List.length _ = 15 by simp [*]]
    refine Eq.trans ?_ z
    have e2 : ∀ i < 32, ∀ j < 32, (RR 4 fun n => e1 i n * e1 j (n / 2)).map (den v) = RR 4 (eqT [v 0 i, v 0 j]) := fun i a j b => (CompiledCircuits.ServiceOmTransport.mR ..).trans (List.map_congr_left fun n m => by
      have := List.mem_range.mp m; simp only [den_mul, den_e1 k a, den_e1 k b, eqT, show n / 2 / 2 = 0 by omega, if_true, mul_one])
    have e3 : (RR 2 (e1 11)).map (den v) = RR 2 (eqT [p0]) := (CompiledCircuits.ServiceOmTransport.mR ..).trans (List.map_congr_left fun n m => by
      have := List.mem_range.mp m; simp only [den_e1 k (show 11 < 32 by omega), eqT, show n / 2 = 0 by omega, if_true, mul_one]; rfl)
    simp only [e2, e3, den_R k, den_a1 k, Nat.reduceLT, Nat.reduceLeDiff, List.map_cons, List.map_nil, den_1, le_refl]; rfl
  · intro w a z b
    have t : ∀ s < 16, ∀ i n, 0 < n → n ≤ 32 → den v (atm s (i % n)) = v s (i % n) := fun s a i n b c => den_a1 k a ((Nat.mod_lt _ b).trans_le c)
    simp only [Up, apply_ite (den v), den_mul, den_e1 k, t, Nat.reduceLT, Nat.reduceLeDiff, eqT_app, eqT, l5, l6]
    rw [den_a1 k (by omega) (by omega), show (z + 64 * w) % 2 ^ 3 = z % 8 by omega, show (z + 64 * w) / 2 ^ 3 % 2 ^ 2 = z / 8 % 4 by omega,
      show (z + 64 * w) / 2 ^ 3 / 2 ^ 2 % 2 = z / 32 % 2 by omega, show (z + 64 * w) / 2 ^ 3 / 2 ^ 2 / 2 = w by omega, show w / 2 / 2 / 2 / 2 = w / 16 by omega]
    simp only [v, List.getD_cons_succ, List.getD_cons_zero, eqT, show ∀ n, n % 4 % 2 = n % 2 by omega, show ∀ n, n % 4 / 2 % 2 = n / 2 % 2 by omega, show ∀ n, n % 4 / 2 / 2 = 0 by omega]
    simp only [Nat.div_div_eq_div_mul, Nat.reduceMul, if_true, mul_one, mul_assoc, ite_self]
  · intro q a
    have t : ∀ s < 16, ∀ i n, 0 < n → n ≤ 32 → den v (atm s (i % n)) = v s (i % n) := fun s a i n b c => den_a1 k a ((Nat.mod_lt _ b).trans_le c)
    simp only [Eqq, apply_ite (den v), den_mul, den_e1 k, t, Nat.reduceLT, Nat.reduceLeDiff]
    simp only [v, List.getD_cons_succ, List.getD_cons_zero, eqT, show ∀ n, n % 4 % 2 = n % 2 by omega, show ∀ n, n % 4 / 2 % 2 = n / 2 % 2 by omega, show ∀ n, n % 4 / 2 / 2 = 0 by omega, show ∀ n, n % 8 % 2 = n % 2 by omega,
      show ∀ n, n % 8 / 2 % 2 = n / 2 % 2 by omega, show ∀ n, n % 8 / 2 / 2 % 2 = n / 4 % 2 by omega, show ∀ n, n % 8 / 2 / 2 / 2 = 0 by omega]
    simp only [Nat.div_div_eq_div_mul, Nat.reduceMul, show q / 512 = 0 by omega, if_true, mul_one, mul_assoc, ite_self]
  · intro z a
    simp only [Ez, den_mul, den_e1 k, Nat.reduceLT, eqT_app, eqT, l1, l2]
    rw [den_a1 k (by omega) (by omega), den_a1 k (by omega) (by omega), show z / 2 ^ 3 / 2 ^ 2 = z / 32 by omega, if_pos (show z / 32 / 2 = 0 by omega), mul_one]; rfl
#print axioms om_val
end LedgerRules.ChainCircuits.ChildRows
