import TowerProofs.SuccinctWeights
/-! The deferred table of a program (tabP) at the code's factors is the lane's form; the constants vector cf. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP IndexMaps Rows SlotProgramsModel
theorem sm_eq (f : ℕ → Q) : ∀ n, sm n f = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, ← sm_eq f n]; simp [sm, Nat.fold_succ]
theorem et_brev {r : List Q} {n i} (h : r.length = n) (l : i < 2 ^ n) : eqT r (brev n i) = et r i := by
  have := eqT_rev r.reverse i (by simpa [h] using l); rwa [List.reverse_reverse, List.length_reverse, h] at this
theorem sum_eN {k} {r : List Q} (hr : r.length = k + 4) (F : Q → ℕ → Q) : ∑ e ∈ range (2 ^ (k + 4)), F (eqT r e) (eN (k + 4) e) = ∑ E ∈ range (2 ^ (k + 4)), F (et (r.drop k ++ r.take k) E) E := by
  have a := sum_app (r.take k) (r.drop k) (m := k) (n := 4) (by simp [hr]) fun x e => F x (eN (k + 4) e)
  rw [List.take_append_drop] at a
  simp only [et, List.reverse_append]
  rw [a, sum_app _ _ (by simp [hr]) F]
  refine Eq.trans (sum_congr rfl fun y _ => ?_) (sum_et (r.drop k) (by simp [hr]) fun v y => ∑ x ∈ range (2 ^ k), F (et (r.take k) x * v) (x + 2 ^ k * y))
  refine Eq.trans (sum_congr rfl fun x m => ?_) (sum_et (r.take k) (by simp [hr]) fun v x => F (v * eqT (r.drop k) y) (x + 2 ^ k * brev 4 y))
  rw [eN, Nat.add_sub_cancel, (dm (mem_range.mp m) y).1, (dm (mem_range.mp m) y).2, add_comm, mul_comm (brev 4 y)]
namespace KL
variable {L : KL} {P : SlotProgramsModel.Prog} {A : Clms Q} {TB : T2 Q}
theorem tabP_eq (h : L.OK P A TB) (n : 12 ≤ L.n) (z : P.form.getD 0 [] = [] ∧ ∀ k, (sel P k).size ≤ P.ns) {t ρ c r : List Q} (lρ : ρ.length = L.n) (lc : c.length = 10 + L.ub) (lr : r.length = 11)
    {x : ℕ → ℕ → Q} (x0 : ∀ i < 64, x 0 i = et (ρ.drop (L.n - 6)) i ∧ x 1 i = et ((ρ.drop (L.n - 12)).take 6) i ∧ x 3 i = et (r.drop 5) i ∧
      x 4 i = eqT (c.drop (9 + L.ub)) (i / 32) * et (r.take 5) (i % 32) ∧ x 6 i = et (c.take 6) i) (x2 : ∀ i, 4096 * i < P.ns → x 2 i = et (ρ.take (L.n - 12)) i)
    (x5 : ∀ i < 4, x 5 i = eqT t i) (x7 : ∀ i ≤ 8 * (L.nu - 1), x 7 i = et ((c.drop 9).take L.ub) (i / 8) * et ((c.drop 6).take 3) (i % 8)) :
    tabP P x (inner P.view x) = mle r fun u => mle c fun b => ∑ k ∈ range (2 ^ 2), eqT t k * mle ρ fun p => (L.slot P).F k p b u := by
  let Φ := fun G : T2 Q => mle r fun u => mle c fun b => G b u
  have Φs : ∀ (s : Finset ℕ) (a : ℕ → Q) (G : ℕ → T2 Q), Φ (fun b u => ∑ i ∈ s, a i * G i b u) = ∑ i ∈ s, a i * Φ (G i) := fun s a G => by simp only [Φ, mle, folds_sum]
  have one : ∀ o q, o / 64 ≤ 8 * (L.nu - 1) → q < 4096 → Φ (fun b u => if b = L.cidx o (q / 2048) ∧ u = brev 11 (q % 2048) then 1 else 0) = x 7 (o / 64) * x 6 (o % 64) * (x 4 (q / 64) * x 3 (q % 64)) := fun o q a b => by
    have nu := h.nu.2
    have e1 := eqT_add (c.take 9) (c.drop 9) (n := 9) (by simp; omega) (brev_lt 9 (in9 o)) (brev L.ub (o / 512) + 2 ^ L.ub * (q / 2048))
    have e2 := eqT_add ((c.drop 9).take L.ub) ((c.drop 9).drop L.ub) (by simp; omega) (brev_lt L.ub (o / 512)) (q / 2048)
    have e3 := et_blk (r := c.take 9) (s := 3) (by simp; omega) (o / 64 % 8) (o % 64) (by omega)
    have e4 := et_blk (r := r) (s := 6) (by omega) (q % 64) (q / 64 % 32) (by omega)
    rw [List.take_append_drop] at e1 e2
    rw [show (c.take 9).length - 3 = 6 by simp; omega, List.take_take, List.drop_take, show min 6 9 = 6 from rfl] at e3
    rw [e2, et_brev (by simp; omega) (by unfold in9; omega), et_brev (by simp; omega) (by omega), List.drop_drop, show et (c.take 9) (in9 o) = _ from e3] at e1
    rw [lr, show q % 64 + 2 ^ 6 * (q / 64 % 32) = q % 2048 by omega, ← et_brev lr (by omega)] at e4
    simp only [Φ, mle_eq, ip, lr, lc, ite_and, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, (L.cidx_dec o _).2.2.2 (show q / 2048 < 2 by omega), brev_lt, if_true]
    rw [e4, show eqT c (L.cidx o (q / 2048)) = _ from e1, x7 _ a, (x0 _ (by omega)).2.2.2.2, (x0 _ (by omega)).2.2.2.1, (x0 _ (by omega)).2.2.1, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; ring
  have term : ∀ f, ∀ y ∈ P.form.getD f [], Φ (L.tF P y) = x 7 (y.1 / 4096 / 64) * x 6 (y.1 / 4096 % 64) * inner P.view x (y.1 % 4096) y.2.1 := fun f y m => by
    have k := h.term f y m; have nu := h.nu.1
    have o : y.1 / 4096 / 64 ≤ 8 * (L.nu - 1) := by split_ifs at k <;> omega
    unfold tF SlotProgramsModel.inner; split_ifs with p
    · rw [if_neg (by omega), if_neg (by omega)] at k
      rw [← one _ _ o (by omega), show (y.1 % 4096 - 52) / 2048 = 0 by omega, show (y.1 % 4096 - 52) % 2048 = y.1 % 4096 - 52 by omega]
    · rw [sm_eq, mul_sum, sum_congr rfl fun i m => by
        rw [mul_left_comm, ← one _ _ o (by have := mem_range.mp m; have : io (i % 4) ≤ 42 := by unfold io; split_ifs <;> omega
                                           unfold ppos; split_ifs <;> omega)], ← Φs]
      simp only [mul_ite, mul_one, mul_zero]
  have fm : ∀ (l : List (ℕ × ℕ × Q)) (g : ℕ × ℕ × Q → Q) a, (∀ y ∈ l, Φ (L.tF P y) = g y) → l.foldl (fun s y => s + y.2.2 * g y) a = a + Φ fun b u => (l.map fun y => y.2.2 * L.tF P y b u).sum := fun l g => by
    induction l with
    | nil => simp [Φ, mle_eq, ip]
    | cons y l ih =>
      intro a e; rw [List.foldl_cons, ih _ fun y m => e y (List.mem_cons_of_mem _ m), ← e y List.mem_cons_self]
      simp only [Φ, List.map_cons, List.sum_cons, ← mle_cmul, add_assoc]; simp only [mle, mle_add]
  refine Eq.trans ?_ (Φs _ _ _).symm
  simp only [tabP, sm_eq]
  refine sum_congr rfl fun k m => congrArg₂ _ (x5 k (mem_range.mp m)) ?_
  simp only [mle_eq ρ, ip, Φs, slot, lρ]
  rw [← sel, sum_et ρ lρ fun v p => v * Φ fun b u => ((P.form.getD ((sel P k).getD p 0) []).map fun y => y.2.2 * L.tF P y b u).sum,
    show 2 ^ L.n = 2 ^ 6 * 2 ^ (L.n - 6) by rw [← pow_add]; congr; omega, sum_split]
  have sz := z.2 k; have ns := h.cls.1
  rw [show 2 ^ L.n = 2 ^ 6 * 2 ^ (L.n - 6) by rw [← pow_add]; congr; omega] at ns
  refine Eq.trans (sum_congr rfl fun y m => ?_) (sum_subset (range_mono (by omega)) fun y _ m => sum_eq_zero fun i _ => by
    have := mt mem_range.mpr m
    rw [Array.getD_eq_getD_getElem? (xs := sel P k), Array.getElem?_eq_none (by omega), Option.getD_none, z.1]; simp [Φ, mle_eq, ip])
  have m := mem_range.mp m
  have e2 := et_blk (r := ρ.take (L.n - 6)) (s := 6) (by simp; omega) (y % 64) (y / 64) (by omega)
  rw [show (ρ.take (L.n - 6)).length - 6 = L.n - 12 by simp; omega, List.take_take, List.drop_take, show y % 64 + 2 ^ 6 * (y / 64) = y by omega, show L.n - 6 - (L.n - 12) = 6 by omega, min_eq_left (by omega)] at e2
  rw [mul_sum]; refine sum_congr rfl fun i l => ?_
  have l := mem_range.mp l
  rw [et_blk (by omega) _ _ l, lρ, e2, x2 _ (by omega), (x0 _ (by omega)).2.1, (x0 i l).1, ← zero_add (Φ _), ← fm _ _ 0 (term _), add_comm (64 * y), show 2 ^ 6 = 64 by norm_num]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases P.form[(sel P k)[i + 64 * y]?.getD 0]? <;> simp <;> ring
/-- bit of the constants of call 2 k + parity of tile t -/
def cb (P : SlotProgramsModel.Prog) (l t k y : ℕ) : Q := let d := P.ct.getD (t * 128 + k * 2 + y / 32 % 2) ⟨0, 0, 0, 0⟩; toK ((if y < 64 then plane d.a d.b l else plane d.c d.d l) (.ofNat 8 (y / 4)) (.ofNat 4 y))
theorem cb_zero (h : L.OK P A TB) {t} (e : L.C ≤ t) (l k y) : cb P l t k y = 0 := by
  have := h.ct
  rw [cb, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; split_ifs <;> simp [plane, toK]
theorem tiles (h : L.OK P A TB) {re : List Q} (g : L.g ≤ re.length) (c : L.C ≤ 2 ^ (re.length - L.g)) (l k y) :
    ∑ E ∈ range (2 ^ re.length), et re E * cb P l (E / 2 ^ L.g) k y = ∑ t ∈ range L.C, et (re.take (re.length - L.g)) t * cb P l t k y := by
  rw [sum_subset (range_mono c) fun t _ m => by rw [cb_zero h (not_lt.mp (mt mem_range.mpr m)), mul_zero], ← et_sum g _ fun t => cb P l t k y, ← pow_add, Nat.add_sub_cancel' g]
theorem cf_plain (h : L.OK P A TB) {nt} {r : List Q} (hr : r.length = 9 + nt) (b : nt ≤ L.ne ∧ L.g ≤ nt ∧ L.C ≤ 2 ^ (nt - L.g)) (l y) : Sys.pf (fiP L.ne (9 + nt)) r ((L.sys P).ct l) y =
    ∑ t ∈ range L.C, et ((r.drop 3).take (nt - L.g)) t * ∑ k ∈ range 64, et (r.drop (3 + nt)) k * cb P l t k y := by
  obtain ⟨k, ek⟩ : ∃ k, L.ne = k + 4 := ⟨L.ne - 4, by have := h.ne.1; omega⟩
  have lr : ((r.drop 3).take nt).length = nt := by simp; omega
  have := sum_fi hr fun v a E => v * cb P l (E / 2 ^ L.g) (a / 2 ^ 3) y
  have t := tiles h (re := (r.drop 3).take nt) (by omega) (lr.symm ▸ b.2.2) l
  have s := et_sum (r := r.drop (3 + nt) ++ r.take 3) (s := 3) (by simp; omega) 64
  rw [show (r.drop (3 + nt) ++ r.take 3).length - 3 = (r.drop (3 + nt)).length by simp; omega, List.take_left] at s
  simp only [lr, List.take_take, min_eq_left (Nat.sub_le _ _)] at t
  simp only [mul_assoc, ← mul_sum, t] at this
  rw [show 2 ^ 9 = 2 ^ 3 * 64 by norm_num, s fun a => ∑ t ∈ range L.C, et ((r.drop 3).take (nt - L.g)) t * cb P l t a y] at this
  simp only [mul_sum] at this ⊢
  rw [sum_comm, sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _, ← this, Sys.pf, mle_eq, ip, hr]
  simp only [sys, n4, fiP, ek, Nat.add_sub_cancel, Nat.add_sub_cancel_left, show 9 + nt - 6 = 3 + nt by omega, eN_inv ((brev_lt nt _).trans_le (Nat.pow_le_pow_right two_pos (ek ▸ b.1))), Nat.div_div_eq_div_mul]
  rfl
theorem cf_skip (h : L.OK P A TB) {C : LC Q} (hC : C.OK) {r : List Q} (hr : r.length = L.ne) (b : L.g ≤ L.ne ∧ L.C ≤ 2 ^ (L.ne - L.g)) (l z y) : (L.sys P).fl C z r ((L.sys P).ct l) y =
    ∑ t ∈ range L.C, et ((r.drop (L.ne - 4) ++ r.take (L.ne - 4)).take (L.ne - L.g)) t * ∑ k ∈ range 64, (C.lag 7 z (2 * k) + C.lag 7 z (2 * k + 1)) * cb P l t k y := by
  obtain ⟨k, ek⟩ : ∃ k, L.ne = k + 4 := ⟨L.ne - 4, by have := h.ne.1; omega⟩
  have lr : (r.drop (L.ne - 4) ++ r.take (L.ne - 4)).length = L.ne := by simp [hr]
  have t := tiles h (re := r.drop (L.ne - 4) ++ r.take (L.ne - 4)) (by omega) (lr.symm ▸ b.2) l
  have en := fun d => sum_eN (hr.trans ek) fun v E => v * cb P l (E / 2 ^ L.g) d y
  simp only [lr] at t; simp only [show k = L.ne - 4 by omega, Nat.sub_add_cancel h.ne.1, t] at en
  refine Eq.trans (sum_congr rfl fun d _ => congrArg _ ((sum_congr rfl fun i _ => congrArg _ (en (d / 2))).trans (by rw [← sum_mul, hC.one, one_mul]))) ?_
  have q : ∀ i, (2 * i + 1) / 2 = i := fun i => by omega
  rw [show 128 = 2 ^ (6 + 1) by norm_num, sum_pow]
  simp only [q, Nat.mul_div_cancel_left _ two_pos, mul_sum, ← sum_add_distrib]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
end KL
theorem lag_div {K : Type} [Field K] [Fintype K] [CharP K 2] {cb : ℕ → K} (hC : Cantor cb) (RV TH) {m d} (hm : m ≤ 32) (hd : d < 2 ^ m) (z : K) :
    (LC.mk (om cb) RV TH).lag m z d * (z + om cb d) = (fun s => s + s ^ 2)^[m] z := by
  rw [LC.lag, ← CharTwo.sub_eq_add, prod_erase_mul _ (fun e => z - om cb e) (mem_range.mpr hd)]; clear hd
  induction m generalizing z with
  | zero => simp [om]
  | succ m ih =>
    have pp : ∀ n (f : ℕ → K), ∏ i ∈ range (2 * n), f i = ∏ i ∈ range n, f (2 * i) * f (2 * i + 1) := fun n f => by
      induction n with
      | zero => rfl
      | succ n e => rw [Nat.mul_succ, prod_range_succ, prod_range_succ, e, prod_range_succ, mul_assoc]
    rw [Function.iterate_succ_apply, ← ih (by omega), pow_succ', pp]
    refine prod_congr rfl fun e l => ?_
    have l : 2 * e < 2 ^ 32 := by have := mem_range.mp l; have := Nat.pow_le_pow_right two_pos hm; rw [pow_succ] at this; omega
    have a := om_shift hC l
    have b : om cb (2 * e + 1) = om cb (2 * e) + 1 := by
      have q : (2 * e + 1) / 2 = e := by omega
      simp only [om, sum_range_succ' _ 31, Nat.testBit_succ, q, Nat.mul_div_cancel_left _ two_pos]; simp [hC.1]
    rw [Nat.mul_div_cancel_left _ two_pos] at a
    rw [b, ← a]; linear_combination (om cb (2 * e) ^ 2 + om cb (2 * e) - z * om cb (2 * e) - z) * two0 (K := K)
#print axioms KL.tabP_eq
end TowerProofs
