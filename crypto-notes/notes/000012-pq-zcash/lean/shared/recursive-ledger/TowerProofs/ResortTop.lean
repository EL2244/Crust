import TowerProofs.MaskedTopEvaluators
/-! The re-sorting top (fingerprint, two lanes, mask, lift): one product tree over gam_(lane) + u + del w, then the lift at the tree's point. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV IndexMaps
section
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2]
def fac (c : Fin 3 → K) (y : K × K × K) : K := c 0 + y.1 * (c 0 + c 2) + (y.2.1 + c 1 * y.2.2)
open MvPolynomial in
/-- two different multisets of (lane, pair) have one fingerprint for few (gam0, del, gam1) -/
theorem fp3_pr {N} {a b : ℕ → K × K × K} (h : (range N).val.map a ≠ (range N).val.map b) : (pr fun c : Fin 3 → K => ∏ i ∈ range N, fac c (a i) = ∏ i ∈ range N, fac c (b i)) ≤ N / Fintype.card K := by
  let p : (ℕ → K × K × K) → MvPolynomial (Fin 3) K := fun a => ∏ i ∈ range N, (X 0 + C (a i).1 * (X 0 - X 2) + (C (a i).2.1 + X 1 * C (a i).2.2))
  have d : ∀ a, (p a).totalDegree ≤ N := fun a => (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
    ((totalDegree_mul _ _).trans (by simpa using totalDegree_sub (X 0 : MvPolynomial (Fin 3) K) (X 2))))) ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))))).trans (by simp))
  let r : K × K × K → Polynomial K := fun u => -(Polynomial.C u.2.1 + Polynomial.C u.2.2 * Polynomial.X + Polynomial.C u.1 * Polynomial.X ^ 2)
  have e : ∀ a, (aeval ![Polynomial.X, Polynomial.C Polynomial.X, Polynomial.X - Polynomial.C (Polynomial.X ^ 2)] (p a) : Polynomial (Polynomial K)).roots = ((range N).val.map a).map r := fun a => by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Multiset.map r _), Multiset.map_map, Multiset.map_map, map_prod]
    exact congrArg _ (prod_congr rfl fun i _ => by simp [r, Polynomial.algebraMap_apply]; ring)
  have := (NNRat.cast_le (K := ℝ)).mpr (schwartz_zippel_totalDegree (p := p a - p b) (fun z => h (Multiset.map_injective (f := r) (fun u v k => by
    have k := neg_injective k; exact Prod.ext (by simpa [Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (·.coeff 2) k) (Prod.ext (by simpa using congrArg (·.coeff 0) k) (by simpa [Polynomial.coeff_X_pow] using congrArg (·.coeff 1) k))) (by rw [← e, ← e, sub_eq_zero.mp z]))) univ)
  push_cast at this
  rw [Fintype.piFinset_univ, card_univ] at this
  refine le_trans (le_of_eq ?_) (this.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((totalDegree_sub _ _).trans (max_le (d a) (d b)))) (by positivity)))
  rw [pr, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; congr; funext c; simp [p, sub_eq_zero, fac, CharTwo.sub_eq_add (R := K), CharTwo.add_eq_zero]
theorem nz_step {n} {f : ℕ → K} (h : ∃ j < 2 ^ (n + 1), f j ≠ 0) : (pr fun r => ¬ ∃ j < 2 ^ n, fold r f j ≠ 0) ≤ (1 : ℕ) / Fintype.card K := by
  obtain ⟨j, l, h⟩ := h
  refine (pr_mono fun r z => ?_).trans (Deg.pr (fold_deg f (j / 2)) (Deg.const 0) fun e => h ?_)
  · by_contra u; exact z ⟨_, by omega, u⟩
  · have a := congrFun e 0; have b := congrFun e 1; rw [fold_zero] at a; rw [fold_one] at b
    rcases Nat.mod_two_eq_zero_or_one j with q | q; exacts [by rwa [show 2 * (j / 2) = j by omega] at a, by rwa [show 2 * (j / 2) + 1 = j by omega] at b]
namespace Slot
variable (P : Slot K) (V : ℕ → T2 K) (a lb la : ℕ) (L T : ℕ → K × K)
/-- the lane of slot J: 1 in the second lane, else x-word 0 of its partner -/
def lan (J : ℕ) : K := if J < 2 ^ (P.ln + lb - 1) then P.xw V a lb (J + 2 ^ (P.ln + lb - 1)) 0 else 1
def cmU (c : List K) (de ep : K) : Cm K := { P.cmE a c de 0 with κ := fun p => ep * (1 + c.getD (P.ln + lb - 1) 0) * eqT (List.replicate a 0 ++ (c.take (P.ln + lb - 1) ++ [1, 0, 0, 0, 0]).drop P.ln) p }
/-- the list, with its lanes (after the anchors), is the multiset of the slots' pairs with theirs; anchors as in Lift -/
def Srt : Prop := ((range (2 ^ (P.ln + lb))).val.map fun i => ((L (2 ^ (P.ln + lb) + 2 ^ la + i)).1, L i)) = (range (2 ^ (P.ln + lb))).val.map (fun J => (P.lan V a lb J, P.pr2 V a lb J)) ∧
  ∀ J < 2 ^ (P.ln + lb), P.pr2 V a lb (J + 2 ^ (P.ln + lb)) = P.anc V a lb la T J
variable (dK : Msg → ℕ → K) (s : Src K Cell) (c0 : Cell → Option (Fin 3 → K))
noncomputable def lift2 (c : List K) (de : K) (m0 : Cm K) (v0 : K) : IP Msg Cell (ℕ → Cm K × K) := send 2 fun y => (qrounds dK (s.ch 1) la (dK y 0)).bind fun q => send 2 fun w =>
  check (q.2 = mle q.1 (fun i => (T i).1 + de * (T i).2) * dK w 0) <| (ptree dK s 4 c (dK w 0)).bind fun t =>
  .ret fun k => if k = 0 then (m0, v0) else if k = 1 then (P.cmE a c de 1, dK y 0) else
    (P.cmX a t.1, t.2 + mle (t.1.drop (P.ln + lb)) fun w => kc la q.1 (brev 4 w))
noncomputable def mlift2 {n} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ) (k1 : ℕ) (kt kp : ℕ → ℕ) (c : List K) (de : K) (m0 : Cm K) (v0 : AV K n) : IP Msg Cell ((ℕ → Cm K × AV K n) × List (AV K n)) := send 2 fun y => (mq dK s sw (k1 + 1) la (M sw k1 (dK y) 0)).bind fun q => send 2 fun w =>
  resid (q.2 + mle q.1 (fun i => (T i).1 + de * (T i).2) • M sw (k1 + 1 + 2 * la) (dK w) 0) <| bindR (mptree dK s sw sp kt kp 4 c (M sw (k1 + 1 + 2 * la) (dK w) 0)) fun t =>
  .ret (fun k => if k = 0 then (m0, v0) else if k = 1 then (P.cmE a c de 1, M sw k1 (dK y) 0) else
    (P.cmX a t.1, t.2 + AV.c (mle (t.1.drop (P.ln + lb)) fun w => kc la q.1 (brev 4 w))), [])
noncomputable def sort : IP Msg Cell (ℕ → Cm K × K) := chal c0 fun g => (ptree dK s (P.ln + lb) [] (∏ i ∈ range (2 ^ (P.ln + lb)), fac g ((L (2 ^ (P.ln + lb) + 2 ^ la + i)).1, L i))).bind fun t =>
  P.lift2 a lb la T dK s t.1 (g 1) (P.cmU a lb t.1 (g 1) (g 0 + g 2)) (t.2 + (g 0 + t.1.getD (P.ln + lb - 1) 0 * (g 0 + g 2)))
noncomputable def msort {n} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ) (k0 p0 : ℕ → ℕ) (k1 : ℕ) (kt kp : ℕ → ℕ) : IP Msg Cell ((ℕ → Cm K × AV K n) × List (AV K n)) := chal c0 fun g =>
  bindR (mptree dK s sw sp k0 p0 (P.ln + lb) [] (AV.c (∏ i ∈ range (2 ^ (P.ln + lb)), fac g ((L (2 ^ (P.ln + lb) + 2 ^ la + i)).1, L i)))) fun t => P.mlift2 a lb la T dK s sw sp k1 kt kp t.1 (g 1) (P.cmU a lb t.1 (g 1) (g 0 + g 2)) (t.2 + AV.c (g 0 + t.1.getD (P.ln + lb - 1) 0 * (g 0 + g 2)))
variable {P a lb la L T s c0} [Fintype Cell] {ε : ℝ} (hs : s.OK ε)
include hs
/-- a table fixed before the tree does not vanish at its point: one root a coin of the last layer -/
theorem ptree_nz {D : ℕ → K} : ∀ k c v, (∃ j < 2 ^ (c.length + k + 1), D j ≠ 0) → Safe ε (fun o => mle o.1 D ≠ 0) (ptree dK s (k + 1) c v)
  | 0, c, v, h => (safe_rounds (hs.d 1 (a := (1 : ℕ))) (fun n rs _ => ∃ j < 2 ^ (n + 1), folds rs D j ≠ 0) (fun n rs _ _ i => by simpa only [folds_snoc] using nz_step i) _ [] v h).bind fun r w _ => safe_check fun _ =>
      safe_chal (hs.d 0 (a := (1 : ℕ))) _ (nz_step w.1) fun t z e => z fun ⟨j, l, u⟩ => u (by rw [show j = 0 by omega, ← folds_snoc]; exact e)
  | k + 1, c, v, h => (safe_rounds0 hs.1 _ _ _).bind fun r l _ => safe_check fun _ => safe_chal0 hs.1 fun t => ptree_nz k _ _ (by rwa [show (r.1 ++ [t]).length + k = c.length + (k + 1) by simp [l]; omega])
variable (e : P.n = a + (lb + 4)) (l : la ≤ 15)
include e l
omit hs l in
theorem tru_U (b : 0 < lb) {c : List K} (lc : c.length = P.ln + lb) (g : Fin 3 → K) :
    mle c (fun J => fac g (P.lan V a lb J, P.pr2 V a lb J)) + (g 0 + c.getD (P.ln + lb - 1) 0 * (g 0 + g 2)) = P.tru V (P.cmU a lb c (g 1) (g 0 + g 2)) := by
  have e0 : ∀ (c : List K) (F : ℕ → K), mle (c ++ [0]) F = mle c F := fun c F => by simp [mle]
  have e1 : ∀ (c : List K) (F : ℕ → K), mle (c ++ [1]) F = mle c fun J => F (J + 2 ^ c.length) := fun c F => by simp [mle, folds_eq c]
  obtain ⟨d, x, q⟩ := (List.eq_nil_or_concat c).resolve_left fun q => by rw [q] at lc; simp at lc; omega
  rw [List.concat_eq_append] at q
  have ld : d.length = P.ln + lb - 1 := by rw [q] at lc; simp at lc; omega
  have t1 : c.take (P.ln + lb - 1) = d := by rw [q, List.take_left' ld]
  have t2 : c.getD (P.ln + lb - 1) 0 = x := by rw [q, ← ld]; simp
  have t3 : (d ++ [1, 0, 0, 0, 0]).take P.ln = c.take P.ln := by rw [q, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  have u := tru_X V e (c := d ++ [1, 0, 0, 0, 0]) (by simp; omega) fun _ => 0
  rw [show mle (d ++ [1, 0, 0, 0, 0]) = mle (d ++ [1] ++ [0] ++ [0] ++ [0] ++ [0]) by simp, e0, e0, e0, e0, e1, show ∀ r : List K, mle r (fun _ => 0) = 0 from fun r => by simp [mle_eq, ip], zero_add] at u
  have w : P.tru V (P.cmU a lb c (g 1) (g 0 + g 2)) = P.tru V (P.cmE a c (g 1) 0) + (g 0 + g 2) * (1 + x) * P.tru V (P.cmX a (d ++ [1, 0, 0, 0, 0])) := by
    rw [tru, tru, tru, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
    simp only [cmU, cmX, cmE, t1, t2, t3, ip, Rg, Pi.zero_apply, zero_mul, sum_const_zero, mul_assoc, ← mul_sum]; ring
  have z0 : folds d (P.lan V a lb) 0 = P.tru V (P.cmX a (d ++ [1, 0, 0, 0, 0])) := by
    rw [← u, mle, folds_eq, folds_eq]; exact sum_congr rfl fun j m => by rw [lan, ← ld, mul_zero, add_zero, if_pos (mem_range.mp m), xw, zero_add]; rfl
  have z1 : folds d (P.lan V a lb) 1 = 1 := by rw [folds_eq, sum_congr rfl fun j m => by rw [lan, ← ld, if_neg (by omega)], ← sum_mul, sum_eq1, one_mul]
  have k : mle c (P.lan V a lb) = x + (1 + x) * P.tru V (P.cmX a (d ++ [1, 0, 0, 0, 0])) := by rw [q, mle, folds_snoc, fold, mul_zero, zero_add, z0, z1, CharTwo.sub_eq_add]; ring
  rw [w, tru_E V e lc, e0, t2]
  simp only [fac, mle_eq, ip, mul_add (eqT _ _), sum_add_distrib, ← mul_assoc (eqT _ _), ← sum_mul, sum_eq1] at k ⊢
  rw [k]; linear_combination (g 0 + x * (g 0 + g 2)) * two0 (K := K)
theorem lift2_safe {c de m0 v0} (lc : c.length = P.ln + lb) (z : v0 ≠ P.tru V m0 ∨ mle c (fun J => (P.pr2 V a lb (J + 2 ^ (P.ln + lb)) - P.anc V a lb la T J).1 + de * (P.pr2 V a lb (J + 2 ^ (P.ln + lb)) - P.anc V a lb la T J).2) ≠ 0) :
    Safe ε (fun t => ∃ k < 3, (t k).2 ≠ P.tru V (t k).1) (P.lift2 a lb la T dK s c de m0 v0) := fun y => by
  have sub : ∀ (c : List K) (d : K) (A B : ℕ → K × K), mle c (fun J => (A J - B J).1 + d * (A J - B J).2) = mle c (fun J => (A J).1 + d * (A J).2) - mle c fun J => (B J).1 + d * (B J).2 := fun c d A B => by
    simp only [mle_eq, ip, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by simp; ring
  have e1 : ∀ (c : List K) (F : ℕ → K), mle (c ++ [1]) F = mle c fun J => F (J + 2 ^ c.length) := fun c F => by simp [mle, folds_eq c]
  obtain z | z := z
  · exact (safe_true hs.1 _ fun _ => trivial).bind fun q _ w => safe_check fun _ => (safe_true hs.1 _ fun _ => trivial).bind fun t _ => ⟨0, by omega, z⟩
  by_cases k : dK y 0 = P.tru V (P.cmE a c de 1); swap
  · exact (safe_true hs.1 _ fun _ => trivial).bind fun q _ w => safe_check fun _ => (safe_true hs.1 _ fun _ => trivial).bind fun t _ => ⟨1, by omega, k⟩
  let Mw := fun i => ∑ J ∈ range (2 ^ (P.ln + lb)), eqT c J * rest la (P.xw V a lb J) * eqT ((List.range la).map (P.xw V a lb J)) i
  refine (qrounds_safe dK (hs.d 1) (fun n rs => ip n (folds rs fun i => (T i).1 + de * (T i).2) (folds rs Mw)) (fun n rs => by simpa using ip_deg _ _ _) (fun n rs => by simp only [folds_snoc, ip_succ n]) fun x => z ?_).bind
    fun q x w => safe_check fun c1 => (Leafs.Safe.and (ptree_safe dK hs (fun J => kc la q.1 (brev 4 (J / 2 ^ (P.ln + lb))) + V (J % 2 ^ P.ln) 3 (2 ^ a * (J / 2 ^ P.ln))) _ _ _ fun b => x.1 ?_) (ptree_len dK _ _ _)).bind
      fun t b => ⟨2, by omega, fun g => b.1 ?_⟩
  · rw [sub _ _ fun J => P.pr2 V a lb (J + 2 ^ (P.ln + lb)), sub_eq_zero]
    have := (tru_E V e lc de 1).trans (e1 c _); rw [lc] at this
    rw [← this, ← k, x]
    simp only [folds_nil, Mw, anc, mle_eq, ip, lc, List.length_map, List.length_range, mul_sum, Prod.smul_mk, smul_eq_mul, ← sum_add_distrib]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · rw [c1, b, ip, pow_zero, sum_range_one, folds_sum, mle_eq c, ip, lc]
    refine congrArg _ (sum_congr rfl fun J m => ?_)
    rw [mul_assoc, ← mle, ← leaf_prod l x.2, pt_eq]
    refine congrArg _ (prod_congr rfl fun w n => ?_)
    rw [(dm (mem_range.mp m) w).2, xw, brev_brev (mem_range.mp n), pow_add, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity)]
  · rw [tru_X V e (lc ▸ b.2) fun w => kc la q.1 (brev 4 w), ← show t.2 + _ = P.tru V (P.cmX a t.1) from g]
    linear_combination -(mle (t.1.drop (P.ln + lb)) fun w => kc la q.1 (brev 4 w)) * two0 (K := K)
/-- soundness of the re-sorting top (fingerprint, two lanes, mask) and the lift -/
theorem sort_safe (b : 0 < lb) (h0 : Draw ε ((2 ^ (P.ln + lb) : ℕ) / Fintype.card K) c0) (h : ¬ P.Srt V a lb la L T) : Safe ε (fun t => ∃ k < 3, (t k).2 ≠ P.tru V (t k).1) (P.sort a lb la L T dK s c0) := by
  obtain ⟨n, ln⟩ : ∃ n, P.ln + lb = n + 1 := ⟨P.ln + lb - 1, by omega⟩
  rw [Srt, not_and_or] at h; obtain h | h := h
  · refine safe_chal h0 _ (fp3_pr h) fun g z => (Leafs.Safe.and (ptree_safe dK hs (fun J => fac g (P.lan V a lb J, P.pr2 V a lb J)) _ _ _ (by simpa [mle, pt_eq] using z)) (ptree_len dK _ _ _)).bind
      fun t y => lift2_safe V dK hs e l (by simpa using y.2) (.inl fun u => y.1 ?_)
    exact add_right_cancel (u.trans (tru_U V e b (by simpa using y.2) g).symm)
  · push Not at h; obtain ⟨J, u, h⟩ := h
    refine safe_chal h0 _ ((fp3_pr (N := 1) (a := fun _ => (0, P.pr2 V a lb (J + 2 ^ (P.ln + lb)) - P.anc V a lb la T J)) (b := fun _ => 0) (by simpa [sub_eq_zero] using h)).trans (by gcongr; exact Nat.one_le_two_pow)) fun g z =>
      (Leafs.Safe.and (by rw [show ptree dK s (P.ln + lb) = _ from congrArg _ ln]; exact ptree_nz dK hs (D := fun J => (P.pr2 V a lb (J + 2 ^ (P.ln + lb)) - P.anc V a lb la T J).1 + g 1 * (P.pr2 V a lb (J + 2 ^ (P.ln + lb)) - P.anc V a lb la T J).2) n [] _ ⟨J, by simpa [ln] using u, fun q => z (by simpa [fac] using q)⟩) (ptree_len dK _ _ _)).bind fun t y => lift2_safe V dK hs e l (by simpa using y.2) (.inr y.1)
omit hs e l in
theorem msort_sim {n sw sp k0 p0 k1 kt kp d} (h0 : ∀ j < P.ln + lb, AV.err n sw sp d (p0 j + 0) (p0 j + 1) = 0) (h : ∀ j < 4, AV.err n sw sp d (kp j + 0) (kp j + 1) = 0) :
    SimR (n := n) d (fun x y => ∀ k, y k = ((x k).1, (x k).2.1 d)) (P.msort a lb la L T dK s c0 sw sp k0 p0 k1 kt kp) (P.sort a lb la L T id s c0) := by
  unfold msort sort mlift2 lift2
  refine r_chal fun g => (mptree_sim _ _ (AV.c _) h0).bind ?_
  rintro c _ rfl
  exact r_send (fun m => pm n sw k1 (dK m) d) fun y => r_mq (v := M sw k1 (dK y) 0) fun q => r_send (fun m => pm n sw (k1 + 1 + 2 * la) (dK m) d) fun w =>
    r_chk rfl ((mptree_sim 4 _ (M sw _ (dK w) 0) h).bind (by rintro t _ rfl; exact r_ret fun k => by split_ifs <;> rfl))
theorem msort_safe (b : 0 < lb) (h0 : Draw ε ((2 ^ (P.ln + lb) : ℕ) / Fintype.card K) c0) {n sw sp k0 p0 k1 kt kp d} (z0 : ∀ j < P.ln + lb, AV.err n sw sp d (p0 j + 0) (p0 j + 1) = 0) (z : ∀ j < 4, AV.err n sw sp d (kp j + 0) (kp j + 1) = 0)
    (h : ¬ P.Srt V a lb la L T) : Safe ε (fun t => (∀ r ∈ t.2, r.1 d = 0) → ∃ k < 3, (t.1 k).2.1 d ≠ P.tru V (t.1 k).1) (P.msort (n := n) a lb la L T dK s c0 sw sp k0 p0 k1 kt kp) :=
  (msort_sim dK z0 z _ _ hs.1 (sort_safe V id hs e l b h0 h)).mono fun _ y u => have ⟨_, b, k, c, g⟩ := y u; ⟨k, c, by rwa [b] at g⟩
end Slot
end
#print axioms Slot.msort_safe
end TowerProofs
