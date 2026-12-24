import TowerProofs.MaskedTopListPhase
/-! The list phase: fixed runs (no fingerprint) and the lift. No bit is assumed: the anchor is rest times the table's extension at the index words. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV IndexMaps
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2]
theorem pair_pr {n} {D : ℕ → K × K} (h : ∃ J < 2 ^ n, D J ≠ 0) : (pr fun c : K × (Fin n → K) => mle (List.ofFn c.2) (fun J => (D J).1 + c.1 * (D J).2) = 0) ≤ (1 + n) / Fintype.card K := by
  obtain ⟨J, l, h⟩ := h
  rw [add_div]
  refine le_trans (pr_prod2 (b := fun d => (D J).1 + d * (D J).2 = 0) (by positivity) fun d u => ?_) (add_le_add ?_ le_rfl)
  · simp only [mle_eq, ip, List.length_ofFn]; exact eq_nz ⟨J, l, u⟩
  · refine (Deg.pr (Deg.lin _ _) (Deg.const 0) fun e => h ?_).trans (by simp)
    have a := congrFun e 0; have b := congrFun e 1; exact Prod.ext (by simpa using a) (by show _ = (0 : K); linear_combination b - a)
theorem ee_prod : ∀ a r : List K, r.length = a.length → tenE 0 (eqP a) r = ∏ t ∈ range a.length, (1 + r.getD t 0 + a.getD t 0)
  | [], _, _ => by simp [eqP, tenE]
  | x :: a, y :: r, h => by
    have := ee_prod a r (by simpa using h)
    simp only [eqP, List.map_cons, tenE, List.length_cons, prod_range_succ', List.getD_cons_succ, List.getD_cons_zero] at this ⊢
    rw [this, mul_comm]; congr 1; linear_combination x * y * two0 (K := K)
def kc (la : ℕ) (ρ : List K) (t : ℕ) : K := if t < la then 1 + ρ.getD t 0 else if t < 15 then 1 else 0
/-- the factor of the unused index words and of the bit -/
def rest (la : ℕ) (X : ℕ → K) : K := ∏ t ∈ range (16 - la), ((if la + t < 15 then 1 else 0) + X (la + t))
theorem leaf_prod {la} (l : la ≤ 15) {ρ : List K} (e : ρ.length = la) (X : ℕ → K) : ∏ w ∈ range (2 ^ 4), (kc la ρ (brev 4 w) + X (brev 4 w)) = rest la X * mle ρ (eqT ((List.range la).map X)) := by
  have a := eqP_ext 0 (a := (List.range la).map X) (r := ρ) (by simp [e])
  simp only [pow_zero, pow_one] at a
  rw [prod_nbij' (t := range (2 ^ 4)) (g := fun t => kc la ρ t + X t) (brev 4) (brev 4) (fun _ _ => mem_range.mpr (brev_lt _ _)) (fun _ _ => mem_range.mpr (brev_lt _ _))
    (fun _ h => brev_brev (mem_range.mp h)) (fun _ h => brev_brev (mem_range.mp h)) fun _ _ => rfl, ← a, ee_prod _ _ (by simp [e]), show 2 ^ 4 = la + (16 - la) by omega, prod_range_add, mul_comm, List.length_map, List.length_range]
  exact congrArg₂ _ (prod_congr rfl fun t _ => by rw [kc, if_neg (by omega)]) (prod_congr rfl fun t m => by have := mem_range.mp m; simp [kc, this])
namespace Slot
variable (P : Slot K) (V : ℕ → T2 K) (a lb la : ℕ) (L T : ℕ → K × K)
/-- words (2 e, 2 e + 1) of the special slots of item J mod 2^(ln + lb), e = the top bit of J -/
def pr2 (J : ℕ) : K × K := (G (V (J % 2 ^ P.ln)) (2 ^ (a + 2) * (J / 2 ^ P.ln)), G (V (J % 2 ^ P.ln)) (2 ^ (a + 2) * (J / 2 ^ P.ln + 2 ^ (lb + 1))))
def xw (J t : ℕ) : K := V (J % 2 ^ P.ln) 3 (2 ^ a * (J / 2 ^ P.ln + 2 ^ lb * brev 4 t))
def anc (J : ℕ) : K × K := let r := (List.range la).map (P.xw V a lb J); rest la (P.xw V a lb J) • (mle r fun i => (T i).1, mle r fun i => (T i).2)
def Lift : Prop := ∀ J < 2 ^ (P.ln + lb), L J = P.pr2 V a lb J ∧ P.pr2 V a lb (J + 2 ^ (P.ln + lb)) = P.anc V a lb la T J
def cmE (c : List K) (de e : K) : Cm K := ⟨c.take P.ln, ten (swT (a + 2) (c.drop P.ln ++ [e]) de), 0⟩
def cmX (c : List K) : Cm K := ⟨c.take P.ln, 0, eqT (List.replicate a 0 ++ c.drop P.ln)⟩
variable (dK : Msg → ℕ → K) (s : Src K Cell) (c0 : Cell → Option (K × (Fin (P.ln + lb) → K)))
noncomputable def lift : IP Msg Cell (ℕ → Cm K × K) := chal c0 fun c => send 2 fun y => (qrounds dK (s.ch 1) la (dK y 0)).bind fun q => send 2 fun w =>
  check (q.2 = mle q.1 (fun i => (T i).1 + c.1 * (T i).2) * dK w 0) <| (ptree dK s 4 (List.ofFn c.2) (dK w 0)).bind fun t =>
  .ret fun k => if k = 0 then (P.cmE a (List.ofFn c.2) c.1 0, mle (List.ofFn c.2) fun J => (L J).1 + c.1 * (L J).2) else if k = 1 then (P.cmE a (List.ofFn c.2) c.1 1, dK y 0) else
    (P.cmX a t.1, t.2 + mle (t.1.drop (P.ln + lb)) fun w => kc la q.1 (brev 4 w))
noncomputable def mlift {n} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ) (k1 : ℕ) (kt kp : ℕ → ℕ) : IP Msg Cell ((ℕ → Cm K × AV K n) × List (AV K n)) := chal c0 fun c => send 2 fun y => (mq dK s sw (k1 + 1) la (M sw k1 (dK y) 0)).bind fun q => send 2 fun w =>
  resid (q.2 + mle q.1 (fun i => (T i).1 + c.1 * (T i).2) • M sw (k1 + 1 + 2 * la) (dK w) 0) <| bindR (mptree dK s sw sp kt kp 4 (List.ofFn c.2) (M sw (k1 + 1 + 2 * la) (dK w) 0)) fun t =>
  .ret (fun k => if k = 0 then (P.cmE a (List.ofFn c.2) c.1 0, AV.c (mle (List.ofFn c.2) fun J => (L J).1 + c.1 * (L J).2)) else if k = 1 then (P.cmE a (List.ofFn c.2) c.1 1, M sw k1 (dK y) 0) else
    (P.cmX a t.1, t.2 + AV.c (mle (t.1.drop (P.ln + lb)) fun w => kc la q.1 (brev 4 w))), [])
variable {P a lb la L T s c0} (e : P.n = a + (lb + 4))
include e
theorem tru_E {c : List K} (l : c.length = P.ln + lb) (de b : K) : P.tru V (P.cmE a c de b) = mle (c ++ [b]) fun J => (P.pr2 V a lb J).1 + de * (P.pr2 V a lb J).2 := by
  have := sum_app (c.take P.ln) (c.drop P.ln ++ [b]) (m := P.ln) (n := lb + 1) (by simp [l]) fun v J => v * ((P.pr2 V a lb J).1 + de * (P.pr2 V a lb J).2)
  rw [← List.append_assoc, List.take_append_drop, sum_comm] at this
  rw [mle_eq, ip, show (c ++ [b]).length = P.ln + (lb + 1) by simp [l]; omega, this]
  refine sum_congr rfl fun j m => ?_
  simp only [cmE, ip, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  rw [Rg, show P.n = a + 2 + (lb + 1 + 1) by omega]; refine (congrArg _ (sw_sum (a + 2) (by simp [l]) de (G _))).trans ?_
  rw [mul_sum]; exact sum_congr rfl fun y _ => by simp only [pr2, dm (mem_range.mp m), mul_assoc]
theorem tru_X {c : List K} (l : c.length = P.ln + lb + 4) (κ : ℕ → K) :
    mle c (fun J => κ (J / 2 ^ (P.ln + lb)) + V (J % 2 ^ P.ln) 3 (2 ^ a * (J / 2 ^ P.ln))) = mle (c.drop (P.ln + lb)) κ + P.tru V (P.cmX a c) := by
  have u := sum_app (c.take (P.ln + lb)) (c.drop (P.ln + lb)) (m := P.ln + lb) (n := 4) (by simp [l]) fun v J => v * κ (J / 2 ^ (P.ln + lb))
  have v := sum_app (c.take P.ln) (c.drop P.ln) (m := P.ln) (n := lb + 4) (by simp [l]; omega) fun v J => v * V (J % 2 ^ P.ln) 3 (2 ^ a * (J / 2 ^ P.ln))
  have o := sum_eq1 (c.take (P.ln + lb)); rw [show List.length _ = P.ln + lb by simp [l]] at o
  rw [List.take_append_drop] at u v; rw [← add_assoc, sum_comm] at v
  simp only [mle_eq, ip, l, mul_add, sum_add_distrib, u, v, show (c.drop (P.ln + lb)).length = 4 by simp [l], tru, cmX, Rg, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, zero_add, e]
  refine congrArg₂ _ (sum_congr rfl fun w _ => ?_) (sum_congr rfl fun j m => ?_)
  · rw [sum_congr rfl fun x m => by rw [(dm (mem_range.mp m) w).2, mul_assoc], ← sum_mul, o, one_mul]
  · rw [sum_app _ _ (List.length_replicate ..) fun v p => v * V j 3 p, mul_sum]
    exact sum_congr rfl fun z _ => by
      rw [(dm (mem_range.mp m) z).1, (dm (mem_range.mp m) z).2, sum_eq_single_of_mem 0 (mem_range.mpr (by positivity)) fun x _ n => by rw [eqT_zero, if_neg n, zero_mul, zero_mul], eqT_zero, if_pos rfl, one_mul, zero_add, mul_assoc]
variable [Fintype Cell] {ε : ℝ}
/-- fixed runs (no fingerprint) and the lift -/
theorem lift_safe (hs : s.OK ε) (l : la ≤ 15) (h0 : Draw ε ((1 + (P.ln + lb : ℕ)) / Fintype.card K) c0) (h : ¬ P.Lift V a lb la L T) : Safe ε (fun t => ∃ k < 3, (t k).2 ≠ P.tru V (t k).1) (P.lift a lb la L T dK s c0) := by
  have sub : ∀ (c : List K) (d : K) (A B : ℕ → K × K), mle c (fun J => (A J - B J).1 + d * (A J - B J).2) = mle c (fun J => (A J).1 + d * (A J).2) - mle c fun J => (B J).1 + d * (B J).2 := fun c d A B => by
    simp only [mle_eq, ip, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by simp; ring
  have e0 : ∀ (c : List K) (F : ℕ → K), mle (c ++ [0]) F = mle c F := fun c F => by simp [mle]
  have e1 : ∀ (c : List K) (F : ℕ → K), mle (c ++ [1]) F = mle c fun J => F (J + 2 ^ c.length) := fun c F => by simp [mle, folds_eq c]
  by_cases u : ∃ J < 2 ^ (P.ln + lb), L J - P.pr2 V a lb J ≠ 0
  · exact safe_chal h0 _ (pair_pr u) fun c z y => (safe_true hs.1 _ fun _ => trivial).bind fun q _ w => safe_check fun _ => (safe_true hs.1 _ fun _ => trivial).bind fun t _ =>
      ⟨0, by omega, fun x => z (by rw [sub, sub_eq_zero]; exact x.trans ((tru_E V e (by simp) _ _).trans (e0 _ _)))⟩
  have v : ∃ J < 2 ^ (P.ln + lb), P.pr2 V a lb (J + 2 ^ (P.ln + lb)) - P.anc V a lb la T J ≠ 0 := by
    by_contra v; push Not at u v; exact h fun J m => ⟨sub_eq_zero.mp (u J m), sub_eq_zero.mp (v J m)⟩
  refine safe_chal h0 _ (pair_pr v) fun c z y => ?_
  by_cases k : dK y 0 = P.tru V (P.cmE a (List.ofFn c.2) c.1 1); swap
  · exact (safe_true hs.1 _ fun _ => trivial).bind fun q _ w => safe_check fun _ => (safe_true hs.1 _ fun _ => trivial).bind fun t _ => ⟨1, by omega, k⟩
  let Mw := fun i => ∑ J ∈ range (2 ^ (P.ln + lb)), eqT (List.ofFn c.2) J * rest la (P.xw V a lb J) * eqT ((List.range la).map (P.xw V a lb J)) i
  refine (qrounds_safe dK (hs.d 1) (fun n rs => ip n (folds rs fun i => (T i).1 + c.1 * (T i).2) (folds rs Mw)) (fun n rs => by simpa using ip_deg _ _ _) (fun n rs => by simp only [folds_snoc, ip_succ n]) fun x => z ?_).bind
    fun q x w => safe_check fun c1 => (Leafs.Safe.and (ptree_safe dK hs (fun J => kc la q.1 (brev 4 (J / 2 ^ (P.ln + lb))) + V (J % 2 ^ P.ln) 3 (2 ^ a * (J / 2 ^ P.ln))) _ _ _ fun b => x.1 ?_) (ptree_len dK _ _ _)).bind
      fun t b => ⟨2, by omega, fun g => b.1 ?_⟩
  · rw [sub _ _ fun J => P.pr2 V a lb (J + 2 ^ (P.ln + lb)), sub_eq_zero]
    have := (tru_E V e (by simp) c.1 1).trans (e1 (List.ofFn c.2) _); rw [List.length_ofFn] at this
    rw [← this, ← k, x]
    simp only [folds_nil, Mw, anc, mle_eq, ip, List.length_ofFn, List.length_map, List.length_range, mul_sum, Prod.smul_mk, smul_eq_mul, ← sum_add_distrib]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · rw [c1, b, ip, pow_zero, sum_range_one, folds_sum, mle_eq (List.ofFn c.2), ip, List.length_ofFn]
    refine congrArg _ (sum_congr rfl fun J m => ?_)
    rw [mul_assoc, ← mle, ← leaf_prod l x.2, pt_eq]
    refine congrArg _ (prod_congr rfl fun w n => ?_)
    rw [(dm (mem_range.mp m) w).2, xw, brev_brev (mem_range.mp n), pow_add, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity)]
  · rw [tru_X V e (by simpa using b.2) fun w => kc la q.1 (brev 4 w), ← show t.2 + _ = P.tru V (P.cmX a t.1) from g]
    linear_combination -(mle (t.1.drop (P.ln + lb)) fun w => kc la q.1 (brev 4 w)) * two0 (K := K)
omit e in
theorem mlift_sim {n sw sp k1 kt kp d} (h : ∀ j < 4, AV.err n sw sp d (kp j + 0) (kp j + 1) = 0) :
    SimR (n := n) d (fun x y => ∀ k, y k = ((x k).1, (x k).2.1 d)) (P.mlift a lb la L T dK s c0 sw sp k1 kt kp) (P.lift a lb la L T id s c0) := by
  unfold mlift lift
  exact r_chal fun c => r_send (fun m => pm n sw k1 (dK m) d) fun y => r_mq (v := M sw k1 (dK y) 0) fun q => r_send (fun m => pm n sw (k1 + 1 + 2 * la) (dK m) d) fun w =>
    r_chk rfl ((mptree_sim 4 _ (M sw _ (dK w) 0) h).bind (by rintro t _ rfl; exact r_ret fun k => by split_ifs <;> rfl))
theorem mlift_safe (hs : s.OK ε) (l : la ≤ 15) (h0 : Draw ε ((1 + (P.ln + lb : ℕ)) / Fintype.card K) c0) {n sw sp k1 kt kp d} (z : ∀ j < 4, AV.err n sw sp d (kp j + 0) (kp j + 1) = 0) (h : ¬ P.Lift V a lb la L T) :
    Safe ε (fun t => (∀ r ∈ t.2, r.1 d = 0) → ∃ k < 3, (t.1 k).2.1 d ≠ P.tru V (t.1 k).1) (P.mlift (n := n) a lb la L T dK s c0 sw sp k1 kt kp) :=
  (mlift_sim dK z _ _ hs.1 (lift_safe V id e hs l h0 h)).mono fun _ y u => have ⟨_, b, k, c, g⟩ := y u; ⟨k, c, by rwa [b] at g⟩
end Slot
#print axioms Slot.mlift_safe
end TowerProofs
