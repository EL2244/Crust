import RecursiveVerifier.TextStages
import RecursiveVerifier.ClosedPads
/-! The end of the verifier's text: weight and closing give the last test. -/
set_option linter.deprecated false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf Finset
open TowerProofs (mle folds trunc push pdot)
open TowerProofs.HiddenFolds (ek xw ptE σ Cl)
variable {ρ : Env} {B : ℕ → Cu → Prop} {S : Shp} {mb : ℕ → ℕ → ℕ → Bool} {Mg : ℕ → ℕ → ℕ → FF} {f : Fo} {o : Op} {d : Od S} {dm : ℕ} {rp rw : List E} {v2 a : E}
theorem wp_pads (et) : ∀ P q l, dv ρ q = pdot l (fun j => fn ρ et (RecursiveVerifier.pos j)) → Wp ρ B (pads et P q l.length) fun y => ev ρ y = pdot (padv ρ P l) fun j => fn ρ et (RecursiveVerifier.pos j)
  | [], _, _, h => (wp_dot0 _).mono fun _ e => e.trans h
  | (true, x) :: P, q, l, h => (wp_dot0 _).bind fun y e => by have := wp_pads et P [(y, x)] (l.map (· * ev ρ x)) (by simp [pdot_map, e, h, mul_comm]); rwa [List.length_map] at this
  | (false, x) :: P, q, l, h => by have := wp_pads et P (q ++ [(x, g et (pos l.length))]) (l ++ [ev ρ x]) (by simp [pdot_snoc, h]; exact .inl rfl); rwa [List.length_append] at this
theorem wp_sqm : ∀ l, Wp ρ B (mp (fun x => mz x x) l) fun u => ∀ i, fn ρ u i = fn ρ l i ^ 2
  | [] => .pure (by simp)
  | x :: l => (wp_mz0 x x).bind fun _ e => (wp_sqm l).bind fun _ h => .pure fun i => by cases i; exacts [e.trans (pow_two _).symm, h _]
theorem wp_rgM (n f y zh l ih) : Wp ρ B (rgM n f y zh l ih) fun u => ev ρ u = rgF n (vs ρ f) (ev ρ y) (ev ρ zh) (ev ρ l) (ev ρ ih) := .ite (fun h => (wp_prod _).mono fun u e => by
    rw [e, rgF, is0 h.1, is0 h.2, zero_mul, zero_mul, zero_add, zero_add, ← List.drop_drop, mul_comm (List.prod (List.drop 3 _)), List.prod_take_mul_prod_drop, mul_comm, List.prod_take_mul_prod_drop]) fun _ => by
  wp wp_prod _ with y1, e1; wp wp_mad _ _ _ with y2, e2; wp wp_prod _ with y3, e3; wp wp_mad _ _ _ with y4, e4; refine (wp_prod _).mono fun y5 e5 => ?_
  simp only [vs_cons, List.prod_cons, vs_take, vs_drop] at e1 e3 e5; rw [e5, e4, e3, e2, e1, rgF]
theorem wp_ring {s : Sp} {zh ih} (c : ℕ → FF) (l : rw.length = s.nb + 8) : ∀ n j cv a, (∀ i < (if j ≤ 32 then s.nb + 12 else s.nb + 11), fn ρ cv i = c i ^ 2 ^ (j - 1)) →
    Wp ρ B (ring s rw zh ih n j cv a) fun y => ev ρ y = ev ρ a + ∑ i ∈ range n, rgF (s.k0 + 5) (R (s.nb + 8) fun b => 1 + c b ^ 2 ^ (j + i) + fn ρ rw b) (c (s.nb + 8) ^ 2 ^ (j + i)) (ev ρ zh) (c (s.nb + 9) ^ 2 ^ (j + i)) (ev ρ ih) *
      c (if j + i < 32 then s.nb + 11 else s.nb + 10) ^ 2 ^ (j + i)
  | 0, _, _, _, _ => .pure (by simp)
  | n + 1, j, cv, a, h => by
    refine Wp.bind (Ψ := fun u => ∀ i < (if j + 1 ≤ 32 then s.nb + 12 else s.nb + 11), fn ρ u i = c i ^ 2 ^ j) (.ite (fun e => .pure (by subst e; exact h)) fun e => (wp_sqm _).mono fun u q i m => ?_) fun u q => ?_
    · rw [q, fn_take, trunc, if_pos (by split at m <;> split <;> omega), h i (by split at m <;> split <;> omega), ← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have t : vs ρ (eqPad u rw) = R (s.nb + 8) fun b => 1 + c b ^ 2 ^ j + fn ρ rw b := by rw [eqPad_eq, l]; exact R_cg fun b m => by rw [q b (by split <;> omega)]
    wp wp_rgM _ _ _ _ _ _ with y5, e5; wp wp_mad _ _ _ with y6, e6
    refine (wp_ring c l n (j + 1) u y6 q).mono fun y e => ?_
    rw [e, e6, e5, t, sum_range_succ', ← fn, ← fn, ← fn, q _ (by split <;> omega), q _ (by split <;> omega), q _ (by split <;> split <;> omega)]
    simp only [rgF, add_assoc j, add_comm 1, add_zero, add_assoc s.nb, add_assoc s.k0]; ring
theorem zw_R {α β γ : Type} (F : α → β → γ) (n p q) : List.zipWith F (R n p) (R n q) = R n fun i => F (p i) (q i) := by simp [R]
theorem eq_hi : ∀ (a : List FF) i, 2 ^ a.length ≤ i → TowerProofs.eqT a i = 0
  | [], i, h => if_neg (by simp at h; omega)
  | x :: a, i, h => by rw [TowerProofs.eqT, eq_hi a _ (by rw [List.length_cons, pow_succ] at h; omega), mul_zero]
theorem wp_weight (h : Fit S) (hf : FoOk ρ S mb f) (ho : OpOk ρ S o d) (e : rp = o.r1 ++ o.ra.take S.mh) (e' : rw = rp.take (8 - S.k0) ++ o.rr ++ rp.drop (8 - S.k0)) :
    Wp ρ B (weight (sp S dm) f o rp rw v2) fun a => V2 ρ S mb Mg f rw v2 → ∀ l, (S.zk → l = padv ρ (f.P ++ o.P) (padTable ρ S mb f)) →
      ev ρ a + ∑ j : Fin S.t0, d.γ0 ^ (j.1 + 1) * mle (vs ρ rp) (xw (ptE (d.X0 j))) = mle (vs ρ rp) (tabB ρ S mb o d (tabA ρ S mb Mg f) l) := by
  obtain ⟨k6, R1, -, n6, sz, mq, -, -, -, -, -, n20, -⟩ := h
  have lp : rp.length = 2 + S.nb := by rw [e, List.length_append, List.length_take, ho.r1, ho.ra]; omega
  have lw : rw.length = S.nb + 8 := by simp [e', ho.rr, lp, k6]; omega
  have lc : (f.rl ++ f.xz.drop 8).length = S.nb + 8 := by simp [hf.rl, hf.xz]; omega
  have ew : vs ρ rw = (S.builtIop mb).rw (vs ρ rp) (vs ρ o.rr) := by simp only [e', vs_app, vs_take, vs_drop]; rfl
  have p7 : 2 ^ 7 ≤ 2 ^ S.nb := Nat.pow_le_pow_right two_pos n6
  unfold weight
  wp wp_prod _ with y1, e1; wp wp_eqAt _ (by rw [List.length_drop, lw, show S.nb + 8 - 3 = S.nb + 5 from rfl, pow_add]; simp only [sp, k6]; split <;> omega) with y2, e2
  wp wp_mul _ _ with y3, e3; wp wp_mad _ _ _ with y4, e4; wp wp_mul _ _ with y5, e5
  wp wp_gho (wp_eqAt _ (Nat.two_pow_pos _)) with y, ey; wp wp_gho (wp_eqAt _ (Nat.two_pow_pos _)) with zh, ez; wp wp_gho <| wp_eqAt _ (by rw [show ((rw.drop ((sp S dm).k0 + 5)).take 3).length = 3 by simp [sp, lw, k6]; omega]; decide) with y6, e6; wp wp_gho (wp_mul _ _) with ih, ei
  wp wp_ring (s := sp S dm) _ lw 64 0 _ _ (fun i _ => (pow_one _).symm) with y7, e7
  wp wp_gho (wp_eqT _ (by decide)) with et, ⟨-, ee⟩; wp wp_mz0 _ _ with y8, e8; wp wp_mz0 _ _ with y9, e9; wp wp_mz _ _ _ with z1, u1; wp wp_gho (wp_horner _ _) with z2, u2
  replace ee : fn ρ et = TowerProofs.eqT ((vs ρ rp).take 8) := by rw [ee, vs_take]; funext i; unfold trunc; split; rfl; exact (eq_hi _ _ (by rw [show ((vs ρ rp).take 8).length = 8 by simp [lp]; omega]; omega)).symm
  wp wp_gho <| wp_pads et _ _ (padTable ρ S mb f) (by
    rw [padTable, pdot_skip, dv_cons, u2, hf.s6.1, len_R, fn_R, dv_nil, add_zero, sum_congr rfl fun j m => by rw [trunc, if_pos (mem_range.1 m), ← pos_skip (mem_range.1 m), ← fn.eq_1]]) with z3, u3
  wp wp_gho (wp_mul _ _) with z4, u4
  refine (wp_mz _ _ _).mono fun a u v l hl => ?_
  have ft : (S.builtIop mb).Fit (frM S mb Mg) (vs ρ f.xz) (vs ρ f.rl) (ev ρ f.l2) 1 l 42 := Shp.fit mb Mg k6 n6 (by simp [hf.xz]) (by simp [hf.rl]) (by
    split
    · next z => rw [hl z, padv, (pdot_ops (ev ρ) (fun _ => 0) _ _).2, List.filter_append, List.length_append, hf.P, ho.P]; simp [padTable]; omega
    · next z => exact ⟨hf.l2 (by simpa using z), rfl⟩)
  have w := NarrowIop.wt_uni (ev ρ f.mu) (ev ρ f.al) (ev ρ o.l3) (fun j => if j < 32 then ev ρ f.g0 else ev ρ f.g1) ft (rp := vs ρ rp) (rr := vs ρ o.rr) (by simp [lp, k6]) (by simp [ho.rr])
  unfold tabB
  rw [mle_a, mle_s]; refine congrArg (· + _) (Eq.trans ?_ w.symm)
  rw [← ew, show (frM S mb Mg).v2 _ _ _ _ = ev ρ v2 from (Fr.v2_eq ..).trans v.symm, sum_congr rfl fun j _ => congrArg (· * _) (Fr.rg_uni (frM S mb Mg) _ _ hf.l2 j)]
  have x1 : ev ρ y1 = Fr.eqp ((vs ρ f.xz).take 3) ((vs ρ rw).take 3) := by
    rw [e1, eqPad_eq, eqp_zip, ← vs_take, ← vs_take, vs_eq, vs_eq, show (rw.take 3).length = (f.xz.take 3).length by simp [lw, hf.xz], zw_R]; simp only [add_right_comm]
  have x7 : ∀ j, List.zipWith (fun x y => 1 + x + y) ((vs ρ f.rl ++ (vs ρ f.xz).drop 8).map (· ^ 2 ^ j)) (vs ρ rw) = R (S.nb + 8) fun b => 1 + fn ρ (f.rl ++ f.xz.drop 8 ++ [if S.zk then y else Z, f.l2, f.g1, f.g0]) b ^ 2 ^ j + fn ρ rw b := fun j => by
    rw [← vs_drop, ← vs_app, vs_eq, vs_eq rw, map_R, lc, lw, zw_R]; exact R_cg fun b m => by rw [fn_app _ [_, _, _, _], if_pos (by omega)]
  have x8 : ∀ i, fn ρ (f.rl ++ f.xz.drop 8 ++ [if S.zk then y else Z, f.l2, f.g1, f.g0]) (S.nb + (8 + i)) = fn ρ [if S.zk then y else Z, f.l2, f.g1, f.g0] i := fun i => by rw [fn_app, if_neg (by omega), lc]; congr 1; omega
  have x9 : fn ρ o.c0 42 = TowerProofs.eqT (vs ρ o.rr) 42 := by rw [ho.c0]; exact if_pos R1
  simp only [sp, zero_add, vs_drop, vs_take, vs_app, k6, ee, ← fn.eq_1, apply_ite (fn ρ _), x8 0, x8 1, x8 2, x8 3, fn_zero, fn_succ, apply_ite (ev ρ), ev_Z, Nat.reduceSub, Nat.reducePow, Nat.reduceDiv, Nat.reduceAdd, x9] at e2 ey ez e6 e7 e8 e9 u3 u
  rw [u, u1, e9, e8, e7, e5, e4, e3, x1, e2, u4, u3, ei, e6, ez, ey, hf.a8, hf.s0]
  simp only [x7, k6, Nat.reduceAdd, Nat.reducePow]
  cases z : S.zk
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true, hl z]
theorem R_get {α : Type} (l : List α) (x) : R l.length (l.getD · x) = l := List.ext_getElem (by simp) fun i _ b => by simp [R, b]
theorem wp_mi {α β : Type} {F : α → M β} {Q : ℕ → β → Prop} {l : List α} {n} (x) (e : l.length = n) (h : ∀ i < n, Wp ρ B (F (l.getD i x)) (Q i)) : Wp ρ B (mp F l) fun u => u.length = n ∧ ∀ y, ∀ i < n, Q i (u.getD i y) := by
  subst e; have := wp_mR _ _ h; rwa [R_get] at this
theorem dv_eq (p : List (E × E)) (x) : dv ρ p = ∑ i ∈ range p.length, ev ρ (p.getD i x).1 * ev ρ (p.getD i x).2 := by rw [← dv_R, R_get]
theorem kz {p : List Tm} {q : List E} {F} (e : (vk ρ p).map ek = R q.length F) : (vs ρ (List.zipWith (k · + ·) p q)).prod = RecursiveVerifier.kp (vs ρ q) F := by
  rw [show vs ρ (List.zipWith (k · + ·) p q) = List.zipWith (· + ·) ((vk ρ p).map ek) (vs ρ q) by simp [vs, vk, List.map_zipWith], e, ← kp_zip _ _ (by simp)]
  exact kp_cg fun b m => (get_R ..).trans (if_pos (by simpa using m))
theorem wp_cj (y : FF) (l : List E) (b) (u : E × Tm) (h : ek (u.2.v ρ) = y ^ 2 ^ (b - 1)) : Wp ρ B (fl (fun (u : E × Tm) (y : E × ℕ) => do let a ← (if y.2 = 0 then pure u.2 else mulk u.2 u.2); let v ← mad u.1 (y.1 + k a); pure (v, a)) u (l.zipIdx b))
    fun r => ev ρ r.1 = ev ρ u.1 * RecursiveVerifier.kp (vs ρ l) fun i => y ^ 2 ^ (b + i) := by
  induction l generalizing b u with
  | nil => exact .pure (mul_one _).symm
  | cons x l ih =>
    rw [List.zipIdx_cons, fl]
    refine Wp.bind (Ψ := fun r : E × Tm => ek (r.2.v ρ) = y ^ 2 ^ b ∧ ev ρ r.1 = ev ρ u.1 * (y ^ 2 ^ b + ev ρ x)) (Wp.bind (Ψ := fun a : Tm => ek (a.v ρ) = y ^ 2 ^ b) (.ite (fun e => .pure ?_) fun e => (wp_mulk _ _).mono fun a q => ?_)
      fun a q => (wp_mul _ _).bind fun v z => .pure ?_) fun r q => (ih (b + 1) r q.1).mono fun w z => ?_
    · cases (e : b = 0); exact h
    · rw [q, h, ← pow_two, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero e)]
    · dsimp only; rw [z, ev_add, ev_k, q, add_comm]; exact ⟨rfl, rfl⟩
    · rw [z, q.2, vs_cons, RecursiveVerifier.kp, mul_assoc]; simp only [add_assoc, add_comm 1, add_zero]
theorem wp_str {ea ra : List E} {μ N n} (v : ℕ → E) {V : ℕ → FF} (m : 0 < μ) (q : fn ρ ea = trunc ((N + μ - 1) / μ) (TowerProofs.eqT (vs ρ ra))) (l : n ≤ N ∧ N ≤ μ * 2 ^ ra.length) (e : ∀ i, ev ρ (v i) = V i) (z : ∀ i, n ≤ i → V i = 0) :
    Wp ρ B (mp (fun i => dot (R ((n - i + μ - 1) / μ) fun a => (v (i + μ * a), g ea a))) (List.range μ)) fun u => ∀ b < μ, fn ρ u b = mle (vs ρ ra) fun a => V (b + μ * a) :=
  (wp_mr (Q := fun b y => ev ρ y = mle (vs ρ ra) fun a => V (b + μ * a)) μ fun b _ => (wp_dot0 _).mono fun y u => by
    rw [u, dv_R, mle_str _ m (by simpa using l.1.trans l.2) z]
    exact sum_congr rfl fun a p => by rw [e, ← fn.eq_1, q, trunc, if_pos ((mem_range.1 p).trans_le (Nat.div_le_div_right (by omega)))]).mono fun u x => x.2 Z
theorem wp_closing (h : Fit S) (ho : OpOk ρ S o d) (e : rp = o.r1 ++ o.ra.take S.mh) :
    Wp ρ B (closing (sp S dm) o rp a) fun _ => ∀ A, ev ρ a + ∑ j : Fin S.t0, d.γ0 ^ (j.1 + 1) * mle (vs ρ rp) (xw (ptE (d.X0 j))) = mle (vs ρ rp) A → Last ρ S o d A := by
  obtain ⟨k6, -, -, -, sz, mq, li, n1, n2, -, -, -, H0, -⟩ := h
  have lp : rp.length = 8 - S.k0 + S.nb := by rw [e, List.length_append, List.length_take, ho.r1, ho.ra]; omega
  have m0 := Nat.two_pow_pos S.mm; have m1 := Nat.mul_pos m0 H0
  unfold closing
  wp wp_kap' _ with kq, c0
  wp wp_mi (Q := fun j y => ev ρ y = RecursiveVerifier.kp (vs ρ kq) (σ^[·] (ptE (d.X0 j)))) (Z, []) ho.A.1 fun j l => (wp_prod _).mono fun y u => u.trans (kz (by rw [ho.A.2 _ j l, ← lp, ← len_vs (ρ := ρ) kq, c0.length_eq, len_vs])) with y1, e1
  wp wp_dot0 _ with y2, e2; wp wp_prod _ with y3, e3; wp wp_mle _ _ with fe, e4
  wp wp_fl (fun l b => ev ρ b * ((vs ρ l).map (1 + ·)).prod = ev ρ (a + y3) * ((vs ρ (o.ra.drop S.mh)).map (1 + ·)).prod) (fun x l b i => (wp_mad _ _ _).mono fun y u => by rw [u, ← i, vs_cons, List.map_cons, List.prod_cons]; ring) _ _ rfl with y5, e5
  wp wp_kap' _ with ki, ci; wp wp_kap' _ with ka, ca; wp wp_eqT _ (by positivity) with ei, ⟨-, e6⟩
  wp wp_eqT _ (Nat.div_pos (by simp only [sp, Sp.k1]; omega) m0) with ea, ⟨-, e7⟩
  wp wp_mr _ fun i _ => wp_cj _ ki 0 _ (pow_one _).symm with c1, e8
  have nN : max (sp S dm).k1 (sp S dm).k2 ≤ 2 ^ S.mm * 2 ^ o.ra.length := by simp only [sp, Sp.k1, Sp.k2, ho.ra]; omega
  refine (wp_str _ (V := S.pn.ck d.sd (vs ρ ki)) m0 e7 ⟨by simp only [sp, Sp.k1]; omega, nN⟩ (fun i => ?_) (fun i l => dif_neg (not_lt.2 l))).bind fun cj e9 => ?_
  · unfold Pn.ck; split
    · next l => have := e8.2 (Z, cs 0) i l; simp only [zero_add, ev_k, ← fk.eq_1, (ho.sd ⟨i, l⟩).1, (ho.sd ⟨i, l⟩).2] at this; rw [g, List.getD_map (d := (Z, cs 0)), this]; rfl
    · next l => exact fn_big (by rw [List.length_map, e8.1]; exact not_lt.1 l)
  wp wp_str (fun i => ⟨gk o.gg i, gk o.g2 i, cs 0⟩) (V := S.pn.gK d.g d.g2) m0 e7 ⟨le_rfl, nN⟩ (fun i => by rw [ev_def, ← fk.eq_1, ← fk.eq_1, ho.gg, ho.g2, v_cs, show ek 0 = 0 from TowerProofs.HiddenFolds.ek_0, zero_mul, add_zero, mul_comm]; rfl)
    (fun i l => by rw [Pn.gK, trunc, trunc, if_neg (show ¬ i < S.pn.k + S.pn.r from not_lt.2 (le_of_max_le_left l)), if_neg (show ¬ i < S.pn.k2 from not_lt.2 (le_of_max_le_right l)), mul_zero, add_zero]) with gp, e10
  refine (wp_mi (n := S.t1) (Q := fun j y => let x := ptE (d.X1 j); ev ρ y.1 * ev ρ y.2 = (mle (vs ρ o.ri) (trunc S.pn.w fun i => oF (dF (d.cs j) i)) * ∑ b ∈ range (2 ^ S.mm), mle (vs ρ o.ra) (fun a => S.pn.ck d.sd (vs ρ ki) (b + 2 ^ S.mm * a)) * xw x b +
    ∑ b ∈ range (2 ^ S.mm), mle (vs ρ o.ra) (fun a => S.pn.gK d.g d.g2 (b + 2 ^ S.mm * a)) * xw x b) * (RecursiveVerifier.kp (vs ρ ka) (fun b => σ^[b + S.mm] x) * d.γ1 ^ (j + 1))) ((Z, [], []), Z) (by simp [ho.D.1, ho.g1.1]) (fun j l => ?_)).bind fun y6 e11 => ?_
  · obtain ⟨p1, p2, p3⟩ := ho.D.2 (Z, [], []) j l
    rw [show (o.D.zip o.g1).getD j ((Z, [], []), Z) = (o.D.getD j (Z, [], []), g o.g1 j) by simp [g, ho.D.1, ho.g1.1, l]]
    generalize o.D.getD j _ = x at p1 p3
    rw [R_add] at p3
    wp wp_tens (fun x => ev ρ x = ek (x.a.v ρ)) (fun a b u v => (wp_mulk _ _).bind fun y q => .pure ⟨ev_k _, by rw [ev_k, q, u, v]⟩) (List.forall_mem_map.2 fun _ _ => ev_k _) (n := S.mm) (z := ptE (d.X1 j))
      (by rw [show vs ρ ((x.2.2.take (sp S dm).mm).map k) = ((vk ρ x.2.2).map ek).take S.mm by simp [vs, vk, sp, Function.comp_def], p3, List.take_left' (len_R ..)]) with tb, t
    wp wp_dot0 _ with u, q1; wp t _ with a, q2; wp t _ with b, q3; wp wp_mad _ _ _ with y, q4; wp wp_prod _ with z, q5
    refine .pure ?_
    rw [vs_app, List.prod_append, kz (F := fun b => σ^[b + S.mm] (ptE (d.X1 j))) (by
      rw [show (vk ρ (x.2.2.drop (sp S dm).mm)).map ek = ((vk ρ x.2.2).map ek).drop S.mm by simp [vk, sp], p3, List.drop_left' (len_R ..), ← len_vs (ρ := ρ) ka, ca.length_eq, len_vs, ho.ra]; simp only [add_comm])] at q5
    rw [dv_zip _ _ (n := 3 * 2 ^ S.kk) (by rw [← p2, ← p1]; simp [vk]), fn_mapk, e6] at q1
    simp only [q4, q5, q1, q2, q3, vs_cons, vs_nil, List.prod_cons, List.prod_nil, mul_one, ← fn.eq_1, ho.g1.2 j l, mle_dot (vs ρ o.ri) (n := S.pn.w) (by simpa [ho.ri] using li)]
    refine congrArg (· * _) (congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun i m => ?_) (sum_congr rfl fun i m => ?_)) (sum_congr rfl fun i m => ?_))
    · rw [trunc, if_pos (show i < 3 * 2 ^ (sp S dm).kk from mem_range.1 m), mul_comm, fk, v_gk, p1]; rfl
    · rw [e9 i (mem_range.1 m), mul_comm]
    · exact (congrArg _ (e10 i (mem_range.1 m))).trans (mul_comm ..)
  wp wp_dot0 _ with y7, e12; wp wp_prod _ with pa, e13; wp wp_prod _ with pi, e14; wp wp_dot0 _ with y8, e15
  refine (wp_is _ _).mono fun _ u A hA => ?_
  have x1 : ev ρ (a + y3) = mle ((vs ρ o.ra).take S.mh) (folds (vs ρ o.r1) A) := by
    rw [mle, ← TowerProofs.folds_append, ← vs_take, ← vs_app, ← e, ← mle, ← hA, ev_add, e3, vs_cons, List.prod_cons, e2, dv_zip _ _ (n := S.t0) (by simp [e1.1]), ← Fin.sum_univ_eq_sum_range (fun j => fn ρ y1 j * fn ρ o.g0 j), sum_mul]
    exact congrArg _ (sum_congr rfl fun j _ => by rw [mle_xw c0, ho.g0.2 j j.2, ← e1.2 Z j j.2, fn, g]; ring)
  rw [dv_eq _ (Z, Z), e11.1, sum_congr rfl fun j m => e11.2 _ j (mem_range.1 m), ← Fin.sum_univ_eq_sum_range] at e12
  simp only [vs_nil, List.map_nil, List.prod_nil, mul_one, x1, vs_drop] at e5
  simp only [dv_cons, dv_nil, add_zero, e15, e14, e13, e12, e4, e5, ho.fin] at u
  unfold Last
  simp only [S.pn.col_end d.sd d.g d.g2 ci ca, mle_trunc _ (show S.mh ≤ (vs ρ o.ra).length by simpa [ho.ra]), ← u, ← sum_mul]; ring
#print axioms wp_weight
#print axioms wp_closing
end RecursiveVerifier.NodeText
