import Proof.FoldLevel
/-! The table that the model's extractor names is the one that Reads names. -/
open Finset Classical
set_option linter.deprecated false
namespace ReadStatement
open TowerProofs TowerProofs.HiddenFolds TowerField RecursiveVerifier RecursiveGate SeededPinCounts
theorem ip_k {m k x} {g g' : ℕ → FF} (l : k ≤ 2 ^ m) (s : Sup k g) (e : ∀ i < k, g i = g' i) : ip m (xw x) g = (cmb XP k g').eval x := by
  rw [cmb_ev, ip, ← sum_subset (range_mono l) fun i _ n => mul_eq_zero_of_right _ (s i (by simpa using n))]; exact sum_congr rfl fun i m => by rw [e i (mem_range.1 m)]
theorem ev_cg {k x} {g g' : ℕ → FF} (e : ∀ i < k, g i = g' i) : (cmb XP k g).eval x = (cmb XP k g').eval x := by rw [cmb_ev, cmb_ev]; exact sum_congr rfl fun i m => by rw [e i (mem_range.1 m)]
theorem tl_ok : ∀ {r n} j m s, chainU r n → (n :: r).drop j = m :: s → chainU s m
  | _, _, 0, _, _, k, e => by cases e; exact k
  | [], _, _ + 1, _, _, _, e => by simp at e
  | _ :: _, _, j + 1, m, s, k, e => tl_ok j m s k.2.2.2.2 e
variable {V : Validator} {w : Shw} {p : ℕ} (h : Fit w p) {z : Shown} (k : shw z.kind = w) (cd : ∀ l ≤ w.ls.length, V.code z.kind l = codeU w p l) (ps : V.pass z = passN z) {f : Cf} {C : Set Call} (n : C.InjOn (f · |>.1))
  {Ut : List (Tab (List K))} {δ : ℕ → W} {e l3 : List K} {H : Hv} (hd : ∀ l ≤ w.ls.length, ∃ x t r, Pth (Ac f C) (.replicate (hb w l) 0) (δ l) (x :: t) ∧ x.q = eW.symm (WholeMessageStep.w4 (WholeMessageStep.ms r) 4) ∧
    (l = 0 → w.s.zk → ∀ j < w.s.R + 2 + w.s.ns, ((raw (x :: t)).getD (at8 (8 + j)) 0).toBitVec = e.getD j 0) ∧ ∀ q c, Ut.getD l (fun _ => none) q = some c ↔ Opa (Ac f C) (tdw w l) r q c)
  (rr : ∀ l ≤ w.ls.length, Rn (lv w l).R (dE (H.rr l)) = Rn (lv w l).R fun i => co z (coA w l + i)) (g : ∀ i < (lv w w.ls.length).k, dE H.g i = nx z w.ls.length [] i)
include h k cd ps n hd rr g
theorem mu_reads : ∀ s j F, j ≤ w.ls.length → w.ls.drop j = s → w.pU.Mu Ut H.g (s.map (·.lw dE)) (lv w j).k (j + 1) (H.cl s (j + 1)) F →
    Sup (lv w j).k F ∧ ∃ v, Reads V f C z ((List.range' (j + 1) s.length).map δ) (j + 1) v ∧ ∀ i < (lv w j).k, F i = nx z j v i
  | [], j, F, u, a, b => by
    obtain rfl : j = w.ls.length := by have := congrArg List.length a; simp at this; omega
    cases b; exact ⟨fun i l => if_neg (by omega), [], rfl, fun i l => (if_pos l).trans (g i l)⟩
  | m :: s, j, _, _, a, ⟨F, G, b, ⟨⟨c0, _⟩, c1, c2⟩, rfl⟩ => by
    have u : j + 1 ≤ w.ls.length := by have := congrArg List.length a; simp at this; omega
    obtain rfl : lv w (j + 1) = m := by have := congrArg (·[0]?) a; simp at this; simp [lv, this]
    have ch := tl_ok j (lv w j) (lv w (j + 1) :: s) h.1.1.1 (by rw [List.drop_eq_getElem_cons (by simp; omega), lv, List.getD_eq_getElem _ _ (by simp; omega)]; exact congrArg _ a)
    obtain ⟨sp, v, rd, q⟩ := mu_reads s (j + 1) F u (by rw [← List.tail_drop, a]; rfl) b; obtain ⟨x, t, r, d1, d2, d3, d4⟩ := hd _ u; obtain ⟨_, o⟩ := lv_ok h u; have y := lv_z h u
    choose A hA using fun a i => t3_sur (G a i); obtain ⟨T, s1, s2⟩ := tab_of (ix_on h u) fun a i => A (a / 3) i (a % 3); have P := Nat.two_pow_pos (lv w (j + 1)).R
    have rw3 : rw w (j + 1) = 3 * 2 ^ (lv w (j + 1)).R := rfl; have pk : w.pU.pK = ptE := funext pt_eq
    have s3 : ∀ a < 2 ^ (lv w (j + 1)).R, ∀ i < (lv w (j + 1)).k, t3 (fun a => eu (T.getD (ixU w p (j + 1) a i) 0)) (3 * a) = G a i := fun a l i c => by
      rw [← hA, t3, s2 _ (by omega) i c, s2 _ (by omega) i c, s2 _ (by omega) i c]; simp only [Nat.mul_add_mod, Nat.mul_add_div three_pos, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos]; rfl
    refine ⟨fun i l => c0 _ _ (.inr ((Nat.le_div_iff_mul_le P).2 (by rwa [mul_comm, ← ch.2.1]))), T, ⟨v, ?_⟩, fun i l => ?_⟩
    · rw [cd _ u, ps]; refine (level h u k n d1 d2 d3 c1 (fun q' => mem_filter.trans ((and_iff_right (mem_univ _)).trans (exists_congr fun c => and_congr (d4 ..) ?_))) s1 fun q' m c a δ b i l => ?_).imp fun _ => (⟨rd, ·⟩)
      · rw [sub_eq_zero, pk, ip_k o.2.1.1 sp q, ← rr _ u, Fo, if_neg (by simp), add_zero]; rfl
      obtain ⟨_, a', c3⟩ := (mem_filter.1 (c2 m)).2; cases a'.symm.trans (congrArg _ ((d4 ..).2 a)); rw [← Nat.div_add_mod i 3]
      refine ev_split (t := fun a i => T.getD (ixU w p (j + 1) a i) 0) (by omega) (by omega) ?_ _ (by omega)
      rw [ev_cg (s3 _ (by omega)), ← pk]; refine (c3 _ (by omega : i / 3 < 2 ^ (lv w (j + 1)).R)).trans ?_; simp only [t3, Function.comp]; rw [b _ (by omega), b _ (by omega), b _ (by omega)]; rfl
    · dsimp only; rw [← s3 _ (Nat.mod_lt _ P) _ (Nat.div_lt_of_lt_mul (ch.2.1 ▸ l)), nx, k, if_neg (by omega)]; have := Nat.mod_add_div i (2 ^ (lv w (j + 1)).R)
      simp only [t3, ixU, Function.comp, ne_eq, Nat.succ_ne_zero, not_false_eq_true, if_true, rw3, mul_assoc, Nat.add_right_comm _ _ (3 * _), ← Nat.mul_add, this]
theorem top_reads {y} (c : w.s.zk → y = co z (coA w 0 + w.s.k0)) {F : ℕ → ℕ → FF} {F0 G v} (mu : w.pU.Mu Ut H.g (w.ls.map (·.lw dE)) w.l0.k 1 (H.cl w.ls 1) G) {I : Finset (Fin (w.l0.t * 2 ^ w.l0.d))} (a : w.l0.a ≤ #I)
    (i : ∀ q, q ∈ I ↔ ∃ c, Ut.getD 0 (fun _ => none) q = some c ∧ Fo w 0 e c (Rn w.s.k0 (dE (H.rr 0))) y - ip w.l0.m (xw (ptE q)) G = 0) (z0 : ∀ r i, w.l0.k ≤ i → F r i = 0) (wv : ∀ i, Pn.wd (8 - w.s.k0) F (i + 256 * w.s.zb) = ek (v i))
    (b : ∀ q ∈ I, ∀ c, Ut.getD 0 (fun _ => none) q = some c → (∀ r < 2 ^ w.s.k0, (cmb XP w.l0.k (F r)).eval (ptE q) = Dk w 0 e c r) ∧ (w.s.zk → (cmb XP w.l0.k F0).eval (ptE q) = t3 (Dk w 0 e c) (2 ^ w.s.k0))) :
    ∃ T, Reads V f C z ((List.range' 0 (w.ls.length + 1)).map δ) 0 T ∧ (fun c => if c < 256 * p then (T.getD c 0).toBitVec else 0) = v := by
  have u := Nat.zero_le w.ls.length; obtain ⟨sp, v', rd, q⟩ := mu_reads h k cd ps n hd rr g _ 0 G u rfl mu; obtain ⟨x, t, r, d1, d2, d3, d4⟩ := hd _ u; obtain ⟨_, o⟩ := lv_ok h u; have y := lv_z h u; have R0 : (lv w 0).R = w.s.k0 := h.1.1.2.1.1
  have fx : ∀ r < 2 ^ w.s.k0, ∀ j < w.l0.k, ∃ u, F r j = eu u := fun r l j m => have ⟨u, e⟩ := φ_fix (same (ptE_inj (y.1.trans (by omega))) (k := w.l0.k) (f := fun j => φ64 (F r j)) (y.2.1.trans a) (fun x m => by
    obtain ⟨c, s, -⟩ := (i x).1 m; have t := (b x m c s).1 r l
    have : φ64 (Dk w 0 e c r) = Dk w 0 e c r := by have := w.s.φ_dc e c r; rw [Shp.dc, if_neg (by omega), TowerProofs.trunc] at this; rw [Dk, if_neg (by simp), if_pos l]; exact this
    rw [t, ← this, ← t, ← Polynomial.eval_map_apply, cmb_map, ← pt_eq, φ_io, cmb_ev]; simp only [mul_comm]) j m); ⟨⟨u⟩, e⟩
  choose! A hA using fx; choose B hB using fun i => t3_sur (F0 i); obtain ⟨T, s1, s2⟩ := tab_of (ix_on h u) fun a i => if a < 2 ^ w.s.k0 then A a i else B i (a - 2 ^ w.s.k0)
  have rw0 : rw w 0 = 2 ^ w.s.k0 + 3 * w.s.zk.toNat := rfl; have K0 : (lv w 0).k = w.l0.k := rfl
  refine ⟨T, ⟨v', ?_⟩, funext fun y => ek_inj ?_⟩
  · rw [cd _ u, ps]; refine (level h u k n d1 d2 d3 a (fun q' => (i q').trans (exists_congr fun _ => and_congr (d4 ..) ?_)) s1 fun q' m c a δ e j l => ?_).imp fun _ => (⟨rd, ·⟩)
    · rw [sub_eq_zero, ← rr _ u, R0]; refine Eq.congr ?_ (ip_k o.2.1.1 sp q); unfold Fo; exact congrArg _ (ite_congr rfl (fun g => by rw [c g.2]) fun _ => rfl)
    obtain ⟨b1, b2⟩ := b q' m c ((d4 ..).2 a); by_cases s : j < 2 ^ w.s.k0; exact (ev_cg fun i m => by rw [s2 j l i m, if_pos s, hA j s i m]).trans ((b1 j s).trans (e j l).symm)
    have zk : w.s.zk := by_contra fun z => by simp [z] at rw0; omega
    simp only [zk, Bool.toNat_true] at rw0; rw [← Nat.add_sub_cancel' (not_lt.1 s)]
    refine ev_split (t := fun a i => T.getD (ixU w p 0 a i) 0) (q'.2.trans_le y.1) (by omega) ((ev_cg fun i m => ?_).trans ((b2 zk).trans ?_)) _ (by omega)
    · rw [← hB, t3, s2 _ (by omega) i m, s2 _ (by omega) i m, s2 _ (by omega) i m, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp only [Nat.add_sub_cancel_left, Nat.sub_self]; rfl
    · simp only [t3, Function.comp]; rw [e _ (by omega), e _ (by omega), e _ (by omega)]
  have k8 := pow_k0 h; have kk := h.2.1.2.2.2; have O := Nat.two_pow_pos (8 - w.s.k0); rw [← wv, Pn.wd, ← Nat.mod_mod_of_dvd _ (Dvd.intro _ k8), Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega)]
  have m : y % 256 / 2 ^ (8 - w.s.k0) < 2 ^ w.s.k0 := Nat.div_lt_of_lt_mul (by omega); have v := Nat.mod_lt (y % 256) O
  split; swap; rw [z0 _ _ (by rw [kk]; exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_left ..))]; exact ek_0
  have l : y % 256 % 2 ^ (8 - w.s.k0) + 2 ^ (8 - w.s.k0) * (y / 256 + w.s.zb) < w.l0.k := by have := Nat.mul_le_mul_left (2 ^ (8 - w.s.k0)) (show y / 256 + w.s.zb + 1 ≤ p + w.s.zb by omega); rw [Nat.mul_succ] at this; omega
  have := s2 _ (m.trans_le (by omega)) _ l; rw [if_pos m] at this; rw [hA _ m _ l, ← this, ixU, if_neg (by simp), if_pos m, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ O, Nat.div_eq_of_lt v, zero_add, Nat.mod_add_div, add_assoc, add_comm _ p,
    Nat.add_mod_right, Nat.mod_eq_of_lt (a := y / 256) (by omega), Nat.mod_add_div]; rfl
theorem reads_of (c : w.s.zk → dE l3 0 = co z (coA w 0 + w.s.k0)) {kl o v} (t : w.TbU kl Ut o v) (q : OutU H e l3 w o) :
    ∃ T, Reads V f C z ((List.range' 0 (w.ls.length + 1)).map δ) 0 T ∧ (fun c => if c < 256 * p then (T.getD c 0).toBitVec else 0) = v := by
  obtain ⟨e1, e2, e3⟩ := q; obtain ⟨F, t⟩ := t; have r := h.1.1.2.1.1; have pk : w.pU.pK = ptE := funext pt_eq; have R0 : (lv w 0).R = w.s.k0 := r
  have D0 : ∀ c, ∀ j < 2 ^ w.s.k0, Dk w 0 e c j = TowerProofs.trunc w.s.R (w.s.un e c) j := fun c j l => by rw [Dk, if_neg (by simp), if_pos l]; rfl
  have Fm : ∀ c, mle (Rn w.s.k0 (dE (H.rr 0))) (fun j => if 0 = 0 then Dk w 0 e c j else t3 (Dk w 0 e c) (3 * j)) = mle (Rn w.s.k0 (dE (H.rr 0))) (TowerProofs.trunc w.s.R (w.s.un e c)) := fun c => mle_cg fun j l => D0 c j (by simpa using l)
  rw [e2, e3] at t; split_ifs at t with y
  · have zk := ((if_pos y).mp h.1.1.2.2).1; obtain ⟨⟨G, mu, ⟨c0, -⟩, c1, c2⟩, wv⟩ := t
    have d : ∀ c, TowerProofs.trunc w.s.R (w.s.un e c) = w.d0 c := fun c => congrArg _ (funext fun a => by simp [Shp.un, ns0 h zk])
    refine top_reads h k cd ps n hd rr g c (F0 := 0) mu c1 (fun q => mem_filter.trans ((and_iff_right (mem_univ _)).trans (exists_congr fun c => by rw [Fo, Fm, d, if_neg (by simp [zk]), add_zero, pk]; rfl))) (fun _ _ l => c0 _ _ (.inr l)) (r ▸ wv) fun q m c a => ⟨fun j l => ?_, by simp [zk]⟩
    obtain ⟨_, a', c3⟩ := (mem_filter.1 (c2 m)).2; cases a'.symm.trans (congrArg _ a); rw [D0 c j l, d, ← pk]; exact c3 j (by rwa [← r] at l)
  have hh : Ut.headD (fun _ => none) = Ut.getD 0 fun _ => none := by cases Ut <;> rfl
  simp only [NarrowIop.DecU, NarrowIop.Cd, show ∀ mb, (w.bU mb).kd = w.l0.k by simp [NarrowIop.kd, Pn.k], show ∀ mb, (w.bU mb).pt = ptE from fun _ => funext pt_eq, hh, e1] at t; obtain ⟨⟨⟨c0, -⟩, G, mu, c1, c2⟩, wv⟩ := t
  have d : ∀ c, w.s.dc e c 0 = if w.s.zk then t3 (Dk w 0 e c) (2 ^ w.s.k0) else 0 := fun c => by
    have := h.2.1.2.1; simp (disch := omega) only [Shp.dc, if_true, t3, Dk, if_neg, sum_range_succ, sum_range_zero, Nat.add_sub_cancel_left, Nat.sub_self]; split <;> ring
  refine top_reads h k cd ps n hd rr g c (F := fun j => F (j + 1)) (F0 := F 0) mu c1 (fun q => mem_filter.trans ((and_iff_right (mem_univ _)).trans (exists_congr fun c => ?_))) (fun _ _ l => c0 _ _ (.inr l)) wv fun q m c a => ?_
  · rw [Fo, Fm, pk, R0, NarrowIop.col]; simp only [true_and, d, mul_ite, mul_zero]; rfl
  obtain ⟨_, a', c3⟩ := (mem_filter.1 (c2 m)).2; cases a'.symm.trans (congrArg _ a)
  exact ⟨fun j l => (c3 _ (by omega)).trans (D0 c j l).symm, fun z => (c3 0 (Nat.succ_pos _)).trans ((d c).trans (if_pos z))⟩
end ReadStatement
