import RecursiveVerifier.HashLayerRounds
/-! Over any hash layer: the text of the verifier, with true claims, is an accepted run of NarrowIop.V. -/
set_option linter.unusedSectionVars false
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs (IOP IP mle trunc)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE σ xw)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {H : Hl} {Ω : H.Ok ρ B} {S : Shp} {dm : ℕ} (h : Fit S) (lv : Ω.Lv 0 S.d0 S.t0 (sp S dm).w0 ∧ Ω.Lv 1 S.d1 S.t1 (3 * 2 ^ S.kk))
include h lv
theorem wp_opening (mb) {m t c z} (i : Ω.Inv t) (rt : Ω.Rt z (D4 ρ (q4 m 0))) : Wp ρ B (opening H (sp S dm) m t c) fun o => Ω.Inv o.2 ∧ ∃ d : Od S, OpOk ρ S o.1 d ∧ ∀ A l, ∃ l', (S.zk → l' = padv ρ o.1.P l) ∧
    (Last ρ S o.1 d (tabB ρ S mb o.1 d A l') → Ω.Kp o.2 t [z] ((S.builtIop mb).opn (S.dc (((vk ρ m).drop 4).take (sp S dm).nk)) (fun i a => A ((S.builtIop mb).ix i a)) (ev ρ c) l) ()) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ := id h
  unfold opening
  generalize he : ((vk ρ m).drop 4).take (sp S dm).nk = em
  wp wp_sr _ _ _ _ i with rr, ⟨r1, r2, r3, r4⟩
  wp wp_eqT _ (show 0 < S.R by omega) with c0, ⟨lc, hc0⟩
  wp wp_zr r1 _ with q, ⟨q1, q2⟩
  generalize hl : (if (sp S dm).zk then (H.ch q.2) else O) = l3
  replace hl : (if S.zk then (H.ch q.2) else O) = l3 := hl
  dsimp only [sp] at r2 r3 lc hc0 ⊢
  rw [r2, f1, Nat.min_eq_left (show S.R ≤ 2 ^ 6 from f3)] at lc
  wp wp_mz .. with c1, h1
  wp wp_mz .. with c2, h2
  wp wp_mr (Q := fun i y => ev ρ y = ∑ a ∈ Finset.range S.R, TowerProofs.eqT (vs ρ rr.1) a * ek (em.getD (a + i) 0) + ∑ j ∈ Finset.range 3, ev ρ l3 * yF ^ j * ek (em.getD (S.R + j + i) 0)) _ (fun i l => (wp_dot0 _).mono fun y p => by
    have zk : S.zk = true := by by_contra z; have := f14 (by simpa using z); omega
    have v : ∀ a < S.R + 3, fn ρ ((m.drop (4 + i)).map k) a = ek (em.getD (a + i) 0) := fun a u => by
      rw [map_drop, fn_drop, fn_mapk, fk, v_gk, ← he]; simp only [getD, getElem?_take, getElem?_drop, Sp.nk, sp, zk, if_true]; rw [if_pos (by omega), show 4 + (a + i) = 4 + i + a by omega]
    rw [p, dv_zip _ _ (n := S.R + 3) (by simp [lc]), Finset.sum_range_add]
    refine congrArg₂ _ (Finset.sum_congr rfl fun a u => ?_) (Finset.sum_congr rfl fun a u => ?_) <;> have u := Finset.mem_range.1 u <;> rw [v _ (by omega), fn_app, lc]
    · rw [if_pos u, hc0, trunc, if_pos u]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left, show fn ρ [l3, l3.y, l3.y.y] a = ev ρ l3 * yF ^ a by interval_cases a <;> simp [fn, g] <;> ring]) with us, ⟨u1, u2⟩
  wp wp_rc q1 _ with rt1, ⟨-, t1, z1, t2, t3⟩
  wp Ω.sq t1.2 _ true with sd, hsd
  wp wp_rd t1.1 _ _ with gg, hg
  wp Ω.opn lv.1 (Ω.inv hg.2).2
    (Q := fun X c y => ev ρ y.1 = mle (vs ρ rr.1) (fun a => S.dc em c (a + 1)) + ev ρ l3 * S.dc em c 0 ∧ (vk ρ y.2).map ek = R (8 - S.k0 + S.nb) (σ^[·] (ptE X))) rt (fun c p X lc' hp => (wp_dz _).bind fun y hy => .pure ⟨by
      have d0 : S.dc em (vk ρ c) 0 = ∑ i ∈ Finset.range 3, yF ^ i * S.un em (vk ρ c) (S.R + i) := by
        rw [Shp.dc, if_pos rfl]; split; rfl
        have := f14 (Bool.eq_false_iff.2 ‹_›); simp only [Sp.w0, *, if_false, Bool.false_eq_true] at lc'
        exact (Finset.sum_eq_zero fun i _ => by rw [Shp.un, this, getD_eq_default _ _ (by simp [vk]; omega)]; simp [TowerProofs.HiddenFolds.ek_0]).symm
      have := col_eq (vs ρ rr.1) (R := S.R) (by simpa [vs, r2, f1] using f3) S.ns (ev ρ l3) yF (fun i => ek (em.getD i 0)) fun i => ek ((vk ρ c).getD i 0)
      rw [d0, show (fun a => S.dc em (vk ρ c) (a + 1)) = trunc S.R (S.un em (vk ρ c)) from rfl]; unfold Shp.un; rw [this, hy, zip_append (by simp [u1, lc]), dv_app, dv_zip _ _ (n := S.ns + S.R) (by simp), Finset.sum_range_add]
      refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun a u => ?_) (Finset.sum_congr rfl fun a u => ?_)) (by rw [zip_cons_cons, dv_cons, ev_def (el _ _)]; simp [el, v_gk, Finset.sum_range_succ, Nat.add_assoc]; left; ring) <;> have u := Finset.mem_range.1 u <;>
        rw [fn_R, trunc, if_pos (by omega), fn_app, u1, ev_k, v_gk]
      · rw [if_pos u, ← u2 Z a u]; rfl
      · rw [if_neg (by omega), Nat.add_sub_cancel_left, hc0, trunc, if_pos u], hp⟩) with A, ⟨Xf, X, cs, a1, a2, a3, a4⟩
  wp wp_pows _ f10 with g0, ⟨lg0, hg0⟩
  wp wp_dot .. with c3, h3
  wp wp_sr _ _ _ _ (Ω.inv hg.2).1 with ra1, ⟨s1, s2, -, s4⟩
  wp wp_eqT _ (Nat.two_pow_pos _) with e1, ⟨le1, he1⟩
  wp wp_sr _ _ _ _ s1 with rb, ⟨b1, b2, -, b4⟩
  wp wp_rd b1 _ _ with hh, hh1
  wp wp_any _ with iv, -
  wp wp_is .. with -, hiv
  wp wp_iter (F := σ) (fun _ => wp_mad ..) .. with ze, hze
  wp wp_rd (Ω.inv hh1.2).1 _ _ with gt, hgt
  wp wp_need _ with -, nd
  replace nd : 2 ≤ S.mq ∧ S.H + 2 ≤ 2 ^ S.mq := of_decide_eq_true nd
  rw [show S.mq - 1 + 1 = S.mq by omega] at hze
  wp wp_tens (fun _ => True) (fun a b _ _ => (wp_mul a b).mono fun _ e => ⟨trivial, e⟩) (fun _ _ => trivial) hze with tb, htb
  wp htb _ with ta, hta
  wp htb _ with tc, htc
  wp wp_prod _ with pu, hpu
  wp wp_is .. with -, hck
  wp wp_mp (Q := fun y q => ev ρ q * (1 + ev ρ y) = 1) _ (fun y _ => (wp_div ..).mono fun q p => by simpa [add_comm] using p) with io, hio
  have uv := uv_eq (io := vs ρ io) (rb := vs ρ rb.1) (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 hio.flip))
  have gd : good (ev ρ (H.ch hh.2)) := good_of fun z => by simp [show (H.ch hh.2).c.v ρ = 0#64 from z, TowerProofs.HiddenFolds.ek_0] at hiv
  have dr : (vs ρ ra1.1 ++ vs ρ rb.1).drop S.kk = vs ρ rb.1 := drop_left' (by simp [vs, s2])
  wp Ω.opn lv.2 (Ω.inv hgt.2).2
    (Q := fun X c y => ev ρ y.1 = yF * oF (S.pn.es (vs ρ ra1.1 ++ vs ρ rb.1) (ev ρ (H.ch hh.2)) (ptK X) c) ∧ vk ρ y.2.1 = c ∧ c.length = 3 * 2 ^ S.kk ∧ (vk ρ y.2.2).map ek = R (S.mm + S.mq) (σ^[·] (ptE X))) t2 (fun c p X lc' hp =>
      (wp_dot0 _).bind fun v hv => (wp_prod _).bind fun u hu => (wp_any _).bind fun y _ => (wp_is ..).bind fun _ hy => (wp_mulk ..).bind fun y1 k1 => (wp_mulk ..).bind fun y2 k2 => .pure ⟨by
        have pp : ∀ i < S.mm + S.mq, ek ((gk p i).v ρ) = σ^[i] (ptE X) := fun i l => by rw [v_gk, ← getD_map (f := ek), hp, get_R, if_pos l]
        have li : io.length = S.mm := hio.length_eq.symm.trans b2
        have lp : p.length = S.mm + S.mq := by simpa [vk] using congrArg length hp
        rw [S.pn.es_eq (crd_eq gd) (e0 := iK (y.a.v ρ)) (e1 := iK (y.b.v ρ)) (e2 := iK (y.c.v ρ)), map_add, map_mul, map_add, map_mul, σ_map, show oF (ptK X) = _ from pt_eq X, show S.pn.mm = S.mm from rfl, ← pp _ (by omega)]
        · simp only [ev_def ⟨_, _, _⟩, v_xr, v_cs, TowerProofs.HiddenFolds.ek_xor, show ek 0 = 0 from TowerProofs.HiddenFolds.ek_0] at k2 ⊢; rw [k2, k1]; unfold ek; ring
        · rw [dr, take_left' (by simp [vs, s2]), uv.2, pt_eq, kp_eq, io_eq, io_eq, io_eq, ← ev_k y.a, ← hy]
          simp only [dv_cons, dv_nil, ev_add, ev_k, hu, hv, show ev ρ (g ze 1) = _ from congrFun (fn_of hze).2 1, trunc, if_pos (show 1 < S.mq by omega)]
          rw [dv_zip _ _ (n := 2 ^ S.kk) (by simp [els]), TowerProofs.mle_eq, TowerProofs.ip, vs_eq (zipWith ..), prod_R]; simp only [vs, length_map, length_zipWith, s2, li, lp, Nat.min_eq_left (Nat.le_add_right ..)]
          rw [Finset.prod_congr rfl (g := fun i => fn ρ (zipWith (· + k ·) io p) i) fun i l => by
              have l := Finset.mem_range.1 l; rw [← pp _ (by omega)]; simp [fn, g, gk, li, lp, l, show i < S.mm + S.mq by omega]; exact add_comm _ _,
            Finset.sum_congr rfl (g := fun i => fn ρ e1 i * fn ρ (els c (2 ^ S.kk)) i) fun i l => by
              rw [he1, fn_els, trunc, trunc, if_pos (Finset.mem_range.1 l), if_pos (Finset.mem_range.1 l)]; refine congrArg (_ * ·) ?_; simp only [Pn.row, Finset.sum_range_succ, Finset.sum_range_zero, dE, dF, iF, io_eq]; unfold ek; ring_nf]
          simp only [Function.iterate_one, σ]; linear_combination (-ek (y.c.v ρ) * ev ρ (H.ch hh.2)) * TowerField.f2, rfl, (length_map _).trans lc', hp⟩) with D, ⟨Yf, X1, cs1, d1, d2, d3, d4⟩
  wp wp_pows _ f11 with gp1, ⟨lg1, hg1⟩
  wp wp_dot .. with c4, h4
  wp wp_sr _ _ _ _ (Ω.inv hgt.2).1 with ri, ⟨i1, i2, -, i4⟩
  wp wp_sr _ _ _ _ i1 with ra, ⟨j1, j2, -, j4⟩
  refine .pure ⟨j1, ⟨fun j => (iK ((gk sd (2 * j)).v ρ), iK ((gk sd (2 * j + 1)).v ρ)), vk ρ gg.1, vk ρ gt.1, vk ρ hh.1, ev ρ A.2, ev ρ D.2, X, X1, cs1⟩,
    ⟨r2, hc0, by simp [s2, b2], i2, j2, fn_els .., ⟨by simp [lg0], fun j l => (fn_tail ..).trans (hg0 _ l)⟩, ⟨by simp [lg1], fun j l => (fn_tail ..).trans (hg1 _ l)⟩, fun _ => ⟨rfl, rfl⟩, fk_take .., fk_take ..,
      ⟨a3, fun y j l => (a4 y j l).2⟩, ⟨d3, fun y j l => (d4 y j l).2⟩, r3⟩, fun Aw l => ?_⟩
  obtain ⟨l', p1, w1⟩ := r4 _ l rfl
  refine ⟨l', p1, fun L => ?_⟩
  have w2 : Fw Ω rr.2.2.2 ((S.builtIop mb).z3 (ev ρ rr.2.1)) (ev ρ l3, ev ρ c2) q.2 := by
    unfold NarrowIop.z3; dsimp only; rw [h2, h1]; split
    · rw [if_pos ‹_›] at q2 hl; subst hl; exact .msg q2 (fun _ => co_ch) (.ret (Prod.ext rfl (by simp only [el0, el3]; ring)))
    · rw [if_neg ‹_›] at q2 hl; subst q2 hl; exact .ret (by simp [show ∀ i, el [] i = Z from fun _ => rfl])
  have t4 := fun β k κ a b => (t3 Unit _ 0 (seed (S.r + 1)) (fun j => (iK ((gk sd (2 * j)).v ρ), iK ((gk sd (2 * j + 1)).v ρ))) β (fun _ => k) (fun _ => κ) ra.2.2.2 [z] () a b).2
  unfold NarrowIop.opn
  refine Fw.two (q := fun o => (S.builtIop mb).z3 o.2.1) Prod.mk w1 w2 _ _ _ _ _ ?_
  refine t4 _ _ _ (fun c y => ?_) ?_
  swap; refine ask hg a1 (f' := .ret) rfl ?_; refine reads rfl _ _ (cs ·) _ (fun j => (a2 j).1 ▸ (a2 j).2) ?_; swap
  · have := hsd c y; simp only [if_true] at this
    exact congrArg some (funext fun j => by have j2 := j.2; rw [this _ (by omega), this _ (by omega)])
  obtain ⟨_, -, w3⟩ := s4 _ [] (h3.trans (congrArg _ (dv_pow (Z, []) a3 hg0 fun j l => (a4 _ j l).1))).symm
  obtain ⟨_, -, w4⟩ := b4 _ _ rfl
  obtain ⟨_, -, w5⟩ := i4 _ [] (h4.trans (congrArg _ (dv_pow (Z, [], []) d3 hg1 fun j l => (d4 _ j l).1))).symm
  obtain ⟨_, -, w6⟩ := j4 _ [] rfl
  simp only [← fun j => (d2 j).1] at w5
  unfold Pn.gad; dsimp only; rw [bind_then, sr_add]
  refine Fw.two (q := fun o => RecursiveVerifier.sr dE ch S.mm o.2.1 o.2.2) (fun o p => (o.1 ++ p.1, p.2)) w3 w4 _ _ _ _ _ ?_
  dsimp only; rw [dr, IP.check, if_pos uv.1]
  refine ask hh1 (fun _ => co_ch) rfl ?_
  rw [IP.check, if_pos gd]
  refine ask hgt d1 (f' := .ret) (congrArg (IP.andThen · _) (if_pos (by
    simp only [dv_cons, dv_nil, add_zero, hta, htc, hpu, fn_R, fn_els, mul_comm (xw _ _), sum_trunc nd.2, sum_trunc (show S.H ≤ 2 ^ S.mq by omega), ev_k, v_gk, vs, map_map, Function.comp_def, ev_add, ev_O, add_comm _ (1 : FF)] at hck ⊢
    exact hck))) ?_
  refine reads rfl _ _ (cs1 ·) _ (fun j => (d2 j).1 ▸ (d2 j).2) ?_
  refine Fw.two (q := fun o => RecursiveVerifier.sr dE ch S.mq o.2.1 []) (fun i a => (i.1, a)) w5 w6 _ _ _ _ _ ?_
  rw [if_pos]; exact Ω.ret j1
  unfold Last tabB at L
  simp only [← fun j => (d2 j).1, ← fun j => (a2 j).1, ← pt_eq, vs, map_append] at L ⊢
  exact L
theorem wp_ver (mb) (ky) (xs : List Tm) : Wp ρ B (ver H (sp S dm) ky xs) fun y => FoOk ρ S mb y.1 ∧ y.2.1.length = S.nb + 8 ∧ (Ω.Inv y.2.2.2 ∧ ev ρ y.1.mu = ev ρ y.1.t.ch ^ 2 ^ (S.nb + 2)) ∧ ∃ t m, Ω.Ini ky t ∧
    ∀ Mg, V1 ρ S mb y.1 → V2 ρ S mb (Mg (vk ρ xs)) y.1 y.2.1 y.2.2.1 → Ω.Kp y.2.2.2 t [] ((S.builtIop mb).V Mg) (vk ρ xs, m) := by
  unfold ver
  wp wp_need _ with -, l8
  wp Ω.start _ with t0, ⟨i0, i1⟩
  wp Ω.ab i0 _ _ with t, t1
  wp wp_rc (Ω.inv t1).1 _ with m, ⟨-, m1, z, m2, m3⟩
  wp wp_front mb xs m1.1 with f, ⟨⟨f1, -, f0⟩, f2, f3⟩
  wp wp_opening h lv mb f1 m2 with p, ⟨p0, d, p1, p2⟩
  wp wp_any _ with v2, -
  wp Wp.all fun Mg => wp_weight (Mg := Mg) h f2 p1 rfl rfl with a, ha
  wp wp_closing h p1 rfl with -, hc
  refine .pure ⟨f2, ?_, ⟨p0, f0⟩, t0, ((vk ρ m.1).drop 4).take (sp S dm).nk, i1, fun Mg v1 v2 => Ω.coin t1 (.send .coin) (fun _ _ => rfl) ?_⟩
  · obtain ⟨k1, -, -, k2, k3, k4, -⟩ := h; simp [sp, p1.r1, p1.ra, p1.rr, k1]; omega
  obtain ⟨l, l1, w1⟩ := f3 (Mg (vk ρ xs)) v1; obtain ⟨l', l2, y⟩ := p2 (tabA ρ S mb (Mg (vk ρ xs)) f.1) l
  have y := y (hc _ (ha _ v2 _ fun z => by rw [l2 z, l1 z, padv_app]))
  rw [take_of_length_le (l := vk ρ xs) (by simpa [vk] using (of_decide_eq_true l8).le)]
  have := (m3 _ _ _ ch _ _ (fun _ => frontK (frM S mb (Mg (vk ρ xs))) (fk ρ xs)) (fun e o => ((S.builtIop mb).opn (S.dc e) (fun i a => o.1 ((S.builtIop mb).ix i a)) o.2.1 o.2.2).bind fun _ => .ret (vk ρ xs, e))
    _ [] _ (fun _ => co_ch) (w1 _ _ _ _ _ (Ω.map (fun _ => _) y))).1
  rw [show fk ρ xs = fun j => ek ((vk ρ xs).getD j 0) from funext fun j => congrArg ek (v_gk ..)] at this
  exact this
#print axioms wp_ver
end RecursiveVerifier.NodeText.WideChildren
