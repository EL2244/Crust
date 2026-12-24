import Region.CallFreeParts
import Region.DegreeTwoRounds
import Region.TwoTableFold
/-! Over any hash layer: the region child's front is Fx.frontR, its weight the table that frontR returns. -/
set_option maxRecDepth 8000
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs (IP mle trunc eqT)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek)
attribute [local irreducible] Wp mad dot ltS
variable (ρ : Env) (S : Shp) (mb : ℕ → ℕ → ℕ → Bool) (Mg : ℕ → ℕ → ℕ → FF) (q : Rq) (M2 : ℕ → ℕ → ℕ → ℕ → ℕ → FF) (f : Fq)
@[reducible] noncomputable def fxq : Fx FF Cell := ⟨frM S mb Mg, q.s, q.b0, q.b1, M2⟩
structure FqOk : Prop where
  len : f.xz.length = S.nb + 8 ∧ f.rl.length = 8 ∧ f.rs.length = S.nb
  a8 : ev ρ f.a8 = ev ρ f.al ^ 8
  s6 : ev ρ f.s6 = (S.fr mb).s6 (ev ρ f.z) ∧ ev ρ f.s6 ≠ 0
  cf : f.cf.length = 32 ∧ ∀ j < 32, fn ρ f.cf j = (S.fr mb).cf (ev ρ f.mu) (ev ρ f.al) (vs ρ f.xz) j
  sel : vs ρ f.sel = [ev ρ f.al, ev ρ f.al ^ 2, 1]
  mu : ev ρ f.mu = ev ρ f.p ^ 2 ^ (S.nb + 2)
noncomputable def tabQ (y : ℕ) : FF := ev ρ f.s0 * (frM S mb Mg).Ag (ev ρ f.mu) (ev ρ f.al) (vs ρ f.xz) y + ∑ j ∈ Finset.range 64, ((if j < 32 then ev ρ f.g0 else ev ρ f.g1) * eqT (vs ρ (f.rl ++ f.rs)) y) ^ 2 ^ j
/-- v1, v3 are true -/
def Vq : Prop := let P := fxq S mb Mg q M2; ev ρ f.v1 = ∑ b ∈ Finset.range 64, mle (vs ρ f.rl) (fun j => (S.fr mb).M (ev ρ f.z) (ev ρ f.al) (vs ρ f.xz) (j + 256 * b)) * fn ρ f.s b ∧
  ev ρ f.v3 = P.V3 (ev ρ f.z) (ev ρ f.al) (vs ρ f.xz) (vs ρ f.rl) (vs ρ f.rs) (fn ρ f.s)
/-- frontR after its first coin -/
noncomputable def frontQ (P : Fx FF Cell) (x : ℕ → FF) (p : FF) : IP (List K) Cell ((ℕ → FF) × FF × List FF) := P.skip dE x p
variable {ρ S mb Mg q M2 f} {B : ℕ → Cu → Prop} {H : Hl} {Ω : H.Ok ρ B} {t : H.Ts}
attribute [local irreducible] ev in
theorem wp_claim {v1 x rs h} (l : length x = length rs) (s : q.s ≤ length rs) (b : q.b0 < 2 ^ q.s ∧ q.b1 < 2 ^ q.s) : Wp ρ B (claim q v1 x rs h) fun o => let X := (vs ρ x).take q.s; let r := (vs ρ rs).take q.s
    ev ρ o.1 = (ev ρ v1 * (ltS X r (2 ^ q.s) + ltS X r q.b0 + ltS X r q.b1) + ev ρ o.2) * mle ((vs ρ rs).drop q.s) (eqT ((vs ρ x).drop q.s)) := by
  unfold claim; wp wp_any _ with v3, -; wp wp_blks (ev ρ v3) _ [] [] _ rfl (by simp [Bk, ltS, eqT, Nat.mod_one]) with y, ⟨y1, y2, y3, y4⟩; wp wp_mad .. with u, hu
  wp wp_prod _ with e, he; wp wp_mul .. with w, hw
  have l1 : (x.take q.s).length = q.s := length_take_of_le (by omega)
  have l2 : (rs.take q.s).length = q.s := length_take_of_le s
  simp only [nil_append, map_fst_zip (l1.trans l2.symm).le, map_snd_zip (l1.trans l2.symm).ge, len_vs, l1, Nat.mod_eq_of_lt b.1, Nat.mod_eq_of_lt b.2] at y1 y2 y3 y4
  rw [drop_of_length_le (by rw [len_vs, l1]), drop_of_length_le (by rw [len_vs, l2])] at y1
  refine .pure ?_; dsimp only
  rw [hw, hu, he, eqPad_prod (by simp [l]), ev_add, ev_add, y1, y2, y3, y4, vs_take, vs_take, vs_drop, vs_drop]; simp [eqT]
local notation "FW" => Fw Ω
attribute [local irreducible] dual dwK frK ek be iF claim ea Fx.Mh Fx.V3 in
set_option maxHeartbeats 1600000 in
theorem wp_frontR (mb) (xs) (z : (4 ≤ S.nb ∧ q.s ≤ S.nb) ∧ q.b0 ≤ q.b1 ∧ q.b1 < 2 ^ q.s) (i : Ω.Inv t) : Wp ρ B (frontR H q S.nb xs t) fun f => Ω.Inv f.2 ∧ FqOk ρ S mb f.1 ∧
    ∀ Mg M2, Vq ρ S mb Mg q M2 f.1 → FW t (frontQ (fxq S mb Mg q M2) (fk ρ xs) (ev ρ (H.ch t))) (tabQ ρ S mb Mg f.1, ev ρ f.1.c, []) f.2 := by
  unfold frontR
  wp wp_sqs .. with ps, ⟨p1, p2⟩; wp wp_pows _ two_pos with mu, ⟨-, hmu⟩
  wp wp_rd i _ _ with m, hm; wp wp_sqs .. with zp, ⟨-, hz⟩; wp wp_div .. with q0, h0; wp wp_horner .. with c0, h1; wp wp_mul .. with c1, h2
  wp wp_e2 _ _ _ (Ω.inv hm.2).1 with xx, ⟨x1, x2, x3⟩
  wp wp_rd x1 _ _ with v, hv; wp wp_pows _ (by decide) with ap, ⟨-, ha⟩
  wp wp_dot .. with c4, h6; wp wp_mad .. with u1, h7; wp wp_dot .. with c5, h8; wp wp_mad .. with u2, h9; wp wp_dot .. with c6, h10
  wp wp_fold .. with u3, h11; wp wp_mad .. with c7, h12; wp wp_eqT _ (by norm_num) with e, ⟨-, he⟩; wp wp_mul .. with dc, hdc
  wp wp_mr (Q := fun i y => ev ρ y.1 = ek (dwK i) * (fn ρ ap 6 * fn ρ e i) ∧ ev ρ y.2 = fn ρ ap 7 * fn ρ e i) 8 (fun i _ => (wp_mul ..).bind fun a p => (wp_mul ..).bind fun b q => .pure ⟨by rw [ev_sc, p]; rfl, q⟩) with dd, ⟨d1, d2⟩
  wp wp_sr _ _ _ _ (Ω.inv hv.2).1 with r, ⟨r1, r2, -, r4⟩; wp wp_prod .. with s0, hs
  wp wp_rd r1 _ _ with sm, hsm; wp wp_s1 (Ω.inv hsm.2).2 with u, hu; wp wp_any _ with v1, -
  have a1 : ev ρ (g ap 1) = ev ρ (H.ch v.2) := (ha 1 (by omega)).trans (pow_one _)
  replace ha : ∀ i ≤ 8, ev ρ (g ap i) = ev ρ (g ap 1) ^ i := a1 ▸ ha
  have lx : xx.1.length = S.nb + 8 := by have := congrArg length p1; rw [len_vs, TowerProofs.OracleLayers.kr_len] at this; rw [x2, length_append, len_R, this]; omega
  have ls : (r.1.take S.nb).length = S.nb := by simp [r2]
  have lw : (r.1.drop S.nb).length = 8 := by simp [r2]
  wp wp_claim (by rw [length_drop, lx, ls]; rfl) (by rw [ls]; omega) (by omega) with o, o3
  wp wp_flv (fun a j => ev ρ (el u (4 * (j / 32))) * (∑ b ∈ Finset.range 64, ek ((dual.getD j #[]).getD b 0) * fn ρ (els sm.1 64) b) + a * a) (fun a j => (wp_dot0 _).mono fun y e => by
    rw [e, dv_cons, dv_cons, dv_nil, add_zero, ev_def ⟨lin _ _, _, _⟩]; simp only [ek_lin, fn, ev_def (g _ _), mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, show ek 0 = 0 from TowerProofs.HiddenFolds.ek_0, zero_add]) _ _ with a, h14
  rw [foldl_reverse, ev_Z, ← ring_eq _ _ be _ fun _ a _ b => dual_eq a b] at h14
  have s6 : ev ρ (g zp 6 + g zp 4 + (g zp 2 + (H.ch m.2))) = (S.fr mb).s6 (ev ρ (H.ch m.2)) := by rw [Fr.s6, s6_eq, ← hz 6 le_rfl, ← hz 4 (by omega), ← hz 2 (by omega)]; simp only [ev_add]; rfl
  have hμ : ev ρ (g mu 1) = ev ρ (H.ch t) ^ 2 ^ (S.nb + 2) := (hmu 1 one_le_two).trans ((pow_one _).trans (p2 _ le_rfl))
  have m2 : ev ρ (g mu 2) = ev ρ (g mu 1) ^ 2 := (hmu 2 le_rfl).trans (by rw [show ev ρ (g mu 1) = _ from hmu 1 one_le_two, pow_one])
  generalize hx : xx.1 = xz at *
  have e8 : ∀ i < 8, fn ρ e i = TowerProofs.eqT (((vs ρ xz).drop 3).take 3) i := fun i l => by rw [he, trunc, if_pos l, vs, vs, map_take, map_drop]
  refine .pure ⟨(Ω.inv hsm.2).1, ⟨⟨lx, lw, ls⟩, ha 8 (by omega), ⟨s6, fun z => by rw [z] at h0; simp at h0⟩, ⟨by simp [ZS, d1], fun j l => ?_⟩, by simp [vs, ha 2], hμ⟩, fun Mg M2 ⟨v1, v3⟩ => ?_⟩
  · simp only [fn_app, length_append, length_cons, length_nil, ZS, length_replicate, length_map, d1, Fr.cf]
    have f : ∀ (h : E × E → E) i, h (Z, Z) = Z → fn ρ (dd.map h) i = ev ρ (h (dd.getD i (Z, Z))) := fun h i z => by rw [fn, g, ← z, getD_map, z]
    by_cases j16 : j < 16
    · interval_cases j <;> simp [fn, g, ← ha, m2, hdc, show ev ρ (e[0]?.getD Z) = _ from e8 0 (by omega), dw_eq, mul_comm]
      exacts [ha 3 (by omega), ha 4 (by omega), ha 5 (by omega), .inl (.inl m2)]
    by_cases j24 : j < 24
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg j16, if_pos j24, f _ _ rfl, (d2 _ _ (by omega)).1, dw_eq (by omega), e8 _ (by omega), ← ha 6 (by omega), mul_comm]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg j16, if_neg j24, f _ _ rfl, (d2 _ _ (by omega)).2, e8 _ (by omega), ← ha 7 (by omega)]; rfl
  obtain ⟨L2, -, w2⟩ := r4 _ [] rfl
  unfold frontQ Fx.skip; dsimp only; rw [← hμ]
  refine .msg hm (fun _ => co_ch) (.bind (u := xx.2.2.2) (b := (vs ρ xz, ev ρ xx.2.1)) ?_ ?_)
  · rw [vs_app, r6_eq, p1] at x3; convert x3 using 2
    rw [h2, h1, s6, Finset.sum_mul, els, len_R, ← els, fn_els]; exact Finset.sum_congr rfl fun j l => by rw [trunc, if_pos (Finset.mem_range.1 l)]; exact mul_right_comm ..
  dsimp only
  refine .msg hv (fun _ => co_ch) (.bind (b := (vs ρ r.1, ev ρ r.2.1, L2)) ?_ (.msg hsm (y := (ev ρ (el u 0), ev ρ (el u 4))) (fun c y => ?_) (.ret ?_)))
  · convert w2 using 2
    simp only [h12, h11, h10, h9, h8, h7, h6, dv_cons, dv_nil, ev_add, ev_el, fn_mapk, m2, Finset.sum_range_succ, Finset.sum_range_zero, Fr.ex, getD_cons_succ, getD_cons_zero, vs_take, ← a1, Nat.reduceAdd]
    simp only [ha 2, ha 3, ha 4, ha 6, ha 7, ha 8, Nat.reduceLeDiff, le_refl]; ring
  · have := hu c y
    simp only [RecursiveVerifier.c2, RecursiveVerifier.el, ev, el, this, Nat.reduceAdd, Nat.reduceLT]
  · have t : ∀ f : ℕ → FF → FF, ∑ b ∈ Finset.range 64, f b (fn ρ (els sm.1 64) b) = ∑ b ∈ Finset.range 64, f b (dE (vk ρ sm.1) b) := fun f => Finset.sum_congr rfl fun b l => by rw [fn_els, trunc, if_pos (Finset.mem_range.1 l)]
    dsimp only at v1 v3 ⊢; rw [← vs_drop, ← vs_take, ← a1]
    refine Prod.ext (by unfold tabQ; dsimp only; rw [hs, vs_app (drop _ _), prod_append, mul_comm (List.prod _), ← prod_append, ← vs_app (take _ _), take_append_drop]) (Prod.ext ?_ (by dsimp only))
    dsimp only; rw [ev_add, ev_add, h14, o3, v1, v3, ← t fun b y => _ * y, Fx.Mh_end _ (by rw [len_vs, lw]) (by simp only [len_vs, lx, ls]; omega), vs_drop xz, drop_drop]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j l => ?_)
    have := Finset.mem_range.1 l
    rw [t fun b y => be b * y ^ 2 ^ j]; split
    · rw [show j / 32 = 0 by omega]
    · rw [show j / 32 = 1 by omega]
#print axioms wp_frontR
end RecursiveVerifier.NodeText.WideChildren
