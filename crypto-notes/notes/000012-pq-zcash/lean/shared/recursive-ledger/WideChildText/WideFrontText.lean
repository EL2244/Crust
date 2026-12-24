import WideChildText.WideClosedWeights
import WideChildText.WideVerifierText
import RecursiveVerifier.HashLayerRounds
/-! The text follows the wide front. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs (IOP IP mle trunc cub)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE σ xw)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {H : Hl} {Ω : H.Ok ρ B} {t : H.Ts}
local notation "FW" => Fw Ω
theorem wp_cr : ∀ n t c, Ω.Inv t → Wp ρ B (cr H n t c) fun o => Ω.Inv o.2.2 ∧ o.1.length = n ∧ ∀ C rs, C = ev ρ c → FW t (IP.rounds ch 9 (fun _ v m r => cub v (dE m) r) n rs C) (rs ++ vs ρ o.1, ev ρ o.2.1) o.2.2
  | 0, _, _, i => .pure ⟨i, rfl, fun _ _ e => .ret (by simp [e])⟩
  | n + 1, t, c, i => by
    rw [cr]
    wp wp_rd i _ _ with m, hm; wp wp_mad .. with u, hu; wp wp_mad .. with v, hv; wp wp_mad .. with c', hc; wp wp_cr n _ _ (Ω.inv hm.2).1 with o, ⟨o1, o2, o3⟩
    refine .pure ⟨o1, congrArg (· + 1) o2, fun C rs e => .msg hm (fun _ => co_ch) ?_⟩
    rw [vs_cons, append_cons rs _ (vs ρ o.1)]; exact o3 (cub C (dE (vk ρ m.1)) (ev ρ (H.ch m.2))) _ (by simp only [hc, hv, hu, e, ev_add, el0, el3, ev_el _ 2, cub]; ring)
theorem wp_coreW (n) (i : Ω.Inv t) : Wp ρ B (coreW H n t) fun r => Ω.Inv r.2.2.2.2.2 ∧ r.2.2.2.1.length = n ∧ fn ρ r.2.2.1 = trunc 256 (lcW.lag 8 (ev ρ r.2.1)) ∧
    FW t (core dE ch n) (ev ρ r.1, ev ρ r.2.1, vs ρ r.2.2.2.1, ev ρ r.2.2.2.2.1) r.2.2.2.2.2 := by
  unfold coreW
  wp wp_rd i _ _ with m, hm; wp wp_flv (fun a e => (a + ev ρ e) ^ 2) (fun a e => (wp_mul ..).mono fun _ z => by rw [z, ev_add, pow_two]) _ _ with y7, h7
  wp wp_pows _ (by norm_num) with gm, ⟨-, hg⟩; wp wp_dot .. with h0, e0; wp wp_rd (Ω.inv hm.2).1 _ _ with h, hh
  wp wp_iter (F := σ) (fun _ => wp_mad ..) .. with s, hs; wp wp_div .. with q, hq; wp wp_hfold hs _ with c, hc
  wp wp_lag hs (fun z => by rw [show ev ρ (g s 8) = 0 from z] at hq; simp at hq) with lag, hl; wp wp_cr _ _ _ (Ω.inv hh.2).1 with r, ⟨r1, r2, r3⟩
  refine .pure ⟨r1, r2, hl, .msg hm (fun _ => co_ch) (.msg hh (fun _ => co_ch) ((r3 _ [] ?_).bind (.ret rfl)))⟩
  rw [hc, ← sum_trunc (show 766 ≤ 2 ^ 10 by norm_num)]
  refine Finset.sum_congr rfl fun j _ => (mul_comm ..).trans (congrArg (_ * ·) ?_)
  rw [fn_app, show (take 255 (els h.1 765)).length = 255 by simp [els], fn_take, fn_els]
  rcases lt_trichotomy j 255 with l | rfl | l
  · simp only [trunc, if_pos l, if_pos (show j < 766 by omega), if_pos (show j < 765 by omega)]
  · rw [dv_zip _ _ (n := 7) (by simp [els])] at e0
    simp only [els, R, range_succ, range_zero, nil_append, map_append, map_cons, map_nil, cons_append, foldl_cons, foldl_nil, tail_cons, ev_el, ev_Z, zero_add, CharTwo.add_sq, ← pow_mul, fn_tail, Finset.sum_range_succ, Finset.sum_range_zero, fn_zero, fn_succ, g, getD_cons_zero] at h7 e0
    simp [trunc, e0, h7, hg, Finset.sum_range_succ]; ring
  · obtain ⟨j, rfl⟩ : ∃ y, j = y + 256 := ⟨j - 256, by omega⟩
    rw [if_neg (by omega), show j + 256 - 255 = j + 1 by omega, fn_succ, fn_drop, fn_els, trunc, trunc, if_neg (show ¬ j + 256 < 255 by omega), if_neg (show ¬ j + 256 = 255 by omega), add_comm 255]; exact if_congr (by omega) rfl rfl
/-- the front after its first coin -/
noncomputable def frontY (P : Wf KK FF Cell) (x : ℕ → FF) (c : (Fin 8 → KK) × FF × FF) : IP (List K) Cell ((ℕ → FF) × FF × List FF) := (RecursiveVerifier.er dE P.N.ch (P.N.r6.drop 3 ++ TowerProofs.OracleLayers.kr c.2.2 (P.N.nb + 2)) 0 []).bind fun t =>
  (core dE P.N.ch (P.lt + 15)).bind (P.last dE x c.1 c.2.1 (c.2.2 ^ 2 ^ (P.N.nb + 2)) t)
theorem Fw.ask {β C m n u v} (h : List.length m = n ∧ Ω.St t m false u) {π : Cell → Option C} {y} (e : ∀ c, Ω.Co u c → π c = some y) {p : List K → Prop} [DecidablePred p] {f : List K → C → IP (List K) Cell β} {b} (q : p m) (z : FW u (f m y) b v) :
    FW t (.send n fun e => IP.check (p e) (IP.chal π (f e))) b v := fun _ _ _ _ _ k => WideChildren.ask h e (congrArg (IP.andThen · _) (if_pos q)) (z _ _ _ _ _ k)
attribute [local irreducible] dual dwK frK ek be iF Wf.G Wf.ω Wf.M Wf.Ag core
set_option maxHeartbeats 1600000 in
theorem wp_frontW {S : Shp} {lt} (nb : S.nb = lt + 11) (mb xs) (i : Ω.Inv t ∧ Ω.Lst t) : Wp ρ B (frontW H lt xs t) fun f => Ω.Inv f.2 ∧ ∃ y, (∀ c, Ω.Co t c → c0 c = some y) ∧ ev ρ f.1.mu = y.2.2 ^ 2 ^ (S.nb + 2) ∧ ∀ Mg, let N := frM S mb Mg
    FvOk ρ N lt f.1 ∧ (V1W ρ N lt f.1 → FW t (frontY (wf N lt) (fk ρ xs) y) (tabW ρ N lt f.1, ev ρ f.1.c, []) f.2) := by
  unfold frontW
  wp wp_iter (F := fun y => y * y) (fun _ => wp_mul ..) .. with th, hth; wp Ω.sq i.2 _ _ with u0, hu0; wp wp_sqs .. with ps, ⟨p1, p2⟩; wp wp_pows _ two_pos with mu, ⟨-, hmu⟩
  wp wp_er _ _ _ i.1 with xx, ⟨x1, x2, -, x4⟩; wp wp_coreW _ x1 with r, ⟨r1, r2, r3, r4⟩
  wp Wp.all fun Mg => wp_omW (N := frM S mb Mg) rfl (hth.trans (R_cg fun _ _ => sq_it ..)) r3 r2 _ _ with o, ho
  wp wp_rd r1 _ _ with v, hv; wp wp_mad .. with u1, h1; wp wp_is .. with -, h2; wp wp_pows _ (by norm_num) with ap, ⟨-, ha⟩; wp wp_mul .. with m1, k1; wp wp_mul .. with m2, k2
  wp wp_dot .. with c4, h6; wp wp_mad .. with u2, h7; wp wp_dot .. with c5, h8; wp wp_mad .. with u3, h9; wp wp_dot .. with c6, h10; wp wp_fold .. with u4, h11; wp wp_mad .. with c7, h12
  wp wp_eqT _ (by norm_num) with e, ⟨-, he⟩; wp wp_mul .. with dc, hdc
  wp wp_mr (Q := fun i y => ev ρ y.1 = ek (dwK i) * (fn ρ ap 6 * fn ρ e i) ∧ ev ρ y.2 = fn ρ ap 7 * fn ρ e i) 8 (fun i _ => (wp_mul ..).bind fun a p => (wp_mul ..).bind fun b q => .pure ⟨by rw [ev_sc, p]; rfl, q⟩) with dd, ⟨d1, d2⟩
  wp wp_sr _ _ _ _ (Ω.inv hv.2).1 with rl, ⟨s1, s2, -, s4⟩; wp wp_prod .. with s0, hs; wp wp_rd s1 _ _ with sm, hsm; wp wp_s1 (Ω.inv hsm.2).2 with u, hu; wp wp_any _ with v1, -
  wp wp_flv (fun a j => ev ρ (el u (4 * (j / 32))) * (∑ b ∈ Finset.range 64, ek ((dual.getD j #[]).getD b 0) * fn ρ (els sm.1 64) b) + a * a) (fun a j => (wp_dot0 _).mono fun y e => by
    rw [e, dv_cons, dv_cons, dv_nil, add_zero, ev_def ⟨lin _ _, _, _⟩]; simp only [ek_lin, fn, ev_def (g _ _), mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, show ek 0 = 0 from TowerProofs.HiddenFolds.ek_0, zero_add]) _ _ with a, h14
  rw [foldl_reverse, ev_Z, ← ring_eq _ _ be _ fun _ a _ b => dual_eq a b] at h14
  replace x2 : xx.1.length = lt + 16 := by rw [x2, length_append, len_R, ← len_vs (ρ := ρ), p1, TowerProofs.OracleLayers.kr_len]; omega
  have l3 : (take 3 (vs ρ xx.1)).length = 3 := by simp [x2]
  have hμ : ev ρ (g mu 1) = ev ρ (el u0 4) ^ 2 ^ (S.nb + 2) := nb ▸ (hmu 1 one_le_two).trans ((pow_one _).trans (p2 _ le_rfl))
  have m2 : ev ρ (g mu 2) = ev ρ (g mu 1) ^ 2 := (hmu 2 le_rfl).trans (by rw [show ev ρ (g mu 1) = _ from hmu 1 one_le_two, pow_one])
  have a1 : ev ρ (g ap 1) = ev ρ (H.ch v.2) := (ha 1 (by omega)).trans (pow_one _)
  replace ha : ∀ i ≤ 9, ev ρ (g ap i) = ev ρ (g ap 1) ^ i := a1 ▸ ha
  have e8 : ∀ i < 8, fn ρ e i = TowerProofs.eqT ((vs ρ xx.1).take 3) i := fun i l => by rw [he, trunc, if_pos l, vs_take]
  refine .pure ⟨(Ω.inv hsm.2).1, (fun a => iK ((gk (u0.drop 8) a).v ρ), ev ρ (H.ch t), ev ρ (el u0 4)), fun c y => ?_, hμ, fun Mg => ⟨⟨by simp [x2]; omega, s2, len_R .., r2, ha 8 (by omega), hs, r3, ⟨by simp [ZS, d1], fun j l => ?_⟩, by simp [vs, ha 2]⟩, fun hv1 => ?_⟩⟩
  · have := hu0 c y; simp only [Bool.false_eq_true, if_false] at this
    refine congrArg some (Prod.ext (funext fun a => congrArg iK ?_) (Prod.ext (Option.some.inj (co_ch y)) (by simp only [RecursiveVerifier.el, ev, el, this, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMul]; rfl)))
    rw [show gk (u0.drop 8) a = gk u0 (8 + a) by simp [gk], this _ (by omega), cw, if_neg (by omega)]; congr 1; omega
  · simp only [fn_app, length_append, length_cons, length_nil, ZS, length_replicate, length_map, d1, Wf.cf, Fr.cf, vs_app, vs_take, drop_left' l3]
    have f : ∀ (h : E × E → E) i, h (Z, Z) = Z → fn ρ (dd.map h) i = ev ρ (h (dd.getD i (Z, Z))) := fun h i z => by rw [fn, g, ← z, getD_map, z]
    by_cases j16 : j < 16
    · interval_cases j <;> simp only [fn_zero, fn_succ, ev_sc, ev_Z, k1, k2, hdc, m2, show ev ρ (g e 0) = _ from e8 0 (by omega), dw_eq (show 0 < 8 by omega), ha 3 (by omega), ha 4 (by omega), ha 5 (by omega), ha 9 le_rfl] <;> simp [fn, g] <;> ring
    rw [if_neg (show ¬ (j = 2 ∨ j = 8) by omega), one_mul]
    by_cases j24 : j < 24
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg j16, if_pos j24, f _ _ rfl, (d2 _ _ (by omega)).1, dw_eq (by omega), e8 _ (by omega), ← ha 6 (by omega), mul_comm]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg j16, if_neg j24, f _ _ rfl, (d2 _ _ (by omega)).2, e8 _ (by omega), ← ha 7 (by omega)]; rfl
  obtain ⟨L2, -, w2⟩ := s4 _ [] rfl
  refine .bind (b := (vs ρ xx.1, ev ρ xx.2.1, padv ρ xx.2.2.1 [])) ?_ (r4.bind (.ask hv (fun _ => co_ch) ?_ (.bind (b := (vs ρ rl.1, ev ρ rl.2.1, L2)) ?_ (.msg hsm (y := (ev ρ (el u 0), ev ρ (el u 4))) (fun c y => ?_) (.ret ?_)))))
  · have := x4 0 [] ev_Z.symm
    rwa [vs_app, p1, show vs ρ (R 3 _) = r6.drop 3 by rw [← r6_eq (ρ := ρ)]; rfl, show lt + 13 = S.nb + 2 by omega] at this
  · rw [← h2, ← ho Mg]; simp only [dv_cons, dv_nil, h1, ev_el, add_zero]
  · convert w2 using 2
    simp only [h12, h11, h10, h9, h8, h7, h6, k1, k2, dv_cons, dv_nil, ev_el, fn_mapk, m2, hμ, Finset.sum_range_succ, Finset.sum_range_zero, Wf.ex, getD_cons_succ, getD_cons_zero, vs_take]
    rw [ha 2 (by omega), ha 3 (by omega), ha 4 (by omega), ha 6 (by omega), ha 7 (by omega), ha 8 (by omega), ha 9 le_rfl, a1]; ring
  · simp only [RecursiveVerifier.c2, RecursiveVerifier.el, ev, el, hu c y, Nat.reduceAdd, Nat.reduceLT]
  · refine Prod.ext (by unfold tabW; rw [hμ, a1, vs_app, vs_take]) (Prod.ext ?_ (by dsimp only))
    have t : ∀ f : ℕ → FF → FF, ∑ b ∈ Finset.range 64, f b (fn ρ (els sm.1 64) b) = ∑ b ∈ Finset.range 64, f b (dE (vk ρ sm.1) b) := fun f => Finset.sum_congr rfl fun b l => by rw [fn_els, trunc, if_pos (Finset.mem_range.1 l)]
    rw [V1W, t fun b y => _ * y, a1] at hv1
    rw [ev_add, ev_add, hv1, h14]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j l => ?_)
    have := Finset.mem_range.1 l
    rw [t fun b y => be b * y ^ 2 ^ j]; dsimp only; split
    · rw [show j / 32 = 0 by omega]
    · rw [show j / 32 = 1 by omega]
#print axioms wp_frontW
end RecursiveVerifier.NodeText.WideChildren
