import Region.RegionChildFront
/-! Over any hash layer: the text of the region child, with true claims, is an accepted run of Pn.VW over Fx.frontR. -/
set_option maxRecDepth 8000
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs (IP mle trunc eqT)
open TowerProofs.HiddenFolds (ek)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {H : Hl} {Ω : H.Ok ρ B} {dm : ℕ} {q : Rq} {S : Shp} {mb : ℕ → ℕ → ℕ → Bool} {Mg : ℕ → ℕ → ℕ → FF} {f : Fq} {rw : List E}
variable (ρ S mb Mg f rw) in
def V2q (v2 : E) : Prop := ev ρ v2 = mle (vs ρ rw) fun y => ∑ j ∈ Finset.range 32, (S.fr mb).cf (ev ρ f.mu) (ev ρ f.al) (vs ρ f.xz) j * mle ((vs ρ f.xz).drop 6) (Mg j · y)
theorem wp_weightR (h : FqOk ρ S mb f) (z : S.zk = false) (l : rw.length = S.nb + 8) (v2) : Wp ρ B (weightR f rw v2) fun a => ∀ Mg, V2q ρ S mb Mg f rw v2 → ev ρ a = mle (vs ρ rw) (tabQ ρ S mb Mg f) := by
  have p : 21 < 2 ^ (S.nb + 8 - 3) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos (show 5 ≤ _ by omega))
  unfold weightR
  wp wp_prod _ with y1, e1; wp wp_eqAt _ (by rwa [length_drop, l]) with y2, e2; wp wp_mul .. with y3, e3; wp wp_mad .. with y4, e4; wp wp_mul .. with y5, e5
  refine (wp_rgR (vs ρ (f.rl ++ f.rs)) (by simp [h.len, l, add_comm]) (ev ρ f.g1) (ev ρ f.g0) 64 0 _ _ _ _ (by simp) (pow_one _).symm fun _ => (pow_one _).symm).mono fun c e6 Mg v => ?_
  have x1 : ev ρ y1 = Fr.eqp ((vs ρ f.xz).take 3) ((vs ρ rw).take 3) := by
    rw [e1, eqPad_eq, eqp_zip, ← vs_take, ← vs_take, vs_eq, vs_eq, show (rw.take 3).length = (f.xz.take 3).length by simp [l, h.len], zw_R]; simp only [add_right_comm]
  have sm : ∀ G : ℕ → ℕ → FF, mle (vs ρ rw) (fun y => ∑ j ∈ Finset.range 64, G j y) = ∑ j ∈ Finset.range 64, mle (vs ρ rw) (G j) := fun G => by simpa using mle_s (Finset.range 64) 1 G _
  unfold tabQ Fr.Ag; simp only [zero_add] at e6
  rw [e6, e5, e4, e3, x1, e2, v, h.a8, vs_drop rw, ← Fr.mle_blk _ _ (by simp [h.len]) (by simp [l]) (by rwa [len_vs, l]), mle_a, mle_m, mle_a, mle_m, sm, mul_comm, mul_comm _ (_ ^ 8), add_comm (_ ^ 8 * _)]
  refine congrArg (fun F => _ * (_ + _ * mle (vs ρ rw) F) + _) (funext fun Y => .symm ?_)
  simp only [z, Bool.false_eq_true, if_false]; split
  · rw [Finset.sum_eq_single (Y % 2 ^ 3) (fun j m n => if_neg (by have := Finset.mem_range.1 m; omega)) fun n => absurd (Finset.mem_range.2 (by omega)) n, if_pos (by omega)]
  · exact Finset.sum_eq_zero fun j m => if_neg (by have := Finset.mem_range.1 m; omega)
variable {w : Shw} (o : FitP w.s ∧ chain w.s w.ls w.l0 ∧ w.s.zk = false ∧ w.l0.R = 6 ∧ w.l0.m = 2 + w.s.nb) (y : (4 ≤ w.s.nb ∧ q.s ≤ w.s.nb) ∧ q.b0 ≤ q.b1 ∧ q.b1 < 2 ^ q.s) (z : 0 < w.s.R ∧ w.s.R ≤ 2 ^ w.l0.R)
  (lv : Lvs Ω w.s w.ls w.l0 0 w.s.R) (mb) (xs : List Tm)
include o y z lv
theorem wp_tailR {m r} (m1 : Ω.Inv m.2) (m2 : Ω.Rt r (D4 ρ (q4 m.1 0))) : Wp ρ B (tailR H q (sp w.s dm) (lq w.l0) (w.ls.map lq) xs m) fun u => (Ω.Inv u.2.2.2 ∧ FqOk ρ w.s mb u.1) ∧ ∀ Mg M2, let e := 2 ^ (8 - w.l0.R)
    Vq ρ w.s mb Mg q M2 u.1 → V2q ρ w.s mb Mg u.1 u.2.1 u.2.2.1 → Ω.Kp u.2.2.2 m.2 [r] ((frontQ (fxq w.s mb Mg q M2) (fk ρ xs) (ev ρ (H.ch m.2))).andThen fun a =>
      (w.s.pn.opw (w.ls.map (·.lw dE)) (w.l0.lw w.d0) 0 (fun i j => a.1 (i % e + e * (j + 2 ^ w.l0.R * (i / e)))) a.2.1).bind fun _ => .ret (vk ρ xs)) (vk ρ xs) := by
  obtain ⟨h, ch, zk, r6, lm⟩ := o
  unfold tailR
  wp wp_frontR mb xs y m1 with f, ⟨f1, f2, f3⟩
  wp wp_opL h _ _ _ _ _ _ _ _ _ r w.d0 ch lv f1 m2 z (fun x _ i _ => by rw [fn_mapk, Shw.d0, funext fun j => congrArg ek (v_gk x j).symm]; rfl) with p, ⟨p0, p1, p2, d, p3, p4⟩
  have lw : (p.2.1.take (8 - w.l0.R) ++ p.1 ++ p.2.1.drop (8 - w.l0.R)).length = w.s.nb + 8 := by simp [p1, p2, lm, r6]; omega
  wp wp_any _ with v2, -; wp wp_weightR f2 zk lw _ with a, ha; wp wp_kap' _ with kq, hk; wp wp_lvW .. with b, hb; wp wp_closW h p3 with -, hc
  refine .pure ⟨⟨p0, f2⟩, fun G M v1 v2 => f3 _ _ v1 _ _ _ _ _ (Ω.map (fun _ => _) (p4 [] _ _ 0 rfl hk fun U u => hc U ?_))⟩
  rw [ev_add, ha _ v2, hb, ev_Z, vs_app, vs_app, vs_take, vs_drop]; rw [zero_mul, add_zero] at u
  exact (congrArg (· + _) (NarrowIop.mle_ix (Z := { w.s.builtIop (fun _ _ _ => false) with k0 := w.l0.R, lo := 8 - w.l0.R }) (by simp [p2, lm, r6]) (by simp [p1]) _).symm).trans u.symm
theorem wp_verR (ky) : Wp ρ B (verR H q (sp w.s dm) (lq w.l0) (w.ls.map lq) ky xs) fun u => (Ω.Inv u.2.2.2 ∧ FqOk ρ w.s mb u.1) ∧ ∃ t v, Ω.Ini ky t ∧ Hed Ω xs t v u.2.2.2 ∧ ∀ (Mg : List K → _) M2,
    Vq ρ w.s mb (Mg (vk ρ xs)) q M2 u.1 → V2q ρ w.s mb (Mg (vk ρ xs)) u.1 u.2.1 u.2.2.1 →
      Ω.Kp u.2.2.2 t [] (w.s.pn.VW (w.ls.map (·.lw dE)) (w.l0.lw w.d0) fun x => (fxq w.s mb (Mg x) q M2).frontR dE fun j => ek (x.getD j 0)) (vk ρ xs) := by
  have : ∀ J j ls n l W, Lvs Ω w.s ls n l W → Lvs (Ω.mid J j) w.s ls n l W := fun J j ls => by induction ls with | nil => exact fun _ _ _ => id | cons _ _ i => exact fun _ _ _ h => ⟨h.1, i _ _ _ h.2⟩
  refine Wp.bind ((Ω.start _).bind fun t0 i => (wp_need _).bind fun _ l8 => (Ω.ab i.1 _ _).bind fun t t1 => ((wp_rc (Ω.inv t1).1 _).and (wp_rd (Ω.inv t1).1 _ _)).mono fun m ⟨⟨_, m1, r, m2, m3⟩, _, m4⟩ => ?_) fun _ => id
  refine (wp_tailR (Ω := Ω.mid (Relation.ReflTransGen _ m.2) fun _ _ _ _ s a => a.tail ⟨_, _, s⟩) mb o y z (this _ _ _ _ _ _ lv) xs ⟨m1.1, .refl⟩ m2).mono fun u ⟨⟨a, b⟩, f⟩ =>
    ⟨⟨a.1, b⟩, t0, _, i.2, ⟨t, _, t1, m4, a.2⟩, fun G M v1 v2 => Ω.coin t1 (.send .coin) (fun _ _ => rfl) ?_⟩
  rw [take_of_length_le (l := vk ρ xs) (by simpa [vk] using (of_decide_eq_true l8).le)]; beta_reduce; rw [uw_eq]
  exact (m3 _ _ 0 ch _ _ (fun _ => frontQ _ _) (fun _ => _) _ [] _ (fun _ => co_ch) (f _ _ v1 v2)).2
#print axioms wp_verR
end RecursiveVerifier.NodeText.WideChildren
