import Unseeded.NarrowOpening
/-! Over any hash layer: the text with an unpinned last level, with true claims, is an accepted run of Shw.VU. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {H : Hl} {Ω : H.Ok ρ B} {dm q : ℕ} {w : Shw} (kl : ℕ → ℕ → List ℕ) (xs : List Tm)
variable (Ω) in
/-- from the first state t: the statement, the first root up to u, then steps to e -/
def Hed (t u e : H.Ts) : Prop := ∃ v m, Ω.St t (vk ρ xs) false v ∧ Ω.St v m true u ∧ Relation.ReflTransGen (fun a b => ∃ m f, Ω.St a m f b) u e
theorem wp_headU {α n ky ls L W} {p : List Tm × H.Ts → M α} {Φ} (lv : Lvu Ω q ls L 0 W) (h : ∀ m t J j r, Ω.Ini ky t → (∀ e, J e → Hed Ω xs t m.2 e) → Lvu (Ω.mid J j) q ls L 0 W → (Ω.mid J j).Inv m.2 ∧ Ω.Lst m.2 → Ω.Rt r (D4 ρ (q4 m.1 0)) →
    (∀ α C (π : Cell → Option C) y β (f : List K → C → TowerProofs.IP (List K) Cell β) (κ : List K → List K → β → Pg α) e (a : α), (∀ c, Ω.Co m.2 c → π c = some y) → let x := ((vk ρ m.1).drop 4).take n; Ω.Kp e m.2 [r] ((f (vk ρ xs) y).andThen (κ (vk ρ xs) x)) a →
      Ω.Kp e t [] (.send 8 fun z => .coin 0 fun _ => .commit 0 (.send n fun x => (TowerProofs.IP.chal π (f z)).andThen (κ z x))) a ∧ Ω.Kp e t [] (.send 8 fun z => .coin 0 fun _ => .commit 0 ((TowerProofs.IP.chal π (f z)).andThen (κ z x))) a) → Wp ρ B (p m) Φ) : Wp ρ B (headU H xs n ky >>= p) Φ := by
  have : ∀ J j ls n l W, Lvu Ω q ls n l W → Lvu (Ω.mid J j) q ls n l W := fun J j ls => by induction ls with | nil => exact fun _ _ _ => id | cons _ _ i => exact fun _ _ _ h => ⟨h.1, h.2.1, i _ _ _ h.2.2⟩
  refine Wp.bind ((Ω.start _).bind fun t0 i => (wp_need _).bind fun _ l8 => (Ω.ab i.1 _ _).bind fun t t1 => ((wp_rc (Ω.inv t1).1 _).and (wp_rd (Ω.inv t1).1 _ _)).mono fun m ⟨⟨_, m1, r, m2, m3⟩, _, m4⟩ => ?_) fun _ => id
  have l := take_of_length_le (l := vk ρ xs) (by simpa [vk] using (of_decide_eq_true l8).le)
  refine h m t0 (Relation.ReflTransGen _ m.2) (fun _ _ _ _ s a => a.tail ⟨_, _, s⟩) r i.2 (fun _ a => ⟨t, _, t1, m4, a⟩) (this _ _ _ _ _ _ lv) ⟨⟨m1.1, .refl⟩, m1.2⟩ m2 fun _ _ π y _ f κ e a c z => ?_
  exact (m3 _ _ n π y _ (fun _ => f _) (κ _) e [] a c z).imp (fun u => Ω.coin t1 (.send .coin) (fun _ _ => rfl) (l.symm ▸ u)) fun u => Ω.coin t1 (.send .coin) (fun _ _ => rfl) (l.symm ▸ u)
theorem uw_eq : (fun j => ek ((vk ρ xs).getD j 0)) = fk ρ xs := funext fun j => congrArg ek (v_gk ..).symm
variable (o : w.okU) (ky : Leaf.D Tm)
include o
/-- narrow -/
theorem wp_verU (g : FitU w.s ∧ w.s.gf < 64 ∧ (w.s.zk → w.s.gf = 0)) (lv : Lvu Ω q w.ls w.l0 0 (sp w.s dm).w0) : let mb := fun q r => mbL (kl q r); Wp ρ B (verU H q w.s.gf (sp w.s dm) (lq w.l0) (w.ls.map lq) ky xs) fun y => (y.2.1.length = w.s.nb + 8 ∧ Ω.Inv y.2.2.2) ∧ FoOk ρ w.s mb y.1 ∧
    ∃ t u, Ω.Ini ky t ∧ (Hed Ω xs t u y.2.2.2 ∧ ev ρ y.1.mu = ev ρ (H.ch u) ^ 2 ^ (w.s.nb + 2)) ∧ ∃ e a, ∀ G, V1 ρ w.s mb y.1 → V2 ρ w.s mb (w.N kl G (vk ρ xs)).Mg y.1 y.2.1 y.2.2.1 → Ω.Kp y.2.2.2 t [] (w.VU kl G) ((vk ρ xs, e), a) := by
  intro mb; have h := g.1; refine wp_headU xs lv fun m t J j r i1 i2 lv m1 m2 m3 => ?_
  unfold tailU
  wp wp_front mb xs m1.1 with f, ⟨⟨f1, ft, f0⟩, f2, f3⟩; wp wp_rowsU (L := w.l0) (r := w.ls) g mb f1 with p, ⟨⟨p0, p1⟩, p2, p3⟩
  wp wp_opU (Ω := Ω.mid J j) (P := w.pU) ⟨rfl, rfl, funext pt_eq⟩ g.2.1 _ _ _ _ _ _ _ _ r w.d0 _ lv p0 m2 p2 with u, ⟨u0, u1, y, u2⟩
  replace u1 : u.1.rp.length = 2 + w.s.nb := by rw [u1, o.2.1.2.2.1, h.1]
  wp wp_any _ with v2, -; wp Wp.all fun Mg => wp_weightU (Mg := Mg) h f2 p1 u1 rfl with a, ha; wp wp_cloU .. with -, ⟨kq, hk, hc⟩
  refine .pure ⟨⟨by simp [sp, p1.1, u1, h.1]; omega, u0.1⟩, f2, t, m.2, i1, ⟨i2 _ u0.2, by rw [f0, Ts.ch, ft]; rfl⟩, ((vk ρ m.1).drop 4).take (sp w.s dm).nk, (vs ρ p.1.rr :: [ev ρ p.1.l3] :: y.1, 0, y.2), fun G v1 v2 => ?_⟩
  obtain ⟨l, l1, w1⟩ := f3 (w.N kl G (vk ρ xs)).Mg v1; obtain ⟨_, _, l2, w2⟩ := p3 l
  rw [Shw.VU, if_neg (by rw [h.1]; decide)]; refine Ω.map (a := ((vk ρ xs, _), vs ρ p.1.rr, ev ρ p.1.l3, y)) _ (m3 _ _ ch _ _ (fun x => frontK (frM w.s mb (w.N kl G x).Mg) fun j => ek (x.getD j 0)) _ _ _ (fun _ => co_ch) ?_).1
  rw [uw_eq]; exact w1 _ _ _ _ _ (w2 _ _ _ _ _ (Ω.map _ (u2 [] _ _ 0 rfl hk fun z e => by rw [zero_mul, add_zero] at e; rw [hc, ha _ v2 _ fun z => by rw [padv_app, ← l1 z, ← l2 z], e]; rfl)))
/-- wide -/
theorem wp_verWU (h : w.s.k0 = 7 ∧ 0 < w.s.R ∧ w.s.R ≤ 2 ^ w.l0.R) (g : w.s.gf < 64) (lv : Lvu Ω q w.ls w.l0 0 w.s.R) : Wp ρ B (verWU H q w.s.gf (sp w.s dm) (lq w.l0) (w.ls.map lq) ky xs) fun y => (y.2.1.length = w.s.nb + 8 ∧ Ω.Inv y.2.2.2) ∧
    ∃ t u, Ω.Ini ky t ∧ (Hed Ω xs t u y.2.2.2 ∧ ∀ c, Ω.Co u c → ev ρ y.1.mu = RecursiveVerifier.el c 4 ^ 2 ^ (w.s.nb + 2)) ∧ ∃ a, ∀ G, let N := w.N kl G (vk ρ xs); let lt := w.s.nb - 11
      FvOk ρ N lt y.1 ∧ (V1W ρ N lt y.1 → V2W ρ N lt y.1 y.2.1 y.2.2.1 → Ω.Kp y.2.2.2 t [] (w.VU kl G) ((vk ρ xs, []), a)) := by
  obtain ⟨-, ⟨r7, -, lm, -⟩, nb⟩ := o; rw [if_pos h.1] at nb; rw [← r7] at lm; rw [h.1] at r7
  refine wp_headU xs lv fun m t J j r i1 i2 lv m1 m2 m3 => ?_
  unfold tailWU
  wp wp_frontW (Ω := Ω.mid J j) (Nat.sub_add_cancel nb.2.1).symm (fun q r => mbL (kl q r)) xs m1 with f, ⟨f1, c, f2, fm, f3⟩; wp wp_srF g _ _ _ _ f1 with p, ⟨p0, p1, -, p2⟩; wp wp_eqT _ h.2.1 with e, ⟨le, he⟩
  replace p1 : p.1.length = w.l0.R := p1; obtain ⟨_, -, w2⟩ := p2 _ [] rfl
  wp wp_opU (Ω := Ω.mid J j) (P := w.pU) ⟨rfl, rfl, funext pt_eq⟩ g _ _ _ _ _ _ _ _ r w.d0 (fun s => TowerProofs.mle (vs ρ p.1) (w.d0 s)) lv p0 m2 (fun x _ => (wp_dot0 _).mono fun y u => by
    rw [u, dv_zip _ _ (n := w.s.R) ((min_le_left ..).trans (le.le.trans (min_le_left ..))), Shw.d0, mle_dot _ (by simpa [p1] using h.2.2), he, fn_mapk, ← uw_eq]; exact Finset.sum_congr rfl fun i m => congrArg (· * _) (if_pos (Finset.mem_range.1 m))) with u, ⟨u0, u1, y, u2⟩
  have lw : (u.1.rp.take (8 - w.l0.R) ++ p.1 ++ u.1.rp.drop (8 - w.l0.R)).length = w.s.nb + 8 := by simp [p1, u1, lm]; omega
  wp wp_any _ with v2, -; wp Wp.all fun Mg => wp_weightW (f3 Mg).1 (lw.trans (by omega)) _ with a, ha; wp wp_cloU .. with -, ⟨kq, hk, hc⟩
  refine .pure ⟨⟨lw, u0.1⟩, t, m.2, i1, ⟨i2 _ u0.2, fun u e => by rw [fm, ← Option.some.inj (f2 u e)]⟩, (vs ρ p.1 :: y.1, 0, y.2), fun G => ⟨(f3 _).1, fun v1 v2 => ?_⟩⟩
  rw [Shw.VU, if_pos h.1]; refine Ω.map (a := (vk ρ xs, vs ρ p.1 :: y.1, y.2)) _ (m3 _ _ c0 c _ (fun x => frontY (wf (w.N kl G x) (w.s.nb - 11)) fun j => ek (x.getD j 0)) (fun _ _ => _) _ _ f2 ?_).2
  rw [uw_eq]; refine (f3 _).2 v1 _ _ _ _ _ (w2 _ _ _ _ _ (Ω.map (fun k : List _ × List K => (vk ρ xs, vs ρ p.1 :: k.1, k.2)) (u2 [] _ _ 0 rfl hk fun z e => ?_)))
  rw [zero_mul, add_zero] at e; rw [hc, ha _ v2, vs_app, vs_app, vs_take, vs_drop, e]
  exact congrArg (_ * · ) (congrArg (· + _) (NarrowIop.mle_ix (Z := { w.s.builtIop (fun _ _ _ => false) with k0 := w.l0.R, lo := 8 - w.l0.R }) (by simp [u1, lm]) (by simp [p1]) _).symm)
#print axioms wp_verU
#print axioms wp_verWU
end RecursiveVerifier.NodeText.WideChildren
