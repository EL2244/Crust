import Proofs.LiveReady
/-! An order that passes ready is paid within its budget of events (pay_tot); the calls of its block return (one_tot). -/
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
namespace PrimeDesign
variable {α β : Type} {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist} {o : Order} {ob : Nat → Option (Obj Hi)}
variable {K : HHost Hi} {bd : Nat → W} {Pos : W → Nat → Prop} {k : Nat}
theorem sums (r k u : Nat) (hu : 2 ^ 28 ≤ u) : ∃ T, 128 * u * (r + 1) * (k + 2) = 128 * T ∧ 2 ^ 17 + (r + 1) * 2 ^ 20 ≤ T ∧ u + 2 ^ 21 ≤ 2 * T ∧
    (r + 1) * ((k + 2) * (8 * u) + 2 ^ 22) + (r + 1) * 2 ^ 23 + 2 ^ 23 ≤ 10 * T := by
  have a : (r + 1) * 2 ^ 28 ≤ (r + 1) * ((k + 2) * u) := Nat.mul_le_mul_left _ (Nat.le_trans hu (Nat.le_mul_of_pos_left _ (by omega)))
  have b : u ≤ (r + 1) * ((k + 2) * u) := Nat.le_trans (Nat.le_mul_of_pos_left u (by omega : 0 < k + 2)) (Nat.le_mul_of_pos_left _ (by omega))
  have d : (r + 1) * ((k + 2) * (8 * u)) = 8 * ((r + 1) * ((k + 2) * u)) := by ac_rfl
  refine ⟨(r + 1) * ((k + 2) * u), by ac_rfl, ?_⟩
  rw [Nat.mul_add (r + 1) _ (2 ^ 22), d]
  generalize (r + 1) * ((k + 2) * u) = T at *
  omega
theorem gr_len : ∀ {gs wss}, All2 (Gr c E C o) gs wss → (gs.flatMap (·.1.items)).length = wss.flatten.length ∧ gs.length ≤ (gs.flatMap (·.1.items)).length
  | _, _, .nil => ⟨rfl, Nat.le_refl _⟩
  | _, _, .cons ⟨_, _, a, _, _, b, _⟩ h => by
    have := gr_len h; have := (ok_mapM.mp a).len; have := List.length_pos_iff.mpr b
    simp only [List.flatMap_cons, List.flatten_cons, List.length_append, List.length_cons]; omega
theorem one_tot (hc : c.Ok) {B s} (L : HLaws c K E C B s bd Pos) (he : c.ep B.length < c.emax) {b : Body} {sg id rs N wd Y} (k1 : Ok E C (Tx.mk b sg none).ok id)
    (k2 : Cost E (Tx.mk b sg none).ok (2 ^ 18)) (w4 : b.words.Nodup) (w5 : 0 ∉ b.words) (w6 : b.words.length ≤ c.room) (r1 : Ok E C (b.roots (K.now s)) rs)
    (r2 : Cost E (b.roots (K.now s)) (2 ^ 18))
    (d1 : Ok E C (name c .act (sorted rs)) N) (d2 : Hs E C .wd [N] wd) (d3 : Ok E C (name c .wd [wd]) Y) :
    Tot E C (one c Hi s B.length (K.tip s (K.now s)) b sg) (fun y => y.2 = Y) (unit c B + 2 ^ 21) := by
  have r3 := (name_op d1).2.2.2.2
  have room := hc.2.2.1
  rw [← (sorted_perm b.words).length_eq] at w6
  simp only [one, Body.word, bind_assoc]
  exact k1.k_ k2 <| Tot.get_ L.now.1 <| (name_tot hc w6 (sorted_lt w4) fun h => w5 (mem_sorted.mp h)).then fun n _ _ => r1.k_ r2 <| d1.k_ (name_cost hc) <| d2.k_ <|
    d3.k_ (n := 6) (name_cost hc) <| (L.tick [(n, _)] (Nat.one_le_two_pow) (by simpa using Nat.le_trans w6 room) (Nat.le_of_lt he)).then fun _ _ _ => .pure rfl
theorem pay_tot (G : Fine E C) (hc : c.Ok) {v : View Hi} (W : LiveWire c Hi ser E) (A : Accepted c Hi E C v v.arch) (L : HLaws c K E C v.arch v.st bd Pos)
    (few : ∀ b ∈ v.arch, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) (nm : c.hold ≤ v.ch.len % 2 ^ c.lgE ∨ 0 < c.ep v.ch.len → c.names v.ch.len (K.now v.st))
    {s : List Seed} {pf : Str} (hp : pf.length ≤ 400000) (h0 : Ok E C (ready c Hi v s o) ()) :
    Tot E C (pay0 c K ser v o) (fun y => (do
      let got ← stamps c Hi y.1; let v' ← block c Hi (fun a Y q => (a, Y) ∈ got ∧ q = pf) v (y.2 pf)
      need ((v'.ch.all.drop v.ch.all.length).map (fun b => (b.2.eff, b.2.fee)) = [(o.x, o.fee)]) : Pg Unit).run E = some ())
      (budget c v * o.items.length * (v.ch.len / 2 ^ c.lgE + 2)) := by
  obtain ⟨nw1, nw2, nw3, _⟩ := L.now
  rw [A.len.1] at nw2 nw3
  obtain ⟨ws, m, id, r⟩ := rdy A few nw2 nw3 h0
  obtain ⟨i1, i2⟩ := gr_len r.p1
  have il : o.items.length = o.x.rks.length + 1 := by rw [Order.items, i1, r.pw.length_eq]; simp
  obtain ⟨T, eT, T1, T2, T3⟩ := sums o.x.rks.length (v.ch.len / 2 ^ c.lgE) _ (unit_ge (c := c) v.arch)
  rw [budget_eq A.len.1, il, eT]; unfold pay0
  have q1 := (lines_tot (e := K.now v.st) r.p1 r.p5 r.cm (by have := r.bd.2; have := hc.2.2.1; omega)).le
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (il ▸ i2)) _) T1)
  have q2 := fun {p : Pg (BitVec 256 × BitVec 256)} {Q} (h : Tot E C p Q _) => h.le T2
  have q3 := fun {p : Bld Hi} {Q} (h : Mk c E C (fun _ => none) p Q _) => h.mono (fun _ h => h) T3
  clear eT T1 T2 T3
  obtain ⟨g9, g10⟩ := r.bd
  have room := hc.2.2.1
  refine q1.then fun ⟨z, ls⟩ _ ⟨z4, z5, z3⟩ => ?_
  dsimp only at z3 z4 z5 ⊢
  have z1 : ∀ p ∈ z, GpF c E C o m (K.now v.st) p := fun p h => let ⟨_, _, q, _⟩ := z3.right p h; q.1
  have z6 : ∀ l ∈ ls, LnF c E C o m (K.now v.st) l := fun l h => let ⟨p, a, b⟩ := List.mem_flatMap.mp (z4 ▸ h); ((z1 p a).ls l b).1
  have z2 := r.p5
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := shape (z5 ▸ r.pw) r.rk
  generalize order ls = as at f3 f4 f5
  have ff : f.it.role = .fee := by simpa [Ln.fee] using (List.mem_filter.mp (f1 ▸ List.mem_cons_self : f ∈ ls.filter (·.fee))).2
  have fa : ∀ x ∈ as, x.it.role ≠ .fee := fun x hx => by simpa [Ln.fee] using (f5 x hx).2
  have lf := z6 f (f3.symm.subset List.mem_cons_self)
  have al : as.length = o.x.rks.length := by simp [← f4]
  obtain ⟨aged, em, fee, sum, w2, w3⟩ := r.ls z3 z4 z5 f1 ff f3
  have cl := closed_mk (ob := fun _ => none) G hc L (by omega) z1 (All2.map_eq.mp (z3.flip.imp fun _ _ h => h.2.1) ▸ r.nd) (z4 ▸ f3) (by omega) ff em
    (fun x hx => ⟨fa x hx, aged x (f5 x hx).1⟩)
    (f4 ▸ lt_nodup r.rk) ⟨fee, r.vb.1, sum, fun e => r.vb.2 (by rw [← f4, e]; rfl)⟩
  rw [al] at cl
  refine Tot.get_ (a := f) (by rw [f1]; rfl) <| Tot.then (q3 cl) fun d _ ⟨⟨N, wd, Y, d0, d1, d2, d3⟩, d4, d5⟩ => d4.k_ d5 ?_
  generalize hb : (⟨o.x, as.map (·.pair), o.fee, f.pair.1⟩ : Body) = b
  have be : b.eff = o.x := by rw [← hb]
  have w1 : b.words.Perm (ls.flatMap (·.wd)) := by
    refine .trans (.of_eq ?_) (f3.symm.flatMap_right _)
    rw [← hb, List.flatMap_cons, Body.words, List.flatMap_map, List.flatMap_def, List.flatMap_def,
      List.map_congr_left (l := as) (f := fun l : Ln => l.wd) (g := fun l : Ln => [l.pair.1, l.pair.2]) fun x hx => by simp [Ln.wd, fa x hx]]
    simp [Ln.wd, ff]
  have w4 : b.words.Nodup := w1.nodup_iff.mpr w2
  have w5 : 0 ∉ b.words := fun h => let ⟨l, a, b⟩ := List.mem_flatMap.mp (w1.subset h); wd_ne G.toGood (z6 l a) b
  have w6 : b.words.length = 2 * as.length + 1 := by rw [← hb]; simp [Body.words, List.length_flatMap, Function.comp_def, List.map_const', List.sum_replicate_nat]; omega
  obtain ⟨k1, k2, _⟩ := W.ok C b o.tsg id (be ▸ r.sm) (by rw [← hb]; exact r.t1) (by rw [← hb]; simpa using al) w5
  have r1 : Ok E C (b.roots (K.now v.st)) (rootsOf f as) := by
    subst hb
    simp only [Body.roots, ok_bind, ok_pure, ok_mapM, ← f4, ← f2, List.zip_map']
    exact ⟨_, z2, _, lf.tx.1, _, all2_map fun x hx => (z6 x (f5 x hx).1).tx.1.fn lf.tx.1 ▸ (z6 x (f5 x hx).1).d (fa x hx), _,
      all2_map fun x hx => (f5 x hx).2 ▸ (z6 x (f5 x hx).1).ar, _, (lf.fe ff).2.2, _,
      by simpa [Ln.fee, ff] using lf.ar, rfl⟩
  have r2 : Cost E (b.roots (K.now v.st)) (2 ^ 18) := ((be ▸ r.cm).bind fun _ _ => (c_txid _).bind fun _ _ =>
    (Cost.mapM (n := 1) fun _ _ => .h).bind fun _ _ => (Cost.mapM (n := 1) fun _ _ => .h).bind fun _ _ =>
    Cost.h.bind fun _ _ => Cost.h.bind fun _ _ => .pure).le (by simp [be]; omega)
  have ot := one_tot hc L (by rw [A.len.1]; exact g9) k1 k2 w4 w5 (by omega) r1 r2 d1 d2 d3
  rw [A.len.1] at ot
  refine Tot.then (q2 ot) fun ⟨n, _⟩ y1 y2 => .pure ?_
  cases y2
  obtain ⟨got, a1, a2, _⟩ := stamps_ok (D := []) (obs := []) rfl (fun _ _ h => by cases h) d4.1
  obtain ⟨v', a3, a4⟩ := (W.blk v b o.tsg _ pf (fun a Y q => (a, Y) ∈ got ∧ q = pf) n _ (be ▸ r.sm) hp y1.1).2 _ (by omega) (by omega)
    (fun q hq h w hw hw' => w3 q hq h w hw (w1.subset hw')) (be ▸ r.ids) nw1 (nm r.hold) (by simpa using a2 _ _ d0) (be ▸ r.ex)
  refine (run_ok a1).trans ((run_ok a3).trans ?_)
  rw [a4]; exact ok_true.mp (ok_need.mpr (by simp [← hb]))
end PrimeDesign
