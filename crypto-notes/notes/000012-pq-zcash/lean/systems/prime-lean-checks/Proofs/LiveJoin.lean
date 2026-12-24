import Proofs.LiveBundles
import Proofs.WireCompleteness
/-! Stamps are regrouped. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace PrimeDesign
variable {α β : Type} {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist} {ob : Nat → Option (Obj Hi)}
theorem run_len {p : Pg α} {f : α → Pg β} {b : β} (h1 : (p >>= f).run E = some b) :
    ∃ a, p.run E = some a ∧ (f a).run E = some b ∧ ((p >>= f).log E).length = (p.log E).length + ((f a).log E).length :=
  let ⟨a, h2, h3⟩ := run_some h1; ⟨a, h2, h3, by rw [log_ok h2, List.length_append]⟩
theorem from_len : ∀ {D : Dag Hi} {obs r}, (evalFrom c obs D).run E = some r → r.length = obs.length + D.length
  | [], _, _, h => by cases h; rfl
  | n :: D, obs, r, h => by
    have h := ok_true.mpr h
    simp only [evalFrom, ok_foldlM_cons, ok_bind, ok_pure] at h
    obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, h⟩ := h
    have := from_len (D := D) h.1; simp at this ⊢; omega
/-- The stamps of D with a tree's nodes added. -/
theorem stamps_ok {D : Dag Hi} {obs} {t : Tr Hi} {o} (h1 : (eval c D).run E = some obs) (h2 : ∀ i x, ob i = some x → obs[i]? = some x) (h3 : (t.ev c ob).run E = some o) :
    ∃ got, (stamps c Hi (D ++ (t.flat D.length).1)).run E = some got ∧ (∀ a Y, o = some (.stamp a Y) → (a, Y) ∈ got) ∧
      Cost E (stamps c Hi (D ++ (t.flat D.length).1)) (((eval c D).log E).length + ((t.ev c ob).log E).length) := by
  obtain ⟨ext, a1, _, a3, _, a5⟩ := flat_ok t obs o h2 h3
  rw [show obs.length = D.length by simpa using from_len (obs := []) h1] at a1 a3
  simp only [stamps, eval_app, bind_assoc, Cost]
  rw [run_ok h1, run_ok a1, log_ok h1, log_ok a1, a3]
  exact ⟨_, rfl, fun a Y e => List.mem_filterMap.mpr ⟨_, a5 _ e, rfl⟩, by simp [pure, Pg.log]⟩
variable {K : HHost Hi} {v : View Hi} {bd : Nat → W} {Pos : W → Nat → Prop}
theorem part_mk (G : Fine E C) (hc : c.Ok) (L : HLaws c K E C v.arch v.st bd Pos) {e : Nat} {p : Nat × W × List W} {Y : W} {g : W → Bool}
    (h1 : ob p.1 = some (.stamp p.2.1 Y)) (h2 : Nm c E C .wd p.2.2 Y) (h3 : (e, p.2.1) ∈ Hi.seen v.st) :
    Mk c E C ob (piece c K v e p Y g) (fun z => ∃ A, z = some (.stamp (K.tip v.st e) A) ∧ Nm c E C .wd (p.2.2.filter g) A) (unit c v.arch + 2 ^ 22) := by
  have sub : ∀ g, 0 ∉ p.2.2.filter g ∧ (p.2.2.filter g).length ≤ c.room := fun g =>
    ⟨fun h => h2.2.1 (List.mem_filter.mp h).1, Nat.le_trans (List.length_filter_le ..) h2.2.2⟩
  have pm := List.filter_append_perm g p.2.2
  simp only [piece]
  refine ((L.lift ob (.stamp · Y) _ e _ 0 (fun _ _ _ => rfl) (L.seen _ _ h3).1 (Tot.pure ⟨rfl, by simp [Tr.ev, h1], by simp only [Tr.ev, h1]; exact .pure⟩)).node .nil (k := 2 ^ 22)
    (R := fun z => ∃ A, z = .stamp (K.tip v.st e) A ∧ Nm c E C .wd (p.2.2.filter g) A) fun _ _ hx hy => ?_).mono fun _ ⟨_, a, _, b, d⟩ => ⟨_, b ▸ a, d⟩
  subst hx hy
  simp only [bind_assoc, pure_bind]
  refine sets_ hc (sub g).1 (sub g).2 fun A hA => (nm_mk hc (sub _).1 (sub _).2).then fun D _ hD => ?_
  simp only [step]
  exact (same_nm G hc [(Y, _)] [(A, _), (D, _)] [] (by simpa using ⟨h2, hA, hD⟩) (by simp) (by simpa using pm.symm)
    (by have := pm.length_eq; have := h2.2.2; simp at *; omega)).then (fun _ _ _ => .pure ⟨A, rfl, hA⟩) (by simp)
theorem budget_eq (h1 : v.arch.length = v.ch.len) : budget c v = 128 * unit c v.arch := by
  rw [budget, unit, h1, show c.cb + c.cd + 19 = c.cb + c.cd + 12 + 7 from rfl, Nat.pow_add _ _ 7, Nat.mul_right_comm, Nat.mul_comm]
theorem join_ok (hm : Comm) (hc : c.Ok) {ser : Tx → Str} {Lg : List Ev} (hl : v.arch.length = v.ch.len)
    (hL : ∀ X, Fine E (CL X) → Lg ⊆ X → ∃ bd Pos, HLaws c K E (CL X) v.arch v.st bd Pos) (D e p q k) :
    Then E Lg (two c v D e p q k) (joined c (host c K ser) v D e p q k) (2 * budget c v) := by
  have fact : (two c v D e p q k).run E = some () → ∃ obs Yk Y Z, (eval c D).run E = some obs ∧ Ok E (fun _ => True) (name c .wd k) Yk ∧
      ((eval c D).log E).length + ((name c .wd k).log E).length ≤ ((two c v D e p q k).log E).length ∧ k ⊆ p.2.2 ++ q.2.2 ∧
      (obs[p.1]? = some (.stamp p.2.1 Y) ∧ Ok E (fun _ => True) (name c .wd p.2.2) Y ∧ (e, p.2.1) ∈ Hi.seen v.st) ∧
      (obs[q.1]? = some (.stamp q.2.1 Z) ∧ Ok E (fun _ => True) (name c .wd q.2.2) Z ∧ (e, q.2.1) ∈ Hi.seen v.st) := fun h => by
    obtain ⟨obs, a1, h, e1⟩ := run_len h
    obtain ⟨Yk, a2, h, e2⟩ := run_len h
    have h := ok_true.mpr h
    simp only [List.mapM_cons, List.mapM_nil, ok_bind, ok_need] at h
    obtain ⟨_, ⟨_, a3, _, ⟨_, a4, _⟩, _⟩, a5⟩ := h
    have one : ∀ (u : Nat × W × List W) (r : Unit), Ok E (fun _ => True) (match obs[u.1]? with
        | some (Obj.stamp a Y) => do need (a = u.2.1 ∧ Y = (← name c .wd u.2.2) ∧ (e, a) ∈ Hi.seen v.st) | _ => .fail) r →
        ∃ Y, obs[u.1]? = some (.stamp u.2.1 Y) ∧ Ok E (fun _ => True) (name c .wd u.2.2) Y ∧ (e, u.2.1) ∈ Hi.seen v.st := fun u r h => by
      split at h
      · simp only [ok_bind, ok_need] at h; obtain ⟨_, h, rfl, rfl, h'⟩ := h; exact ⟨_, ‹_›, h, h'⟩
      · simp at h
    obtain ⟨Y, hY⟩ := one p _ a3
    obtain ⟨Z, hZ⟩ := one q _ a4
    exact ⟨obs, Yk, Y, Z, a1, ok_true.mpr a2, by unfold two; omega, a5, hY, hZ⟩
  have sub : ∀ {obs : List (Obj Hi)} {Y Z}, obs[p.1]? = some (.stamp p.2.1 Y) → obs[q.1]? = some (.stamp q.2.1 Z) → ∀ i x, olds p q Y Z i = some x → obs[i]? = some x :=
    fun a b i x h => by unfold olds at h; split at h; (· subst_vars; exact a.trans h); split at h; (· subst_vars; exact b.trans h); cases h
  refine then_of hm (Nat.le_refl _) (fun h y hy hN => ?_) fun h X G hX _ => ?_
  · obtain ⟨obs, Yk, Y, Z, a1, a2, a3, _, ⟨b1, b2, _⟩, c1, c2, _⟩ := fact h
    obtain ⟨_, d1, hy, e1⟩ := run_len hy
    obtain ⟨_, d2, hy, e2⟩ := run_len hy
    obtain ⟨d, _, hy, e3⟩ := run_len hy
    obtain ⟨o, d4, hy, e4⟩ := run_len hy
    cases hy; cases d1.symm.trans (name_op b2).1.1; cases d2.symm.trans (name_op c2).1.1
    obtain ⟨got, _, _, g3⟩ := stamps_ok a1 (sub b1 c1) d4
    refine (g3.bind fun _ _ => c_self.bind fun _ _ => .need).le ?_
    unfold Cost join0 at hN; dsimp only at hN e1 e2 e3 e4; omega
  · obtain ⟨obs, Yk, Y, Z, a1, a2, _, a4, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := fact h
    obtain ⟨bd, Pos, L⟩ := hL X G hX
    obtain ⟨k1, _, k2, k3, k4⟩ := name_op a2
    obtain ⟨p1, _, p2, p3, p4⟩ := name_op b2
    obtain ⟨q1, _, q2, q3, q4⟩ := name_op c2
    have u := unit_ge (c := c) v.arch
    rw [budget_eq hl]; unfold join0
    refine (nm_mk hc p3 p4).then fun _ _ hY => (nm_mk hc q3 q4).then fun _ _ hZ => ?_
    cases hY.1.fn p1; cases hZ.1.fn q1
    have o2 : olds p q Y Z q.1 = some (Obj.stamp (Hi := Hi) q.2.1 Z) := by unfold olds; split; (· rename_i e; rw [← b1, ← c1, e]); simp
    have pm : (p.2.2.filter (fun x => decide (x ∈ k)) ++ q.2.2.filter fun x => decide (x ∈ k ∧ x ∉ p.2.2)).Perm k :=
      (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨(lt_nodup p2).sublist List.filter_sublist, (lt_nodup q2).sublist List.filter_sublist,
        fun a ha b hb e => by subst e; simp at ha hb; exact hb.2.2 ha.1⟩) (lt_nodup k2)).mpr fun a => by
        have := @a4 a; simp at this ⊢; grind
    have bd : ∀ U a, 3 * a ≤ U → U + a + (U + a) + a ≤ 3 * U := fun U a _ => by omega
    refine Tot.then (n := 3 * unit c v.arch) (((part_mk (ob := olds p q Y Z) G hc L (by simp [olds]) hY b3).node (part_mk G hc L o2 hZ c3) (k := 2 ^ 22)
      (R := (· = .stamp (K.tip v.st e) Yk)) fun _ _ hx hy => ?_).mono (fun _ h => h) (bd _ _ (by omega))) fun d _ ⟨⟨_, e1, e2⟩, d1, d2⟩ => d1.k_ d2 (.pure ?_)
    · obtain ⟨A, rfl, hA⟩ := hx
      obtain ⟨A', rfl, hA'⟩ := hy
      simp only [bind_assoc, pure_bind]
      refine sets_ hc k3 k4 fun A2 h2 => (nm_mk hc (o := []) (by simp) (Nat.zero_le _)).then fun D _ hD => ?_
      simp only [step]
      exact Tot.need_ trivial <| (same_nm G hc [(A, _), (A', _)] [(A2, _), (D, _)] [] (by simpa using ⟨hA, by simpa using hA', h2, hD⟩) (by simp) (by simpa using pm)
        (by simp; omega)).then (fun _ _ _ => .pure (by rw [h2.1.fn k1])) (by simp)
    · obtain ⟨got, g1, g2, _⟩ := stamps_ok a1 (sub b1 c1) d1.1
      rw [run_ok g1, run_ok a2.1]
      exact ok_true.mp (ok_need.mpr ⟨_, g2 _ _ (e2 ▸ e1), rfl, (L.seen _ _ b3).2⟩)
end PrimeDesign
