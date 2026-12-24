import SharedAccounts.GateScene
/-! Instance of gate_end and of gate_dated (both premises), gate_ready. -/
namespace LedgerRules.Safe.GateInstances
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo LedgerRules.Safe.SetupScenes List
variable {s : Sc} {J : Jn Nat} {f : Fp Nat} {D : List (Call Nat)} {iss : Nat → List (Card Nat)}
theorem jn {d y} (r : gateRelease o (E0 d) d (aJ s d) 1 (.join (Jd J d) tx0) = some y) (t : y.tags.map (·.1) = [cdd J d]) (sm : Small (cdd J d))
    (u : cardC o 2 d ((Jt J d).card o P0 KL 2 d) ++ jnC o P0 2 ((Jt J d).fill o P0 KL d) ⊆ D) : GateRun.Ok FF D 3 2 250 xm KL (fun _ => 0) iss ⟨d, aJ s d, 1, .join (Jd J d) tx0, y⟩ :=
  ⟨r, fun _ _ => ⟨(append_subset.1 u).1, sm, (append_subset.1 u).2⟩, ⟨law d, rows d, rfl, rfl, rfl⟩,
    fun x q e => (by rw [mem_singleton.1 (t ▸ mem_map_of_mem q : x.1 ∈ [cdd J d])] at e; cases e), nofun⟩
theorem fn {d y} (r : gateRelease o (E0 d) d (aF d) 1 (.found f.q f.b f.nk ([], [])) = some y) (t : y.tags = []) (sm : Small (cdd J d)) (i : ¬ TagForged o 2 iss d (cdd J d))
    (e : ∀ u, opn o 2 xm (findKey o d) f.q.hd = some u → u.card o KL 2 d = cdd J d)
    (k : (opn o 2 xm (findKey o d) f.q.hd).toList.flatMap (Fp.calls FF 2 KL ⟨0, d, f.q, f.b, f.nk⟩) ⊆ D) : GateRun.Ok FF D 3 2 250 xm KL (fun _ => 0) iss ⟨d, aF d, 1, .found f.q f.b f.nk ([], []), y⟩ :=
  ⟨r, fun _ _ u q => ⟨fun _ a => k (mem_flatMap.2 ⟨u, Option.mem_toList.2 q, a⟩), (e u q).symm ▸ sm⟩, ⟨law d, rows d, rfl, rfl, rfl⟩,
    fun x q => (by rw [show Rep.tags y = [] from t] at q; cases q), fun k q => by obtain ⟨u, q1, rfl⟩ := Option.map_eq_some_iff.1 q; exact (e u q1).symm ▸ i⟩
theorem sn {d x en tx k p ct vf mk0 e pt a pk fp} (r : gateRelease o (E0 d) d a 1 (.shw x en tx k p ct vf mk0 e pt) = some (.adr pk fp)) (i : ¬ TagForged o 2 iss d x) :
    GateRun.Ok FF D 3 2 250 xm KL (fun _ => 0) iss ⟨d, a, 1, .shw x en tx k p ct vf mk0 e pt, .adr pk fp⟩ :=
  ⟨r, fun _ _ => trivial, ⟨law d, rows d, rfl, rfl, rfl⟩, nofun, fun k q => by cases q; exact i⟩
theorem unf {G : List (GateRun E0)} {g x} (m : g ∈ G) (t : g.y.tags.map (·.1) = [x]) : ¬ TagForged o 2 (issOf G) g.sd x :=
  fun q => q (mem_map_of_mem (mem_flatMap.2 ⟨g, mem_filter.2 ⟨m, beq_self_eq_true _⟩, t ▸ .head _⟩))
theorem adr_of {y pk fp} (h : isAdr pk fp y = true) : y = .adr pk fp := by
  cases y <;> simp only [isAdr, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
  rw [h.1, h.2]
theorem m_of {y} (h : isM s y = true) : y = yM s := by
  cases y <;> simp only [isM, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
  rw [h.2, @eq_of_beq (List (Nat × Nat) × Nat) _ _ _ _ h.1]; rfl
theorem mn (r : gateRelease o (E0 11) 11 aM 1 (kM s f) = some (yM s)) (i : ¬ TagForged o 2 iss 11 s.x) (u : devC NS.sc (s.x.avk o 2 11) f.q ⊆ D ∧ cardC o 2 11 s.x ⊆ D ∧ Small s.x) :
    GateRun.Ok FF D 3 2 250 xm KL (fun _ => 0) iss ⟨11, aM, 1, kM s f, yM s⟩ :=
  ⟨r, fun _ _ _ _ _ a b => by cases a; cases b; exact u, ⟨law 11, rows 11, rfl, rfl, rfl⟩, nofun, fun k q => by cases q; exact i⟩
attribute [local irreducible] mix gateRelease Paid cdd opn GateRun.Ok TagForged Jt fpS Fp.calls cardC jnC End devC
theorem inst_gate_end : ∃ (s : Sc) (D : _) (G : List (GateRun E0)), G.length = 6 ∧ (∀ g ∈ G, g.Ok FF D 3 2 250 xm KL (fun _ => 0) (issOf G)) ∧ ∃ z ∈ s.Z, s.n.cm o ∈ z.b.leaves ∧
    (∃ Lf, Of G Lf ∧ Paid FF D 3 2 xm KL s.Z (issOf G) 1 (· ∈ s.bad) Lf 11 s.x s.n.pk 1 z) ∧
    ∀ n ∈ [2, z.t, 2], ∃ Lf R b, b.t < n ∧ End FF D 2 xm KL s.Z (issOf G) (· ∈ s.bad) Lf R b := by
  obtain ⟨⟨s, J, f⟩, -, h⟩ := (Option.any_eq_true _ _).mp sSeats_ok
  simp only [allSeats, seat, Sc.sl, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq, contains_iff_mem, Option.any_eq_true, Option.all_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p, ⟨⟨⟨⟨_, sm⟩, _⟩, _⟩, ex⟩, l2⟩, ⟨⟨_, vv⟩, pl⟩, rt⟩, z, mz, ⟨⟨lt, ho⟩, pd⟩, pk⟩, ⟨⟨j1, rj1, tj1, pj1⟩, f1, rf1, tf1, pf1⟩, ⟨m1, s1⟩, o1⟩, ⟨⟨j2, rj2, tj2, pj2⟩, f2, rf2, tf2, pf2⟩, ⟨m2, s2⟩, o2⟩,
    y, ry, ia⟩, ec, lg⟩, ⟨n, ym, rm, im⟩, sg⟩ := h
  have w := world p n
  rw [adr_of ia] at ry; rw [m_of im] at rm
  have bD : s.B ⊆ s.D ++ extra s f := fun _ a => mem_append_left _ (mem_append_left _ (mem_append_right _ a))
  simp only [Sc.B, append_subset] at bD
  obtain ⟨⟨⟨⟨⟨⟨_, b2⟩, _⟩, _⟩, b5⟩, b6⟩, _⟩ := bD
  have xD : extra s f ⊆ s.D ++ extra s f := subset_append_right ..
  generalize hD : s.D ++ extra s f = D at b2 b5 b6 xD
  simp only [extra, Sc.E, append_subset, cons_subset, flatMap_cons] at xD
  obtain ⟨⟨⟨fm, dm⟩, fc, _⟩, x1, x2, _⟩ := xD
  obtain ⟨G, hG⟩ : ∃ G : List (GateRun E0), G = [⟨11, aJ s 11, 1, .join (Jd J 11) tx0, j1⟩, ⟨12, aJ s 12, 1, .join (Jd J 12) tx0, j2⟩, ⟨11, aF 11, 1, .found f.q f.b f.nk ([], []), f1⟩,
    ⟨12, aF 12, 1, .found f.q f.b f.nk ([], []), f2⟩, ⟨11, aS, 1, .shw s.x s.en tx0 1 2 15 s.vf s.mk0 s.e s.pt, .adr s.pk (fpS o P0 250 s.pk 1 s.X0)⟩, ⟨11, aM, 1, kM s f, yM s⟩] := ⟨_, rfl⟩
  have i1 : ¬ TagForged o 2 (issOf G) 11 (cdd J 11) := unf (g := ⟨11, aJ s 11, 1, .join (Jd J 11) tx0, j1⟩) (by rw [hG]; exact .head _) tj1
  have i2 : ¬ TagForged o 2 (issOf G) 12 (cdd J 12) := unf (g := ⟨12, aJ s 12, 1, .join (Jd J 12) tx0, j2⟩) (by rw [hG]; exact .tail _ (.head _)) tj2
  have ok : ∀ g ∈ G, g.Ok FF D 3 2 250 xm KL (fun _ => 0) (issOf G) := by
    generalize issOf G = iss at i1 i2
    rw [hG]
    exact forall_mem_cons.2 ⟨jn rj1 tj1 s1 fun _ a => b2 (mem_flatMap.2 ⟨_, m1, a⟩), forall_mem_cons.2 ⟨jn rj2 tj2 s2 fun _ a => b2 (mem_flatMap.2 ⟨_, m2, a⟩),
      forall_mem_cons.2 ⟨fn rf1 tf1 s1 i1 o1 x1, forall_mem_cons.2 ⟨fn rf2 tf2 s2 i2 o2 x2, forall_mem_cons.2 ⟨sn ry (by rw [← ec]; exact i1),
      forall_mem_cons.2 ⟨mn rm (by rw [← ec]; exact i1) ⟨dm, (append_subset.1 (append_subset.1 (cons_subset.1 b5).2).1).1, sm⟩, fun _ q => absurd q not_mem_nil⟩⟩⟩⟩⟩⟩
  have hv : VerLists (· ∈ s.bad) s.Lg s.Lf = fun x => x.1 ∈ s.bad ∨ ∃ g ∈ G, x ∈ g.y.pool := funext fun x => propext (or_congr_right (by
    obtain ⟨a, b, e⟩ := length_eq_two.1 l2
    rw [e] at pf1 pf2
    have a1 : a.2 = f1.pool := Option.some.inj pf1
    have a2 : b.2 = f2.pool := Option.some.inj pf2
    simp only [hG, lg, e, exists_mem_cons_iff, pj1, pj2, a1, a2, not_mem_nil, false_and, exists_false, false_or, or_false]
    exact (or_congr_right (or_iff_left (show ¬ (x ∈ [] ∨ x ∈ []) from fun q => q.elim not_mem_nil not_mem_nil))).symm))
  have H := w.H; have c := w.c
  rw [hv] at H; rw [hD] at H c
  have dt {n} (q) := (gate_dated (g := ⟨11, aM, 1, kM s f, yM s⟩) c (by decide) ok H (by rw [hG]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) rfl rfl rfl rfl sg rfl ⟨b5, sm⟩ rfl
    (show (250, [o.H 77 [s.x.vr], (val o).n 1, (val o).climb DomainTagNumber.nd (HS.Nf (val o) s.mk0 s.e) s.pt]) ∈ D from ex ▸ fm) fm (n := n) q).2
  have h2 := ho; simp only [hostOkPast, Bool.and_eq_true] at h2
  refine ⟨s, D, G, by rw [hG]; rfl, ok, z, mz, pd, pk ▸ gate_end (g := ⟨11, aS, 1, .shw s.x s.en tx0 1 2 15 s.vf s.mk0 s.e s.pt, .adr s.pk (fpS o P0 250 s.pk 1 s.X0)⟩) c (by decide) ok H
    (by rw [hG]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl rfl ⟨b5, sm⟩ rfl (ex ▸ fc) fc mz lt ho b6, forall_mem_cons.2 ⟨?_, forall_mem_cons.2 ⟨?_, forall_mem_cons.2 ⟨?_, nofun⟩⟩⟩⟩
  · obtain ⟨Lf, _, _, _, _, b, u⟩ := dt (.inl rt); exact ⟨Lf, _, b, u⟩
  · obtain ⟨Lf, _, _, _, _, b, u⟩ := dt (.inr ⟨z, mz, rfl, 0, lt, _, _, _, h2.1.1, b6⟩); exact ⟨Lf, _, b, u⟩
  · obtain ⟨_, Lf, _, _, _, _, b, u⟩ := gate_ready (g := ⟨11, aM, 1, kM s f, yM s⟩) c (by decide) ok H (by rw [hG]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) rfl rfl rfl sg ⟨b5, sm⟩ vv pl (ex.symm.trans rt)
    exact ⟨Lf, _, b, u⟩
end LedgerRules.Safe.GateInstances
#print axioms LedgerRules.Safe.GateInstances.inst_gate_end
