import LinkProofs.TicksClimbs
import LinkProofs.HeaderObjects
/-! Ranges and identities. -/
set_option maxRecDepth 8000
namespace PrimeDesign.CircuitLink
attribute [local irreducible] swap Dv.val ev
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
theorem id_ok {t : K} (ht : t ≠ 0 := by decide) : Rule.Sound (r1 t out) := fun _ _ _ _ _ _ _ _ w _ hl _ => (out_ok w.toOk).mono fun _ e => e ▸ (hl ht).2
theorem rangeOut_ok (o : X.Ok y) {h} {x : Dv} (r : RI base.A (x.val y)) (d : Der E C base (.range (x.w y))) : Sp (rangeOut X h x) fun _ => Has E C base (h.val y) :=
  (out_ok o).mono fun _ e => e ▸ ⟨fit0 (ev_k o 17), fun _ => r, by rw [o17 (ev_k o 17)]; exact d⟩
theorem seg_hd (w : Wd X y E C) {x : Hd} {o} (t : x.t = 8) (f : x.Fit) (c : Cl X y .rl x.words o) : Ok E C x.obj.leaf (swap o) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (fit8 t).mp f
  have e : x.obj = .seg (swap x.a) x.i.toNat x.j.toNat (swap x.b) (swap x.c) := by unfold Hd.obj; rw [t]; rfl
  have := c.hs w ((fr_rl8 x.i x.j (swap x.a) (swap x.b) (swap x.c)).trans (by rw [Hd.words, t, h3, h4, h5, swap_swap, swap_swap, swap_swap]))
  rw [e]
  exact ok_bind.mpr ⟨_, ok_pure.mpr rfl, ok_bind.mpr ⟨(), ok_need.mpr (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by simp⟩), ok_h.mpr this⟩⟩
theorem hd_words (x : HF) : x.hd.map (·.val y) = (x.val y).words := by simp only [HF.hd, HF.val, Hd.words, List.map_cons, List.map_nil]; rw [Dv.val]
theorem rl_raw (R : Raw X y base.A) {x : Hd} {o} (c : Cl X y .rl x.words o) : base.A .rl x.words o := R.cl (by decide) (List.cons_ne_nil _ _) (by simp [Hd.words]) c
theorem rangeStart_ok : Rule.Sound (r1 8 rangeStart) := fun X y E C base l _ o w R hl _ => by
  obtain ⟨t, f, _, d⟩ := hl (by decide)
  refine (h1_cl w.toOk).bind fun x c => ?_
  rw [hd_words] at c
  exact rangeOut_ok w.toOk (.leaf t f (rl_raw R c)) (.n1 .rangeStart d (ok_bind.mpr ⟨_, seg_hd w t f c, ok_pure.mpr rfl⟩))
theorem rangeJoin_ok : Rule.Sound ⟨17, 17, rangeJoin⟩ := fun X y E C base l r o w R hl hr => by
  obtain ⟨t, _, a, d⟩ := hl (by decide)
  obtain ⟨t', _, a', d'⟩ := hr (by decide)
  rw [o17 t] at d; rw [o17 t'] at d'
  exact (h1_cl w.toOk).bind fun x c => rangeOut_ok w.toOk (.node (a t) (a' t') (R.cl (by decide) (by simp) (by simp) c))
    (.n2 .rangeJoin d d' (ok_bind.mpr ⟨_, ok_h.mpr (c.w w), ok_pure.mpr rfl⟩))
theorem rangeEmpty_ok : Rule.Sound (r0 (rangeOut · · d0)) := fun X y E C base _ _ o w _ _ _ =>
  rangeOut_ok w.toOk (val_d0 (y := y) ▸ .zero) (by rw [Dv.w, val_d0, swap_zero]; exact .n0 .rangeEmpty (ok_pure.mpr rfl))
theorem rangeSub_ok : Rule.Sound (r1 17 rangeSub) := fun X y E C base l _ o w R hl _ => by
  obtain ⟨t, _, a, d⟩ := hl (by decide)
  rw [o17 t] at d
  refine (hh_ok w.toOk).bind ?_
  rintro ⟨q, v⟩ ⟨⟨p, _, (rfl : q = _), u, _, rfl, rfl⟩, c⟩
  refine (eqd_ok w.toOk).bind fun _ e => (gate_ok w.toOk (x := p.add u)).bind fun g hg => ?_
  have k := RI.kids R (show RI base.A (v.val y) from (show v.val y = _ from e) ▸ a t) c
  have s : ∀ b, Der E C base (.range (if b = true then u.w y else p.w y)) := fun b =>
    .n1 (.rangeSub _ _ b) d (ok_bind.mpr ⟨_, ok_h.mpr (c.w w), ok_bind.mpr ⟨(), ok_need.mpr (congrArg swap e.symm), ok_pure.mpr rfl⟩⟩)
  rcases hg with ⟨_, h⟩ | ⟨_, h⟩
  · have h : (p.add g.2).val y = p.val y := by rw [val_add, h, xz]
    exact rangeOut_ok w.toOk (x := p.add g.2) (h ▸ k.1) (by rw [Dv.w, h]; exact s false)
  · have h : (p.add g.2).val y = u.val y := by rw [val_add, h, val_add, ← BitVec.xor_assoc, xs, zx]
    exact rangeOut_ok w.toOk (x := p.add g.2) (h ▸ k.2) (by rw [Dv.w, h]; exact s true)
theorem words_inj {x u : Hd} (h : x.words = u.words) : x = u := by
  cases x; cases u; simp only [Hd.words, List.cons.injEq] at h
  obtain ⟨h, rfl, rfl, rfl, rfl, rfl, _⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := w4_inj h; rfl
theorem rangeOpen_ok : Rule.Sound (r1 17 rangeOpen) := fun X y E C base l _ o w R hl _ => by
  obtain ⟨t, _, a, d⟩ := hl (by decide)
  rw [o17 t] at d
  refine (h1_cl w.toOk).bind fun x c => (up_path w.toOk).bind fun r ⟨p, h1, _, h2, h3⟩ => (eqd_ok w.toOk).mono fun _ e => ?_
  rw [hd_words] at c
  have k := RI.path R h2 (h3 ▸ e ▸ a t)
  obtain ⟨i, s, h4, h5⟩ := path_any w (fun _ _ => fr_words rfl) h2
  have c' := rl_raw R c
  generalize x.val y = v at *
  cases k with
  | zero => exact (R.nz c').elim
  | node _ _ b => cases (R.inj c' b).1
  | leaf u f b =>
    cases words_inj (R.inj c' b).2
    exact ⟨f, deep0 u, .n1 (.rangeOpen _ i s) d (ok_bind.mpr ⟨_, seg_hd w u f c, ok_bind.mpr ⟨_, h5, ok_bind.mpr ⟨(), ok_need.mpr ⟨by omega, by rw [← h3, e]; rfl⟩, ok_pure.mpr rfl⟩⟩⟩)⟩
end PrimeDesign.CircuitLink
