import WalkPrivacy.PlanForm
/-! stray_form on a clean list. -/
namespace WalkPrivacy
open PrunedLedger
variable {U : ℕ} {P : Params} {S : Scheme ℕ} {s : Bool} {E : Env U ℕ} {R : Rec U} {h : Hon U ℕ} {W : WForm}
theorem Iv.open_out (i : Iv P s E R h) {p j x} (o : R.plain s (.out p j) = some x) :
    ∃ e ∈ h.plans, e.out E j = some x := by
  unfold Rec.plain at o
  split at o <;> cases o
  rename_i a v b c q
  obtain ⟨x, hx, q⟩ := Option.bind_eq_some_iff.1 q
  obtain ⟨y, hy, q⟩ := Option.map_eq_some_iff.1 q
  unfold Rec.made at q
  split at q
  swap; · cases (Note.mk.inj q).2.2.1
  rename_i o f
  have g : o.p = p ∧ o.i.map (· s) = some j := by simpa using List.find?_some f
  obtain ⟨e, m, N, n, k1, k2⟩ := i.opd o (List.mem_of_find?_eq_some f)
  rw [g.1] at m; rw [g.2] at n
  simp only [Note.mk.injEq, Sy.w.injEq] at q
  have d : e.q.outs[j]? = some (y.1.get E, y.2) := by simp [(i.ent p x e hx m).2.1, hy]
  refine ⟨e, List.mem_of_getElem? m, ?_⟩
  simp only [noteOf, Entry.out, d, Option.map_some, Option.some.injEq] at n ⊢
  rw [i.pk_w q.1, ← q.2.1, ← q.2.2.1, ← q.2.2.2, k1, k2, ← n]

theorem clean_core (hP : P.Ok) (i : Iv P s E R h) (r : ValidForm P E.H W) (ws : W.WitS P E.H S)
    (b : ∀ x ∈ R.plans, (x s).2.1.id ≠ 0 → W.eff.id = (x s).2.1.id → R.Released W.toForm)
    (c : Clean E.H (calls P E h R s W)) (nf : ∀ a, NoForgery E.H S (signed P E h R) (E.K a).avk W) :
    ((∃ v ∈ words W.toForm, Seen R s v ∨ OpenCm E.H R s v) → R.Released W.toForm) ∧ ¬ Unlike P E h R W.toForm := by
  obtain ⟨G, hG, a⟩ := transfer c
  simp only [calls, WForm.calls, ag_append, ag_flat] at a
  obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6, a7⟩ := a
  have r' := r.loc a1
  have f := WForm.locV a1
  have l := WForm.locS (P := P) (S := S) f.tx a2
  have rl := fun x m => Run.loc (a3 x m)
  have sg : ∀ x ∈ signed P E h R, x.Ok P E.H ∧ ∃ y ∈ R.rels, y.2.eff = x.eff := fun x m => by
    obtain ⟨y, my, q⟩ := List.mem_filterMap.1 m
    obtain ⟨e, me, -, -, k, -⟩ := i.rel y my
    rw [me] at q; cases q
    exact ⟨plan_device hP (i.ok e (List.mem_of_getElem? me)), y, my, k⟩
  have own : ∀ a k N N', G .ak [(E.K a).avk, (E.K a).β k] = E.H .ak [(E.K a).avk, (E.K a).β k] → N' ∈ W.ins →
      N'.pk G = ((E.K a).full E.H k N).pk G → R.Released W.toForm := fun a k N N' g m e => by
    obtain ⟨x, mx, q⟩ := was_signed hP hG r' (l.1.2 ws) (fun x m => (rl x m).ok.2 (sg x m).1)
      ((l.2 _ _ rl).2 (nf a)) (β := (E.K a).β k) (N := (E.K a).full E.H k N) g.symm m e
    obtain ⟨y, my, k⟩ := (sg x mx).2
    exact ⟨y, my, by rw [k, q]⟩
  have sh : ∀ e ∈ h.plans, ∀ ep fee, ep ≤ e.q.eb → fee ≤ e.q.cap → pf P E e ep fee ∈ planForms P E h R →
      ∀ v ∈ words W.toForm, v ∈ words (pf P E e ep fee).toForm → R.Released W.toForm := fun e m ep fee x y z v u u' => by
    rcases share hP hG ((pf_ring hP (i.ok e m) x y).loc (a4 _ z)) r' u' u with ⟨N, n, N', n', q⟩ | q
    · obtain ⟨x, mx, rfl⟩ := pf_ins hP n
      exact own _ _ _ _ (a5 e m (.ak, _) (List.mem_append_left _ (List.mem_map_of_mem mx))) n' q
    · obtain ⟨p, m⟩ := List.mem_iff_getElem?.1 m
      have hx := List.getElem?_eq_getElem (i.len ▸ (List.getElem?_eq_some_iff.1 m).1 : p < R.plans.length)
      have k := (i.ent p _ e hx m).1
      exact b _ (List.mem_of_getElem? hx) (k ▸ q.1) (q.2.symm.trans k)
  have s0 := fun e m => sh e m 0 0 (Nat.zero_le _) (Nat.zero_le _) (List.mem_append_left _ (List.mem_map_of_mem m))
  have pr : ∀ y ∈ R.rels, ∀ e, h.plans[y.1]? = some e → pf P E e y.2.e y.2.fee ∈ planForms P E h R := fun y m e q =>
    List.mem_append_right _ (List.mem_filterMap.2 ⟨y, m, by rw [q]; rfl⟩)
  have s1 : ∀ y ∈ R.rels, ∀ v ∈ words W.toForm, v ∈ words y.2 → R.Released W.toForm := fun y m v u u' => by
    obtain ⟨e, me, k1, k2, k3, k4, k5⟩ := i.rel y m
    exact sh e (List.mem_of_getElem? me) _ _ k1 k2 (pr y m e me) v u (by
      rw [words, Form.shows, k3, k4, k5] at u'; exact u')
  constructor
  · rintro ⟨v, u, ((q | ⟨y, m, q⟩) | ⟨y, m, q⟩ | ⟨o, m, q⟩ | ⟨x, m, ⟨a, k, q⟩, rfl⟩) | ⟨p, j, x, q, rfl⟩⟩
    · obtain ⟨x, m, -, rfl⟩ := i.nfs v q
      rw [← (Keys.loc (a6 x m)).2.2.nf _ (.head _)] at u
      obtain ⟨N', n', q⟩ := r'.nf hP hG u
      exact own _ _ _ _ (a6 x m (.ak, _) (.head _)) n' q
    · exact s1 y m v u (List.mem_append_right _ q)
    · exact s1 y m v u (List.mem_append_left _ q)
    · obtain ⟨e, me, N, n, k1, k2⟩ := i.opd o m
      have me := List.mem_of_getElem? me
      obtain ⟨g1, x, g2, g3⟩ := pf_psi (ep := 0) (fee := 0) hP (i.ok e me) n
      rcases q with rfl | rfl
      · exact s0 e me _ u (k1 ▸ g1)
      · rw [k2, g2, ← a5 e me _ g3] at u; exact absurd u (r'.not_tag hP hG (.inl rfl))
    · have := a7 x m; rw [q] at this
      rw [(i.pks x m a k q).trans (this _ (.head _)).symm] at u
      exact absurd u (r'.not_tag hP hG (.inr rfl))
    · obtain ⟨e, me, o⟩ := i.open_out q
      exact s0 e me _ u (pf_out hP o).1
  · rintro ⟨y, m, t, n⟩
    obtain ⟨e, me, k1, k2, k3, -⟩ := i.rel y m
    have ok := i.ok e (List.mem_of_getElem? me)
    have x := a4 _ (pr y m e me)
    rw [i.tx, k3] at t
    obtain ⟨q1, q2, q3, q4⟩ := same_tx hP hG ((pf_ring hP ok k1 k2).loc x) r'
      ((WForm.locV x).tx.trans (t.trans f.tx.symm))
    have la := r.ringOnly.last hP
    have lp := pf_last (E := E) (ep := y.2.e) (fee := y.2.fee) (Req.c_pos hP ok)
    refine n ⟨q1.symm.trans k3.symm, e, me, by have := lp.2; omega, ?_⟩
    rw [Entry.terms, pf_racts (ep := y.2.e) (fee := y.2.fee), q2, ← r.ringOnly.pairs' hP, la.2.2.2, WForm.change, ← q3, ← q4,
      lp.1, lp.2, ← q1, pf_c]
    rfl
end WalkPrivacy
