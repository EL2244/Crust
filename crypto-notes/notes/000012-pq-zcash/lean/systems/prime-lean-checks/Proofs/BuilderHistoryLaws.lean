import Proofs.BuilderInvariant
/-! The history with builders meets the laws. -/
namespace PrimeDesign.BuilderHist
variable {c : Cfg} {E : Env} {C : Ev → Prop} {B : List Blk}
theorem Back.trans {a e P Q} (h1 : Back c E C B a e P) (h2 : P ⊆ Q) : Back c E C B a e Q := let ⟨R, r, s⟩ := h1; ⟨R, r, fun _ u => h2 (s u)⟩
theorem Back.at {a e P l} (h1 : Back c E C B a e P) (h2 : ∀ x ∈ P, x.1 < l) : At c E C B a l e := let ⟨R, r, s⟩ := h1; ⟨R, r, fun x u => h2 x (s u)⟩
theorem small0 : Small ⟨0, 0⟩ := ⟨by decide, by decide⟩
theorem step_inv (G : Good E C) (hc : c.Ok) (N : Named c E C B) {w l r o} (hl : ∀ x ∈ l, Inv c E C B x) (hr : ∀ x ∈ r, Inv c E C B x)
    (h1 : Ok E C (step c w l r) o) : Inv c E C B o := by
  have := emax_lt (c := c)
  unfold step at h1
  split at h1 <;> (try simp only [ok_bind, ok_need, ok_pure, ok_fail, ok_h, exists_const] at h1) <;>
    simp only [Option.mem_def, Option.some.injEq, forall_eq', Inv] at hl hr
  · obtain ⟨a1, h2, M, h3, rfl⟩ := h1
    intro e P p
    obtain ⟨rfl, x, P0, rfl, q, _⟩ := p.inv_st G (fold_hs h2).1 (fold_hs h2).2
    refine ⟨⟨P0, q, List.subset_cons_self _ _⟩, _, (name_op h3).1, fun a ha => ?_⟩
    rw [(name_op h3).2.1] at ha; obtain rfl := List.mem_singleton.mp ha
    exact ⟨_, p, fun _ u => u⟩
  · obtain ⟨rfl, J, h2, rfl⟩ := h1
    intro e P p
    obtain ⟨⟨P0, q, s⟩, o, o1, o2⟩ := hr e P p
    obtain ⟨k, o', o1', o2'⟩ := hl e P0 q
    exact ⟨k.trans s, .join o' o, join_open.mpr ⟨_, o1', _, o1, join_hs h2⟩, fun a ha => (List.mem_append.mp ha).elim (fun u => (o2' a u).trans s) (o2 a)⟩
  · obtain ⟨a1, h2, rfl⟩ := h1; exact over_one G N h2
  · obtain ⟨a1, h2, J, h3, rfl⟩ := h1; exact over_join hl (over_one G N h2) (join_hs h3)
  · obtain ⟨_, rfl⟩ := h1; exact ⟨small0, hl.imp fun _ k => k.imp fun _ _ => trivial⟩
  · obtain ⟨_, a1, h2, rfl⟩ := h1; exact ⟨small0, over_one G N h2⟩
  · obtain ⟨_, S, h2, rfl⟩ := h1; exact ⟨small0, over_nil h2⟩
  · obtain ⟨⟨_, e2, rfl, e3⟩, J, h2, rfl⟩ := h1
    exact ⟨hl.1, over_join hl.2 (e2 ▸ e3 ▸ hr.2) (join_hs h2)⟩
  · exact halve_inv G hc ⟨hl.1, hl.2.imp fun _ k => k.soft⟩ h1
  · subst h1; exact hl _
  · exact close_inv G hc ⟨hl.1, hl.2.imp fun _ k => k.soft⟩ h1
  · obtain ⟨rfl, x, h2, y, h3, rfl⟩ := h1; exact ⟨hl.1, .leaf hl h2, .leaf hr h3⟩
  · obtain ⟨rfl, rfl⟩ := h1; exact ⟨hl.1, hl.2, hr.2⟩
  · obtain ⟨rfl, x, h2, rfl⟩ := h1; exact ⟨hl.1, .node (by simp [hl.2.1, hl.2.2, hr.2.1, hr.2.2]) h2⟩
  · obtain ⟨x, h2, rfl⟩ := h1; exact ⟨hl.1, .node (by simp [hl.2]) h2⟩
  · obtain ⟨_, x, h2, rfl⟩ := h1; exact ⟨hl.1, down_ok G hl.2 h2⟩
  · obtain ⟨_, h2, ⟨h3, h4, rfl⟩, rfl⟩ := h1; exact opn_ok G hl.2 h3 h4 h2
theorem lift_ok (G : Good E C) (hc : c.Ok) {o w a a' l e} (ho : ∀ x ∈ o, Inv c E C B x) (h1 : Ok E C (lift c o w a) a') (t : At c E C B a' l e) :
    At c E C B a l e := by
  obtain ⟨P, p, s⟩ := t
  unfold lift at h1
  split at h1 <;> (try simp only [ok_bind, ok_need, ok_pure, ok_fail, exists_const] at h1) <;>
    simp only [Option.mem_def, Option.some.injEq, forall_eq', Inv] at ho
  · obtain ⟨rfl, rfl⟩ := h1; exact (ho e P p).1.at s
  · obtain ⟨_, h2, rfl, rfl⟩ := h1
    obtain ⟨_, o, o1, o2⟩ := ho e P p
    exact (o2 _ (pth_mem G hc o1 h2)).at s
theorem born_okS (G : Good E C) (hc : c.Ok) (N : Named c E C B) {w cm e0 e a l e'} (h1 : Ok E C (born c w cm e0) (e, a)) (t : At c E C B a l e') :
    e = e' ∧ e ≤ e0 ∧ ∃ t, t < l ∧ c.ep t = e0 ∧ Filed B t cm := by
  have := emax_lt (c := c)
  obtain ⟨P, p, s⟩ := t
  unfold born at h1
  split at h1 <;> simp only [ok_bind, ok_need, ok_pure, ok_fail, ok_h, exists_const, Prod.mk.injEq] at h1
  obtain ⟨⟨h2, _⟩, n, h3, _, h4, rfl, rfl⟩ := h1
  obtain ⟨rfl, x, P0, rfl, q, r, e1, rfl⟩ := p.inv_st G h4 (by omega)
  have o := name_op (N x r)
  exact ⟨rfl, Nat.le_refl _, x.1, s x (List.mem_cons_self ..), e1, filed_iff.mpr ⟨x.2, r, o.2.1 ▸ pth_mem G hc o.1 h3⟩⟩
theorem absent_okS (G : Good E C) {o w x y l e'} (ho : ∀ x ∈ o, Inv c E C B x) (h1 : Ok E C (absent c o w x) y) (t : At c E C B y.hi l e') :
    e' = y.e + 1 ∧ At c E C B y.lo l y.e ∧ ∀ t, c.ep t = y.e → ¬ Filed B t x := by
  obtain ⟨P, p, s⟩ := t
  unfold absent at h1
  split at h1 <;> simp only [ok_bind, ok_need, ok_pure, ok_fail, exists_const] at h1
  simp only [Option.mem_def, Option.some.injEq, forall_eq', Inv] at ho
  obtain ⟨r, h2, _, h3, ⟨_, _, h4, h5, h6, rfl⟩, rfl⟩ := h1
  obtain ⟨e1, k, cs, c1, c2, _, c4⟩ := ho.2.2 _ P p
  refine ⟨e1, k.at s, fun t ht hf => h5 ?_⟩
  obtain ⟨z, z1, z2⟩ := filed_iff.mp hf
  obtain ⟨m1, m2⟩ := mem_nz.mp (c4 (t, z) z1 ht _ z2 h4)
  obtain ⟨m, m3, m4⟩ := List.mem_flatten.mp m1
  obtain ⟨i, hi⟩ := List.getElem?_of_mem m3
  have e2 := c2 (m, i) (List.mem_zipIdx_iff_getElem?.mpr hi) _ (mem_nz.mpr ⟨m4, m2⟩)
  obtain ⟨m', u, v⟩ := cell_path G c1 h6 h3
  rw [Nat.mod_eq_of_lt (spell_lt ..), e2, hi] at u
  cases u
  exact chunks_inj G v h2 ▸ m4
theorem member_okS (G : Good E C) {o w x y l e'} (ho : ∀ x ∈ o, Inv c E C B x) (h1 : Ok E C (member c o w x) y) (t : At c E C B y.hi l e') :
    e' = y.e + 1 ∧ At c E C B y.lo l y.e ∧ ∃ t, t < l ∧ c.ep t = y.e ∧ Filed B t x := by
  obtain ⟨P, p, s⟩ := t
  unfold member at h1
  split at h1 <;> simp only [ok_bind, ok_need, ok_pure, ok_fail, exists_const] at h1
  simp only [Option.mem_def, Option.some.injEq, forall_eq', Inv] at ho
  obtain ⟨r, h2, _, h3, ⟨h4, h5, rfl⟩, rfl⟩ := h1
  obtain ⟨e1, k, cs, c1, _, c3, _⟩ := ho.2.2 _ P p
  obtain ⟨m, u, v⟩ := cell_path G c1 h5 h3
  obtain ⟨m1, m2⟩ := mem_nz.mp (chunks_root G (h4 ▸ v) h2)
  obtain ⟨z, z1, z2, z3, z4⟩ := c3 _ (mem_nz.mpr ⟨List.mem_flatten.mpr ⟨m, List.mem_of_getElem? u, m1⟩, m2⟩)
  exact ⟨e1, k.at s, z.1, s z z1, z3, filed_iff.mpr ⟨z.2, z2, z4⟩⟩
end BuilderHist
open BuilderHist in
theorem histBuilder_ok (c : Cfg) (hc : c.Ok) : HistOK c (histBuilder c) := fun E C G B _ r => ⟨At c E C B, Inv c E C B,
  { adm := fun l s e a hl q hs => by
      have := (run_pos (B := B) q (List.take_prefix _ _)).2 (e, a) hs
      rwa [List.length_take, Nat.min_eq_left hl] at this
    step := fun _ _ _ _ hl hr h1 => step_inv G hc (run_name r) hl hr h1
    lift := fun _ _ _ _ _ _ ho h1 t => lift_ok G hc ho h1 t
    born := fun _ _ _ _ _ _ _ h1 t => born_okS G hc (run_name r) h1 t
    absent := fun _ _ _ _ _ _ ho h1 t => absent_okS G ho h1 t
    member := fun _ _ _ _ _ _ ho h1 t => member_okS G ho h1 t
    cross := fun _ _ _ _ _ h1 he ⟨P, p, s⟩ => ⟨P, ((p.inv_ep G (ok_h.mp h1) (by omega)).2.2 _ rfl).1, s⟩
    kind := fun _ _ => kind_ok
    head := fun _ _ _ _ => head_ok }⟩
end PrimeDesign
#print axioms PrimeDesign.histBuilder_ok
