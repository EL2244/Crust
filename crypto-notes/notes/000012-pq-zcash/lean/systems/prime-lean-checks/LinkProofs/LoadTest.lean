import LinkProofs.FramesHeaders
import LinkTest.LoadTest
/-! From the load test to one step; from derivations to node lists. -/
namespace PrimeDesign.CircuitLink
variable {z : Cf} {y : Tab} {E : Env} {C : Ev → Prop} {f : File}
/-- Every header x that lies under child i's root is derived. App.Sound asks that then one under the public root is derived too. -/
def Kids (X : Ctx) (f : File) (y : Tab) (E : Env) (C : Ev → Prop) (base : Base) : Prop :=
  ∀ i x, i + 1 < f.kid.length / 4 → Cl X y .hd (Hd.words x) ((f.root i).val y) → Has E C base x
def App.Sound (p : App) : Prop := ∀ X f y E C (base : Base), Wd X y E C → Raw X y base.A → Kids X f y E C base →
  Sp (p X f) fun _ => ∃ x : Hd, Cl X y .hd x.words (f.pub.val y) ∧ Has E C base x
theorem head_ok {X : Ctx} (o : X.Ok y) : Sp (head X) fun r => Cl X y .hd (r.1.val y).words (r.2.val y) := (hh_ok o).bind fun ⟨_, _⟩ h => .pure <| by
  obtain ⟨⟨a, _, rfl, b, _, rfl, c, _, rfl, d, _, rfl, e, _, rfl, g, _, rfl, rfl⟩, h⟩ := h
  exact h
theorem kidG_ok {X : Ctx} (o : X.Ok y) {base i t l} (hb : Kids X f y E C base) (h1 : Cl X y .hd (l.1.val y).words (l.2.val y)) :
    Sp (kidG X f i t l) fun _ => t ≠ 0 → ev y l.1.t = t ∧ Has E C base (l.1.val y) := Sp.chk.mono fun _ h2 h3 => by
  simp only [h3, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨(e_ok o h2.2).trans (ev_k o _), hb _ _ h2.1.1 (ed_ok o h2.1.2 ▸ h1)⟩
theorem go_ok {p : Rule} (hp : p.Sound) : App.Sound p.go := fun X f y E C base w R hb => have o := w.toOk
  (head_ok o).bind fun l hl => (head_ok o).bind fun r hr => (head_ok o).bind fun u hu => (eqd_ok o).bind fun _ e => (kidG_ok o hb hl).bind fun _ h1 => (kidG_ok o hb hr).bind fun _ h2 => Sp.seek.bind fun _ _ =>
    (hp X y E C base _ _ _ w R h1 h2).mono fun _ h => ⟨_, e ▸ hu, h⟩
theorem sigG_ok {X : Ctx} (w : Wd X y E C) {key msg} : Sp (sigG X key msg) fun _ => C (.sig 1 (bytes (key.val y)) (msg.w y)) ∧ ∃ s, E.vf 1 (bytes (key.val y)) (msg.w y) s := Sp.chk.mono fun _ h => by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at h
  rw [Dv.w, ed_ok w.toOk h.1, ed_ok w.toOk h.2, val_dAt, val_dAt]; exact w.sg p hp
def On (z : Cf) (f : File) (y : Tab) (X : Ctx) : Prop := X.Ok y ∧ X.z = z ∧ X.nb = f.nb ∧ X.sig = f.sig
theorem at_ok {X : Ctx} {u} (o : On z f y X) (h : rising X u = true) : ∃ n j, j < u.length ∧ Un y u n j ∧ On z f y (X.at u j) := by
  obtain ⟨n, hn⟩ : ∃ n, u.length = n + 1 := by cases u; cases h; exact ⟨_, rfl⟩
  obtain ⟨j, hu⟩ := rising_ok o.1 hn h
  refine ⟨n, j, by have := hu.1; omega, hu, under_ok o.1 fun g hg => ?_, o.2⟩
  obtain ⟨⟨a, i⟩, h1, rfl⟩ := List.mem_map.mp hg
  have h2 : (u.map (ev y))[i]? = some (ev y a) := by rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.mp h1]; rfl
  rw [hu.2, List.getElem?_append, List.length_replicate, List.getElem?_replicate, List.getElem?_replicate] at h2
  simp only
  split
  · rw [ite_eq_right (by omega)] at h2; split at h2
    · rw [ev_add, ← Option.some.inj h2, ev_k o.1, xs]
    · cases h2
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)] at h2; exact (Option.some.inj h2).symm
theorem not_bad {X : Ctx} (o : X.Ok y) : X.bad = false := decide_eq_false fun e => by
  have := o.m [(X.one, 1)]; rw [e, show ev y [(X.one, 1)] = 1 from ev_k o 1] at this; cases this
theorem tree_ok {apps} : ∀ {l ks X}, On z f y X → splits apps f l ks X = true → ∃ X ks, On z f y X ∧ ∃ p ∈ apps ks, p X f 0 (fun _ _ => true) = true
  | [], ks, X, o, h => by rw [splits, not_bad o.1, Bool.false_or] at h; exact ⟨X, ks, o, List.any_eq_true.mp h⟩
  | s :: l, ks, X, o, h => by
    simp only [splits, not_bad o.1, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨_, j, hj, _, o'⟩ := at_ok o h.1
    exact tree_ok o' (List.all_eq_true.mp h.2 j (List.mem_range.mpr hj))
def Plan.Sound (p : Plan) : Prop := ∀ ks, ∀ a ∈ p.apps ks, App.Sound a
theorem load_ok {ps g X} (hp : ∀ p ∈ ps, Plan.Sound p) (hl : load ps X f = some g) (hg : ev y g = 1) (o : On z f y X) :
    ∃ X, On z f y X ∧ ∃ a : App, a.Sound ∧ a X f 0 (fun _ _ => true) = true := by
  simp only [load] at hl
  obtain ⟨p, hm, hl⟩ := List.exists_of_findSome?_eq_some hl
  generalize p.first X f = u at hl
  split at hl
  swap; · cases hl
  rename_i h
  obtain ⟨n, j, _, hu, o'⟩ := at_ok o h
  have hj : j ∈ p.covered f X u := by
    split at hl <;> cases hl
    rw [o.1.m] at hg
    generalize p.covered f X u = ks at hg
    induction ks with
    | nil => cases hg
    | cons k ks ih =>
      refine (Decidable.em (j = k)).elim (· ▸ List.mem_cons_self) fun e => List.mem_cons_of_mem _ (ih ?_)
      have : ev y ((hot u).getD k []) = ((hot u).map (ev y)).getD k 0 := by simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases (hot u)[k]? <;> rfl
      rw [List.foldr_cons, ev_add, this, hot_ok hu, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate, List.getElem?_replicate] at hg
      split at hg
      · exact (zx _).symm.trans hg
      · rw [show k - j = k - j - 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_replicate] at hg
        split at hg <;> exact (zx _).symm.trans hg
  obtain ⟨X, ks, o, a, ha, h⟩ := tree_ok o' (List.mem_filter.mp hj).2
  exact ⟨X, o, a, hp p hm ks a ha, h⟩
/-- Node lists: what is derived from listed objects is listed by a longer list. -/
theorem der_dag {C' : Ev → Prop} {D obs o A} (hc : ∀ e, C e → C' e) (h0 : Ok E C' (eval cf D) obs) (h : Der E C ⟨(· ∈ obs), A⟩ o) : ∃ D obs', Ok E C' (eval cf D) obs' ∧ obs ⊆ obs' ∧ o ∈ obs' := by
  suffices ∀ D ob, Ok E C' (eval cf D) ob → obs ⊆ ob → ∃ D obs', Ok E C' (eval cf D) obs' ∧ ob ⊆ obs' ∧ o ∈ obs' from this D obs h0 fun _ => id
  induction h with
  | base h => exact fun D ob h1 h2 => ⟨D, ob, h1, fun _ => id, h2 h⟩
  | @step w l r o _ _ h3 ih1 ih2 =>
    have k : ∀ l : Option O, (∀ x ∈ l, ∀ D ob, Ok E C' (eval cf D) ob → obs ⊆ ob → ∃ D obs', Ok E C' (eval cf D) obs' ∧ ob ⊆ obs' ∧ x ∈ obs') →
        ∀ D ob, Ok E C' (eval cf D) ob → obs ⊆ ob → ∃ D obs', Ok E C' (eval cf D) obs' ∧ ob ⊆ obs' ∧ ∀ x ∈ l, x ∈ obs' := fun l ih D ob h1 h2 => by
      cases l with
      | none => exact ⟨D, ob, h1, fun _ => id, by simp⟩
      | some x => obtain ⟨D, o', a, b, c⟩ := ih x rfl D ob h1 h2; exact ⟨D, o', a, b, fun _ e => by cases e; exact c⟩
    have c : ∀ (l : Option O) (ob : List O), (∀ x ∈ l, x ∈ ob) → ∃ i, Ok E C' (child ob i) l := fun l ob h => by
      cases l with
      | none => exact ⟨none, ok_pure.mpr rfl⟩
      | some x => obtain ⟨i, hi⟩ := List.getElem?_of_mem (h x rfl); exact ⟨some i, by simp [child, hi]⟩
    intro D ob h1 h2
    obtain ⟨D, o1, a1, b1, c1⟩ := k l ih1 D ob h1 h2
    obtain ⟨D, o2, a2, b2, c2⟩ := k r ih2 D o1 a1 (List.Subset.trans h2 b1)
    obtain ⟨i, hi⟩ := c l o2 fun x hx => b2 (c1 x hx)
    obtain ⟨j, hj⟩ := c r o2 c2
    refine ⟨D ++ [(w, i, j)], o2 ++ [o], ?_, List.Subset.trans b1 (List.Subset.trans b2 (List.subset_append_left _ _)), by simp⟩
    rw [eval, List.foldlM_append]
    simp only [ok_bind, ok_foldlM_cons, ok_foldlM_nil, ok_pure]
    exact ⟨_, a2, _, ⟨_, hi, _, hj, _, h3.mono hc, rfl⟩, rfl⟩
end PrimeDesign.CircuitLink
