import Vrf.Transparency.Proof.Correct.Views
import Vrf.Transparency.Proof.Hidden.Shares
/-! # The server's desk and the auditor's view -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Alternating Function
variable {X Key S F Sh C Sd P : Type} [Field F] [Fintype F] [AddCommGroup Sh] [Inhabited C] {N : ℕ} (c : Cipher Key F Sh) (H : Hash X S F C Sd)
  (γ : Closing S F C (Option P × Option P) → (Fin 4 → F) × Sd) (k : Fin N → Key × Pub S F) (le : F → F → Bool)
def spot (κ : Key × Pub S F) (x : X) : F := c.E κ.1 (κ.2.α * H.name x + κ.2.β)
def minted (κ : Key × Pub S F) (y : F) (z : Link F) (kind : Kind) (com : C) (e : ℕ) : Item F C × Opening Key C :=
  let h := H.points (pk κ.2) y; let r := c.r κ.1 (h 0)
  let a : Entry F C := ⟨c.E r (h 1), z.2.1 + c.E r (h 2), z.2.2 + c.E r (h 3), kind, com, e⟩
  (⟨y, a, h, (c.E r (h 4), z.2.1, if kind = .carried then z.2.2 else H.digest (pk κ.2, y, a)), z⟩, ⟨r, kind, com, e⟩)
def Item.ent (a : Item F C) : F × Entry F C := (a.y, a.entry)
def Shut (κ : Key × Pub S F) (a : Item F C) : Prop := a = (minted c H κ a.y a.takes a.entry.kind a.entry.com a.entry.epoch).1 ∧
  if a.entry.kind = .update then a.takes.1 = a.y else ∃ x, a.takes.2.1 = H.name x ∧ a.y = spot c H κ x
def Good (κ : Key × Pub S F) : Prop := H.pub (pk κ.2) = κ.2 ∧ κ.2.odd = false ∧ c.opens κ.2 κ.1
def View.recs (v : View X S F Sh C P) (x : X) : List (Placed S F C) := (v.records.filter (·.1 = x)).map (·.2)
def View.put (v : View X S F Sh C P) (x : X) (e : ℕ) (a : F × Entry F C) : View X S F Sh C P :=
  ⟨v.n, update v.g v.n { v.g v.n with entries := (v.g v.n).entries ++ [a] }, (x, (v.g v.n).pk, a) :: v.records,
    if a.2.kind = .update then v.due else (v.n, a.1) :: v.due, (e, some x) :: v.clock⟩
def View.audit (v : View X S F Sh C P) (ys : List F) : View X S F Sh C P := { v with due := v.due.filter fun d => ¬ (d.1 = v.n ∧ d.2 ∈ ys) }
def begins (e : ℕ) (t : Turn S F Sh C P) : Gen S F Sh C (Option P × Option P) :=
  ⟨pk t.1, e, t.2.1.map fun a => (a.1, a.2.1), fun y => ((t.2.1.find? (·.1 = y)).map (·.2.2)).getD 0, (t.2.2.2.1.getD · 0), t.2.2.1⟩
def View.turn (v : View X S F Sh C P) (e : ℕ) (t : Turn S F Sh C P) : View X S F Sh C P := { v with
  n := v.n + 1, clock := (e, none) :: v.clock
  g := update (update v.g v.n { v.g v.n with entries := (v.g v.n).entries.mergeSort fun a a' => le a.1 a'.1 }) (v.n + 1) (begins e t) }
structure Grown (v : View X S F Sh C P) (j : Fin N) (items : List (Item F C)) (sh : List (Says S F Sh)) : Prop where
  gen : v.n = j
  good : Good c H (k j)
  pk : (v.g v.n).pk = pk (k j).2
  entries : (v.g v.n).entries = items.map (·.ent)
  nodup : (items.map (·.y)).Nodup
  sealed : ∀ a ∈ items, Shut c H (k j) a
  anchors : ∀ a ∈ items, a.entry.kind ≠ .update → (v.n, a.y) ∈ v.due ∨ ∃ l, .anchors (k j).2 l ∈ sh ∧ a.anchorRow ∈ l
  first : (v.g 0).carried = []
  start : ((v.g v.n).start, none) ∈ v.clock
  epochs : ∀ a ∈ items, (∃ o, (a.entry.epoch, o) ∈ v.clock) ∧ (a.entry.kind = .carried → a.entry.epoch = (v.g v.n).start) ∧
    (v.Timely → (v.g v.n).start ≤ a.entry.epoch)
  order : (v.g v.n).carried.Pairwise (le ·.1 ·.1)
  ended : ∀ i < v.n, Ended H γ v sh i
  records : ∀ r ∈ v.records, r.2.2.2.kind ≠ .carried ∧ (r.2.2.2.epoch, some r.1) ∈ v.clock
  rising : v.Timely → v.records.Pairwise fun new old => new.1 = old.1 → old.2.2.2.epoch < new.2.2.2.epoch
structure Kept (p : Pk S F) (items : List (Item F C)) (R : List (Placed S F C)) (s : Slot X Key S F C) : Prop where
  name : s.last.2.1 = H.name s.x
  ends : (follow c H s.x p s.y s.d s.chain).2 = s.last.1 ∧ lastD c H s.x p s.y s.d s.chain = s.last.2.2
  held : ∀ b ∈ (follow c H s.x p s.y s.d s.chain).1, ∃ a ∈ items, b.1 = (p, a.ent)
  shape : ∃ o l, s.chain = o :: l ∧ o.kind ≠ .update ∧ (∀ o' ∈ l, o'.kind = .update) ∧
    if o.kind = .carried then Back c H false s.x s.d s.past else s.past = []
  back : Back c H false s.x s.last.2.2 s.all
  all : (s.all.map fun a => rebuild c H s.x a.1 a.2.1 a.2.2.1 a.2.2.2) = R
  hist : (Answer.present s.y s.d s.chain s.past).history c H s.x p = R.reverse
structure Names (b : Bool) (v : View X S F Sh C P) (t : Desk X Key S F C N) : Prop where
  neat : Neat Sh b t
  count : (t.items.filter (·.entry.kind ≠ .update)).length = t.slots.length
  kept : ∀ s ∈ t.slots, Kept c H (pk t.pub) t.items (v.recs s.x) s
  free : ∀ x ∉ t.slots.map (·.x), v.recs x = []
variable {c H γ k le} {v : View X S F Sh C P} {j : Fin N} {items : List (Item F C)} {sh sh' : List (Says S F Sh)} {κ : Key × Pub S F}

theorem Shut.h {a : Item F C} (h : Shut c H κ a) : a.h = H.points (pk κ.2) a.y := congrArg Item.h h.1
theorem Shut.anchor {a : Item F C} (h : Shut c H κ a) (two : ∀ a : F, a + a = 0) (n : a.entry.kind ≠ .update) :
    c.anchorOk κ.2 κ.1 a.anchorRow := by
  obtain ⟨e, h⟩ := h
  rw [if_neg n] at h; obtain ⟨x, hx, y⟩ := h
  rw [e]; exact ⟨rfl, by simp only [minted, Item.anchorRow, add_assoc, two, add_zero, hx]; exact y.symm⟩
theorem Shut.row {a : Item F C × ℕ} (h : Shut c H κ a.1) (two : ∀ a : F, a + a = 0) (γ old) {k' n} {w : Fin n → F × F}
    (hw : ∀ i, c.E k' (w i).1 = (w i).2) (lt : a.2 < n) : c.carryOk γ κ.1 k' (carryRow c H.digest κ.2 γ w old a) := by
  obtain ⟨⟨y, ⟨t, c', e', kind, com, ep⟩, hh, gv, tk⟩, i⟩ := a
  obtain ⟨e, h⟩ := h
  simp only [minted, Item.mk.injEq, Entry.mk.injEq, true_and, and_true] at e h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := e
  have lt' : (i + 1) % n < n := Nat.mod_lt _ (by omega)
  refine ⟨rfl, ?_⟩
  simp only [carryRow, Cipher.given, Cipher.taken, show i < n from lt, lt', dif_pos, hw, add_assoc, two, add_zero]
  congr 2
  · by_cases e : kind = .carried <;> simp [e]
  · cases old; rfl
    by_cases e : kind = .update
    · rw [if_pos e] at h; simp only [← h, if_true]
    · simp [e]
theorem Grown.step (h : Grown c H γ k le v j items sh) {v'} (s : Step v v') (m : sh ⊆ sh') : ∀ i < v.n, Ended H γ v' sh' i :=
  fun i l => (h.ended i l).step l s m
theorem Grown.mono (h : Grown c H γ k le v j items sh) (m : sh ⊆ sh') : Grown c H γ k le v j items sh' :=
  { h with anchors := fun a i n => (h.anchors a i n).imp_right fun ⟨l, a, b⟩ => ⟨l, m a, b⟩, ended := h.step (.refl v) m }
theorem step_audit (v : View X S F Sh C P) (ys) : Step v (v.audit ys) :=
  { Step.refl v with due := fun d i n => List.mem_filter.2 ⟨i, by simp [n]⟩ }
theorem Grown.audit (h : Grown c H γ k le v j items sh) (ys) (m : sh ⊆ sh')
    (i : .anchors (k j).2 ((ys.filterMap fun y => items.find? fun a => a.y = y ∧ a.entry.kind ≠ .update).map (·.anchorRow)) ∈ sh') :
    Grown c H γ k le (v.audit ys) j items sh' :=
  { h with
    ended := h.step (step_audit v ys) m
    anchors := fun a ha n => by
      by_cases e : a.y ∈ ys
      · refine .inr ⟨_, i, List.mem_map_of_mem (List.mem_filterMap.2 ⟨a.y, e, ?_⟩)⟩
        rcases f : items.find? fun b => b.y = a.y ∧ b.entry.kind ≠ .update with _ | b
        · exact absurd (List.find?_eq_none.1 f a ha) (by simp [n])
        · have g := List.find?_some f
          exact f.trans (congrArg some (List.inj_on_of_nodup_map h.nodup (List.mem_of_find?_eq_some f) ha (of_decide_eq_true g).1))
      · exact ((h.mono m).anchors a ha n).imp_left fun d => List.mem_filter.2 ⟨d, by simp [e]⟩ }
theorem step_put (v : View X S F Sh C P) (x) (a : F × Entry F C) (n : a.2.kind ≠ .carried) : Step v (v.put x a.2.epoch a) := by
  refine ⟨le_rfl, .inr ⟨_, rfl⟩, fun i l => update_of_ne l.ne .., ?_, fun e h => ?_, fun _ a b => (a.not_ge b).elim, fun d i _ => ?_⟩
  · simp only [View.put, update_self]; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [Gen.carried, n]⟩
  · funext y; have := h _ rfl
    simp only [View.put, update_self, Gen.at, List.find?_append]
    rw [List.find?_cons_of_neg (by simp; omega)]; simp
  · simp only [View.put]; split <;> simp [i]
theorem Grown.put (h : Grown c H γ k le v j items sh) (x) {a : Item F C} (s : Shut c H (k j) a) (y : a.y ∉ items.map (·.y))
    (n : a.entry.kind ≠ .carried) : Grown c H γ k le (v.put x a.entry.epoch a.ent) j (items ++ [a]) sh := by
  have st := step_put v x a.ent n
  have al := st.now
  have late (t : (v.put x a.entry.epoch a.ent).Timely) {d} (i : d ∈ v.clock) := List.rel_of_pairwise_cons t i
  refine ⟨h.gen, h.good, al.pk.trans h.pk, by simp [View.put, h.entries], by simpa [List.nodup_append, h.nodup] using fun b i e => y (List.mem_map.2 ⟨b, i, e⟩),
    by simpa [or_imp, forall_and, s] using h.sealed, fun b i u => ?_, (st.alike (Nat.zero_le _)).carried.trans h.first,
    al.start ▸ List.mem_cons_of_mem _ h.start, fun b i => ?_, al.carried ▸ h.order, h.step st (.refl _), fun r i => ?_,
    fun t => List.pairwise_cons.2 ⟨fun r i e => (late t (h.records r i).2).2 (.inr (congrArg some e)), h.rising (st.timely t)⟩⟩
  · rcases List.mem_append.1 i with i | i
    · exact (h.anchors b i u).imp_left fun d => by simp only [View.put]; split <;> simp [d]
    · rw [List.mem_singleton.1 i] at u ⊢; exact .inl (by simp [View.put, Item.ent, u])
  · rw [show ((v.put x a.entry.epoch a.ent).g (v.put x a.entry.epoch a.ent).n).start = _ from al.start]
    rcases List.mem_append.1 i with i | i
    · exact ⟨(h.epochs b i).1.imp fun _ => List.mem_cons_of_mem _, (h.epochs b i).2.1, fun t => (h.epochs b i).2.2 (st.timely t)⟩
    · rw [List.mem_singleton.1 i]; exact ⟨⟨_, List.mem_cons_self⟩, (absurd · n), fun t => (late t h.start).1⟩
  · rcases List.mem_cons.1 i with rfl | i
    exacts [⟨n, List.mem_cons_self⟩, (h.records r i).imp_right (List.mem_cons_of_mem _)]
theorem recs_put (x e a y) : (v.put x e a).recs y = if x = y then ((v.g v.n).pk, a) :: v.recs y else v.recs y := by
  simp only [View.recs, View.put, List.filter_cons]; split <;> simp_all
theorem Kept.mono {p R s items'} (h : Kept c H p items R s) (m : items ⊆ items') : Kept c H p items' R s :=
  { h with held := fun b i => let ⟨a, u, w⟩ := h.held b i; ⟨a, m u, w⟩ }
theorem rebuild_minted {x y z kind com e} (h : z.2.1 = H.name x) :
    rebuild c H x (pk κ.2) y z.2.2 (minted c H κ y z kind com e).2 = (pk κ.2, (minted c H κ y z kind com e).1.ent) := by
  simp only [rebuild, minted, Item.ent, h]
variable {b : Bool} {t : Desk X Key S F C N}
theorem Names.join (h : Names c H b v t) (e₁ : t.pub = κ.2) (e₂ : (v.g v.n).pk = pk κ.2) {x₀ x₁ y com e}
    (n : (if b then x₁ else x₀) ∉ t.slots.map (·.x)) :
    let x := if b then x₁ else x₀; let r := minted c H κ y (y, H.name x, 0) .registered com e
    Names c H b (v.put x e r.1.ent) (joined t x₀ x₁ x y r) := by
  intro x r
  have rb : rebuild c H x (pk κ.2) y 0 r.2 = _ := rebuild_minted (z := (y, H.name x, 0)) rfl
  refine ⟨h.neat.joined n rfl, by simp [joined, List.filter_append, ← h.count, r, minted], fun s i => ?_, fun x' i => ?_⟩
  · rcases List.mem_append.1 i with i | i
    · rw [recs_put, if_neg fun e => n (List.mem_map.2 ⟨s, i, e.symm⟩)]; exact (h.kept s i).mono (List.subset_append_left ..)
    · rw [List.mem_singleton.1 i, recs_put, if_pos rfl, h.free x n, e₂, show (joined t x₀ x₁ x y r).pub = κ.2 from e₁, e₁]
      exact ⟨rfl, ⟨rfl, congrArg H.digest rb⟩, fun a i => ⟨r.1, by simp [joined], by rw [List.mem_singleton.1 i]; exact rb⟩,
        ⟨_, _, rfl, nofun, nofun, rfl⟩, ⟨congrArg H.digest rb, nofun, rfl⟩, congrArg ([·]) rb, by
          simp only [Answer.history, Answer.rebuilt, follow, rb]; rfl⟩
  · simp only [joined, List.map_append, List.mem_append, not_or, List.map_cons, List.map_nil, List.mem_singleton] at i
    rw [recs_put, if_neg (Ne.symm i.2), h.free x' i.1]
theorem Names.renew (h : Names c H b v t) (e₁ : t.pub = κ.2) (e₂ : (v.g v.n).pk = pk κ.2) {s com e} (hs : s ∈ t.slots) :
    let r := minted c H κ s.last.1 s.last .update com e
    Names c H b (v.put s.x e r.1.ent) (updated t s.x s r) := by
  intro r
  have o := h.kept s hs
  have rb : rebuild c H s.x (pk κ.2) s.last.1 s.last.2.2 r.2 = _ := rebuild_minted o.name
  refine ⟨h.neat.updated hs rfl rfl, by simp [updated, List.filter_append, ← h.count, r, minted], fun s' i => ?_, fun x' i => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 i
    split <;> rename_i d
    · obtain ⟨f, l⟩ := follow_concat c H s.x (pk t.pub) r.2 s.chain s.y s.d
      rw [o.ends.1, o.ends.2, e₁, rb] at f l
      obtain ⟨a, l', u₁, u₂, u₃, u₄⟩ := o.shape
      rw [recs_put, if_pos (show s.x = (s.next t.pub r).x from rfl), e₂, show (updated t s.x s r).pub = κ.2 from e₁, e₁]
      refine ⟨o.name, ⟨congrArg Prod.snd f, l⟩, fun z i => ?_, ⟨a, l' ++ [r.2], by simp [Slot.next, u₁], u₂, by simpa [or_imp, forall_and, r, minted] using u₃, u₄⟩,
        ⟨congrArg H.digest rb, nofun, o.back⟩, congrArg₂ _ rb o.all, ?_⟩
      · simp only [Slot.next, f] at i
        rcases List.mem_append.1 i with i | i
        · exact (o.mono (List.subset_append_left ..)).held z (e₁ ▸ i) |>.imp fun _ w => e₁ ▸ w
        · exact ⟨r.1, by simp [updated], by rw [List.mem_singleton.1 i]⟩
      · have := o.hist
        simp only [Answer.history, Answer.rebuilt, e₁, Slot.next, f] at this ⊢
        rw [← List.append_assoc, List.map_append, List.filter_append, this, List.reverse_cons]; rfl
    · rw [recs_put, if_neg (Ne.symm d)]; exact (h.kept a ha).mono (List.subset_append_left ..)
  · rw [updated_names] at i
    rw [recs_put, if_neg fun e => i (List.mem_map.2 ⟨s, hs, e⟩), h.free x' i]
/-- The tree of the view at an epoch that no entry exceeds. -/
theorem Grown.look (h : Grown c H γ k le v j items sh) {e} (he : ∀ d ∈ v.clock, d.1 ≤ e) {a} (i : a ∈ items) :
    (v.g v.n).at e a.y = some a.entry :=
  (at_mem (by rw [h.entries, List.map_map]; exact h.nodup)).2 ⟨h.entries ▸ List.mem_map_of_mem i, let ⟨_, d⟩ := (h.epochs a i).1; he _ d⟩
theorem Grown.stands (h : Grown c H γ k le v t.gen t.items sh) (n : Names c H b v t) (e₁ : t.pub = (k t.gen).2) (x)
    (i : .direct t.pub [(H.name x, spot c H (k t.gen) x)] ∈ sh) : Stands c H v v sh x
      ((t.slots.find? (·.x = x)).elim (.absent (spot c H (k t.gen) x)) fun s => .present s.y s.d s.chain s.past) := by
  refine ⟨le_rfl, List.suffix_rfl, fun tm e he => ?_⟩
  replace he := fun d i => (he d i).2 i
  have up : ((v.recs x).reverse.map (·.2.2.epoch)).Pairwise (· < ·) := by
    rw [List.pairwise_map, List.pairwise_reverse, View.recs, List.pairwise_map]
    exact ((h.rising tm).filter _).imp_of_mem fun a b d => d (by
      rw [of_decide_eq_true (List.mem_filter.1 a).2, of_decide_eq_true (List.mem_filter.1 b).2])
  refine ⟨he _ h.start, fun _ a b => (a.not_ge b).elim, ?_⟩
  rcases f : t.slots.find? _ with _ | s
  · exact ⟨congrArg List.reverse (n.free x (missing f)).symm, fun z => ⟨he _ h.start, .nil,
      ⟨_, by rwa [h.pk, h.good.1, ← e₁], List.mem_cons_self⟩, congrArg _ z⟩⟩
  · obtain ⟨hs, rfl⟩ := found f
    have o := n.kept s hs
    rw [e₁, ← h.pk] at o
    obtain ⟨a, l, u⟩ := o.shape
    have ne : (Answer.present s.y s.d s.chain s.past).history c H s.x (v.g v.n).pk ≠ [] := fun z => by
      have b := o.back
      rw [List.map_eq_nil_iff.1 (o.all.trans (List.reverse_eq_nil_iff.1 (o.hist.symm.trans z)))] at b
      exact absurd b (by simp [Back])
    refine ⟨o.hist, fun z => ⟨he _ h.start, o.hist ▸ up, ne, a, l, u.1, u.2.1, u.2.2.1, u.2.2.2, fun w i => ?_, congrArg _ z⟩⟩
    obtain ⟨a, i, e⟩ := o.held w i
    rw [e]; exact congrArg _ (h.look he i)
theorem Grown.audited (h : Grown c H γ k le v j items sh) (t : v.Timely) (d : ∀ d ∈ v.due, d.1 ≠ v.n) {e} (he : ∀ d ∈ v.clock, d.1 < e)
    {g : Gen S F Sh C (Option P × Option P)} (al : Alike (v.g v.n) g) (pm : g.entries.Perm (v.g v.n).entries) : H.Audited sh g e := by
  have m {a} (i : a ∈ g.entries) : ∃ b ∈ items, b.ent = a := List.mem_map.1 (h.entries ▸ pm.subset i)
  refine ⟨by rw [al.pk, h.pk]; exact h.good.2.1, (pm.map _).nodup_iff.2 (by rw [h.entries, List.map_map]; exact h.nodup), fun a i => ?_,
    fun a i => ?_, fun a i => ?_⟩
  · obtain ⟨b, j, rfl⟩ := m i; obtain ⟨⟨_, u⟩, -, w⟩ := h.epochs b j; exact ⟨al.start ▸ w t, he _ u⟩
  · obtain ⟨b, u, rfl⟩ := m (List.mem_filter.1 i).1; exact al.start ▸ (h.epochs b u).2.1 (of_decide_eq_true (List.mem_filter.1 i).2)
  · obtain ⟨b, u, rfl⟩ := m (List.mem_filter.1 i).1
    obtain ⟨l, w, z⟩ := (h.anchors b u (of_decide_eq_true (List.mem_filter.1 i).2)).resolve_left fun w => d _ w rfl
    refine ⟨l, by rwa [al.pk, h.pk, h.good.1], ?_⟩
    rwa [al.pk, h.pk, show H.anchorRow _ b.ent = b.anchorRow by simp only [Hash.anchorRow, Item.anchorRow, (h.sealed b u).h, Item.ent]]
theorem Grown.passes (h : Grown c H γ k le v j items sh) (t : v.Timely) (d : v.due = []) {e} (he : ∀ d ∈ v.clock, d.1 ≤ e) :
    H.Passes sh v.gens (fun i => γ (closing (v.gens i.castSucc) (v.gens i.succ))) e :=
  ⟨h.first, h.audited t (by simp [d]) (fun a i => Nat.lt_succ_of_le (he a i)) (.refl _) (.refl _),
    fun i => let u := h.ended i i.2; ⟨(u.2 t).1, (u.2 t).2 (by simp [d]), u.1⟩⟩
end Vrf.Transparency.Anchored
