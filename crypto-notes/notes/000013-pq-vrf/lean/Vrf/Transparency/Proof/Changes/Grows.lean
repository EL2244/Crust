import Vrf.Transparency.Proof.Changes.Carry
/-! # Theorem 3 with marks, given the keys -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored.Changed
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh Ch C Sd A : Type} [Field F] [AddCommGroup Sh] {c : Cipher Key F Sh} {t : Test Ch F Sh} {H : Hash X S F C Sd}
  {ρ : Rule F C A} {n : ℕ} {w : Proved c t S} {G : Fin (n + 1) → Gen S F Sh C A} {seen : List (Placed S F C × Key)} {j : Fin (n + 1)}
  {x : X} {k : Key} {st : Bool}

variable (ρ) in
def recs (l : List (Placed S F C)) : List (Placed S F C) := l.filter (ρ.Record ·.2.2)
theorem recs_append (l l' : List (Placed S F C)) : recs ρ (l ++ l') = recs ρ l ++ recs ρ l' := List.filter_append ..
theorem recs_cons {a : Placed S F C} (h : ρ.Record a.2.2) (l : List (Placed S F C)) : recs ρ (a :: l) = a :: recs ρ l := by
  simp [recs, h]
theorem recs_sub {l : List (Placed S F C)} : recs ρ l ⊆ l := List.filter_sublist.subset
theorem mem_recs {l : List (Placed S F C)} {a} : a ∈ recs ρ l ↔ a ∈ l ∧ ρ.Record a.2.2 := by simp [recs]
theorem recs_head (a : Placed S F C) (l : List (Placed S F C)) : recs ρ [a] <+: recs ρ (a :: l) :=
  ⟨recs ρ l, (recs_append [a] l).symm⟩
variable (c H ρ x) in
def past (ps : Olds S F Key C) : List (Placed S F C) := recs ρ (ps.reverse.map fun a => (older c H x a).1)
variable (ρ) in
/-- No mark after epoch `e`. -/
def Clear (e : ℕ) (l : List (Placed S F C)) : Prop := ∀ r ∈ l, ρ.Marked r.2.2 → r.2.2.epoch ≤ e
theorem history_present (p : Pk S F) (y d : F) (chain) (ps : Olds S F Key C) : history c H ρ x p (.present y d chain ps) =
    past c H ρ x ps ++ recs ρ ((follow c H ρ x p y d chain).1.map (·.1)) := by
  simp [history, rebuilt, past, recs, older, Function.comp_def]
theorem past_cons (a) (ps : Olds S F Key C) : past c H ρ x (a :: ps) = past c H ρ x ps ++ recs ρ [(older c H x a).1] := by
  simp [past, recs_append]
theorem seen_present {p : Pk S F} {y d : F} {chain} {ps : Olds S F Key C} (h : rebuilt c H ρ x p (.present y d chain ps) ⊆ seen) :
    Seen c H seen x ps := fun a m => h (List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_reverse.2 m, rfl⟩))
theorem Fits.sub {β : Type} {h l : List β} (f : Fits st h l) : h ⊆ l := by
  cases st
  · exact (show h = l from f) ▸ List.Subset.refl _
  · exact List.IsSuffix.subset f
theorem carried_of {g : Gen S F Sh C A} {a : F × Entry F C} (h : a ∈ g.anchors) (q : a.2.kind ≠ .registered) : a ∈ g.carried :=
  mem_carried.2 ⟨(mem_anchors.1 h).1, by have := (mem_anchors.1 h).2; cases q : a.2.kind <;> simp_all⟩

theorem back_unique (s : Safe c H w.old.keys G seen) {d : F} {ps ps' : Olds S F Key C} (h : Back c H ρ st x d ps)
    (h' : Back c H ρ false x d ps') (m : Seen c H seen x ps) (m' : Seen c H seen x ps') :
    Fits st (past c H ρ x ps) (past c H ρ x ps') := by
  induction ps generalizing d ps' with
  | nil => obtain rfl : st = true := h; simp [Fits, past, recs]
  | cons a ps ih =>
    cases ps' with
    | nil => exact absurd h' (by simp [Back])
    | cons a' ps' =>
      have e1 := s.clients _ (m a (by simp)) _ (m' a' (by simp)) (h.1.trans h'.1.symm)
      have e2 := s.both _ (m a (by simp)) _ (m' a' (by simp)) e1
      rw [past_cons, past_cons, e1]
      refine Fits.append ?_ _
      simp only [older, rebuild, Prod.mk.injEq, Entry.mk.injEq] at e1 e2
      obtain ⟨p1, p2, -, -, p3, p4, -⟩ := e1
      rw [p1, p2, e2, add_left_inj] at p3
      have t : if a.2.2.2.kind = .registered then ps = [] else Back c H ρ st x a.2.2.1 ps := h.2.2
      have t' : if a'.2.2.2.kind = .registered then ps' = [] else Back c H ρ false x a'.2.2.1 ps' := h'.2.2
      rw [p4, p3] at t
      split at t <;> rename_i q
      · rw [if_pos q] at t'; rw [t, t']; exact .refl _
      · rw [if_neg q] at t'
        exact ih t t' (fun b mb => m b (by simp [mb])) fun b mb => m' b (by simp [mb])
theorem tail_unique (s : Safe c H w.old.keys G seen) {p a} {ps ps' : Olds S F Key C} (h : Tail c H ρ st x k p a ps)
    (h' : Tail c H ρ false x k p a ps') (m : Seen c H seen x ps) (m' : Seen c H seen x ps') :
    Fits st (past c H ρ x ps) (past c H ρ x ps') := by
  unfold Tail at h h'
  split at h <;> rename_i q
  · rw [if_pos q] at h'; rw [h, h']; exact .refl _
  · rw [if_neg q] at h'; exact back_unique s h h' m m'
variable [CharP F 2]
theorem back_one (s : Safe c H w.old.keys G seen) (hk : k ∈ w.old.keys) {a : F × Entry F C} (ha : a ∈ (G j).entries)
    (se : Sealed c H k (G j).pk a) {ps : Olds S F Key C} (h : Back c H ρ false x (gives c H ρ k ((G j).pk, a)).2.2 ps)
    (m : Seen c H seen x ps) : ∃ ps', Seen c H seen x ps' ∧ past c H ρ x ps = past c H ρ x ps' ++ recs ρ [((G j).pk, a)] ∧
      Tail c H ρ false x k (G j).pk a ps' := by
  rw [gives_eq] at h
  by_cases q : ρ.Record a.2; swap
  · have : a.2.kind = .carried := by_contra fun n => q (.inl n)
    exact ⟨ps, m, by simp [recs, q], by simpa [Tail, q, this] using h⟩
  · simp only [q, if_true] at h
    cases ps with
    | nil => exact absurd h (by simp [Back])
    | cons b ps =>
      have e1 : (older c H x b).1 = _ := s.tree _ (m b (by simp)) j a ha h.1
      refine ⟨ps, fun b mb => m b (by simp [mb]), by rw [past_cons, e1], ?_⟩
      have op := opened (x := x) (p := b.1) (y := b.2.1) (d := b.2.2.1) (o := b.2.2.2) (s.ours _ (m b (by simp)) k hk (e1 ▸ se))
      have e2 : (rebuild c H x b.1 b.2.1 b.2.2.1 b.2.2.2).2 = a := congrArg Prod.snd e1
      have e3 : b.1 = (G j).pk := congrArg Prod.fst e1
      have t := h.2.2
      rw [e2, e3] at op
      rw [e2, ← op.2] at t
      exact t
theorem back_walk (s : Safe c H w.old.keys G seen) (hk : k ∈ w.old.keys) {g' : Gen S F Sh C A}
    (se : ∀ a ∈ (ρ.left (G j) g').entries, Sealed c H k (G j).pk a) {a : F × Entry F C} (ha : a ∈ (ρ.left (G j) g').entries)
    {l : List (F × Entry F C)} {z : Link F} (wk : Leads c H ρ k (ρ.left (G j) g') a l z)
    {ps : Olds S F Key C} (h : Back c H ρ false x z.2.2 ps) (m : Seen c H seen x ps) :
    ∃ ps', Seen c H seen x ps' ∧ past c H ρ x ps = past c H ρ x ps' ++ recs ρ ((a :: l).map ((G j).pk, ·)) ∧
      Tail c H ρ false x k (G j).pk a ps' := by
  induction l generalizing a with
  | nil => exact back_one s hk (left_sub.subset ha) (se a ha) (Eq.symm wk ▸ h) m
  | cons b l ih =>
    obtain ⟨p1, m1, e1, t1⟩ := ih wk.1 wk.2.2.2
    have : Back c H ρ false x (gives c H ρ k ((G j).pk, a)).2.2 p1 := by
      rw [show gives c H ρ k ((G j).pk, a) = _ from wk.2.2.1]; simpa [Tail, wk.2.1, takes_eq, Rule.left] using t1
    obtain ⟨p2, m2, e2, t2⟩ := back_one s hk (left_sub.subset ha) (se a ha) this m1
    exact ⟨p2, m2, by rw [e1, e2, List.append_assoc, ← recs_append]; rfl, t2⟩
section Walks
variable {g g' : Gen S F Sh C A} {a : F × Entry F C} {l : List (F × Entry F C)} {z : Link F}
theorem leads_name (h : Leads c H ρ k g a l z) : z.2.1 = uOf c H k g.pk a := by
  induction l generalizing a with
  | nil => rw [← show _ = z from h, gives_eq]
  | cons b l ih => have := congrArg (·.2.1) h.2.2.1; simp only [gives_eq, takes_eq] at this; rw [this, ih h.2.2.2]
theorem leads_mem (h : Leads c H ρ k g a l z) : l ⊆ g.entries := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => exact List.cons_subset.2 ⟨h.1, ih h.2.2.2⟩
theorem leads_chain (ha : a ∈ g.entries) (h : Leads c H ρ k (ρ.left g g') a l z) (v : z.1 ∉ g.entries.map (·.1)) (e : ℕ) :
    Chain c H g e a.1 ((a :: l).map fun b => ((g.pk, b), rk c H k g.pk b)) := by
  induction l generalizing a with
  | nil =>
    refine ⟨rfl, rfl, ha, at_none.2 fun b hb q => (v (List.mem_map.2 ⟨b, hb, ?_⟩)).elim⟩
    rw [← show _ = z from h, gives_eq]; exact q
  | cons b l ih =>
    have := congrArg (·.1) h.2.2.1; simp only [gives_eq, takes_eq] at this
    exact ⟨rfl, rfl, ha, (show c.E (rk c H k g.pk a) (H.points g.pk a.1 4) = b.1 from this) ▸ ih (left_sub.subset h.1) h.2.2.2⟩
/-- A whole chain of updates that were left in ends where the walk ends, at a vacant label. -/
theorem leads_vacant (nd : (g.entries.map (·.1)).Nodup) {e : ℕ} (all : ∀ b ∈ g.entries, b.2.epoch ≤ e)
    (h : Leads c H ρ k (ρ.left g g') a l z) (ap : ∀ b ∈ (ρ.left g g').entries, b.2.kind = .update → z.1 ≠ b.1)
    {m : List (Placed S F C × Key)} (ch : Chain c H g e (ptr c H k g.pk a) m)
    (hm : ∀ v ∈ m, v.1.2 ∈ (ρ.left g g').entries ∧ v.1.2.2.kind = .update ∧ v.2 = rk c H k g.pk v.1.2) : z.1 ∉ g.entries.map (·.1) := by
  have no {y} (v : g.at e y = none) : y ∉ g.entries.map (·.1) := fun q =>
    let ⟨b, hb, q⟩ := List.mem_map.1 q; not_lt.2 (all b hb) (at_none.1 v b hb q)
  induction l generalizing a m with
  | nil =>
    have e1 : z.1 = ptr c H k g.pk a := by rw [← show _ = z from h, gives_eq]; rfl
    cases m with
    | nil => exact e1 ▸ no ch
    | cons v m => exact absurd (e1.trans ch.2.1.symm) (ap _ (hm v (.head _)).1 (hm v (.head _)).2.1)
  | cons b l ih =>
    have e1 : ptr c H k g.pk a = b.1 := by have := congrArg (·.1) h.2.2.1; simpa only [gives_eq, takes_eq, Rule.left] using this
    cases m with
    | nil => exact absurd (List.mem_map_of_mem (left_sub.subset h.1)) (e1 ▸ no ch)
    | cons v m =>
      have e2 := same_label nd ch.2.2.1 (left_sub.subset h.1) (ch.2.1.trans e1)
      refine ih h.2.2.2 (m := m) ?_ fun u hu => hm u (.tail _ hu)
      have := ch.2.2.2
      rwa [(hm v (.head _)).2.2, e2, e1] at this
end Walks

variable (c H ρ w G seen) in
/-- The audits pass, no challenge is bad and nothing breaks. -/
structure Unbroken (γ : Fin n → Ch × Sd) (top : ℕ) : Prop where
  two : ∀ s : Sh, s + s = 0
  pass : Passes H ρ w.shown G γ top
  good : ∀ (i : Fin n) k k', Has c H w.old.keys (G i.castSucc).pk k → Has c H w.old.keys (G i.succ).pk k' →
    ¬ t.Fooled (rows c H ρ k k' (closing (G i.castSucc) (G i.succ))) (γ i).1
  safe : Safe c H w.old.keys G seen
variable {γ : Fin n → Ch × Sd} {top : ℕ} (D : Unbroken c H ρ w G seen γ top)
namespace Unbroken
include D
theorem closed (i : Fin n) : H.Audited w.old.shown (G i.castSucc) (G i.succ).start := old_shown w ▸ (D.pass.closed i).2.1
theorem audited (j : Fin (n + 1)) : ∃ stop, H.Audited w.old.shown (G j) stop := by
  induction j using Fin.lastCases with
  | last => exact ⟨_, old_shown w ▸ D.pass.last⟩
  | cast i => exact ⟨_, D.closed i⟩
theorem mono : StrictMono fun j => (G j).start := Fin.strictMono_iff_lt_succ.2 fun i => (D.pass.closed i).1
theorem label (hk : Has c H w.old.keys (G j).pk k) {a : F × Entry F C} (ha : a ∈ (G j).anchors) :
    a.1 = lab c H k (G j).pk (uOf c H k (G j).pk a) := let ⟨_, au⟩ := D.audited j; (anchor_label D.safe au hk ha).2
theorem same (hk : Has c H w.old.keys (G j).pk k) {a b : F × Entry F C} (ha : a ∈ (G j).anchors) (hb : b ∈ (G j).anchors)
    (e : uOf c H k (G j).pk a = uOf c H k (G j).pk b) : a = b := let ⟨_, au⟩ := D.audited j
  same_label au.distinct (mem_anchors.1 ha).1 (mem_anchors.1 hb).1 (by rw [D.label hk ha, D.label hk hb, e])
theorem keys (i : Fin n) (h : (G i.castSucc).anchors ≠ [] ∨ (G i.succ).carried ≠ []) :
    ∃ k k', Has c H w.old.keys (G i.castSucc).pk k ∧ Has c H w.old.keys (G i.succ).pk k' := by
  have ct := (D.pass.closed i).2.2.count
  have : (G i.castSucc).anchors ≠ [] ∧ (G i.succ).carried ≠ [] := by
    simp only [← List.length_pos_iff] at *; omega
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ this.1
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ this.2
  obtain ⟨_, au⟩ := D.audited i.succ
  obtain ⟨k, hk, -⟩ := anchor_ok (D.closed i) ha
  obtain ⟨k', hk', -⟩ := anchor_ok au (carried_anchor hb)
  exact ⟨k, k', hk, hk'⟩
theorem rotation (i : Fin n) {k k' : Key} (hk : Has c H w.old.keys (G i.castSucc).pk k) (hk' : Has c H w.old.keys (G i.succ).pk k') :
    (∀ a ∈ (ρ.left (G i.castSucc) (G i.succ)).entries, Sealed c H k (G i.castSucc).pk a) ∧
    ∃ σ : {a // a ∈ (G i.castSucc).anchors} ≃ {a // a ∈ (G i.succ).carried}, ∀ a, ∃ l, Leads c H ρ k (ρ.left (G i.castSucc) (G i.succ))
      a.1 l (takes c H k' ((G i.succ).closing (σ a).1.1) ((G i.succ).pk, (σ a).1)) :=
  let ⟨_, au⟩ := D.audited i.succ
  Changed.rotation D.two (D.closed i).distinct au.distinct (D.pass.closed i).2.2 (D.good i _ _ hk hk')
    (fun _ h => D.safe.key _ _ _ h hk) fun _ h => D.safe.key _ _ _ h hk'
theorem forward (i : Fin n) (hk : Has c H w.old.keys (G i.castSucc).pk k) {a : F × Entry F C} (ha : a ∈ (G i.castSucc).anchors) :
    ∃ k' b, Has c H w.old.keys (G i.succ).pk k' ∧ b ∈ (G i.succ).carried ∧ uOf c H k' (G i.succ).pk b = uOf c H k (G i.castSucc).pk a := by
  obtain ⟨-, k', -, hk'⟩ := D.keys i (.inl (List.ne_nil_of_mem ha))
  obtain ⟨-, σ, h⟩ := D.rotation i hk hk'
  obtain ⟨l, wk⟩ := h ⟨a, ha⟩
  exact ⟨k', _, hk', (σ ⟨a, ha⟩).2, leads_name wk⟩
theorem walk (i : Fin n) {k' : Key} (hk' : Has c H w.old.keys (G i.succ).pk k') {b : F × Entry F C} (hb : b ∈ (G i.succ).carried) :
    ∃ k a l, Has c H w.old.keys (G i.castSucc).pk k ∧ a ∈ (G i.castSucc).anchors ∧
      (∀ a ∈ (ρ.left (G i.castSucc) (G i.succ)).entries, Sealed c H k (G i.castSucc).pk a) ∧
      Leads c H ρ k (ρ.left (G i.castSucc) (G i.succ)) a l (takes c H k' ((G i.succ).closing b.1) ((G i.succ).pk, b)) := by
  obtain ⟨k, -, hk, -⟩ := D.keys i (.inr (List.ne_nil_of_mem hb))
  obtain ⟨se, σ, t⟩ := D.rotation i hk hk'
  obtain ⟨l, wk⟩ := t (σ.symm ⟨b, hb⟩)
  rw [σ.apply_symm_apply] at wk
  exact ⟨k, _, l, hk, (σ.symm ⟨b, hb⟩).2, se, wk⟩
theorem backward (i : Fin n) {k' : Key} (hk' : Has c H w.old.keys (G i.succ).pk k') {b : F × Entry F C} (hb : b ∈ (G i.succ).carried)
    {ps : Olds S F Key C} (h : Back c H ρ false x (dOf c H k' (G i.succ).pk b) ps) (m : Seen c H seen x ps) :
    ∃ k a r, ∃ l : List (Placed S F C × Key), ∃ ps', Has c H w.old.keys (G i.castSucc).pk k ∧ a ∈ (G i.castSucc).anchors ∧
      uOf c H k (G i.castSucc).pk a = uOf c H k' (G i.succ).pk b ∧ Seen c H seen x ps' ∧ Tail c H ρ false x k (G i.castSucc).pk a ps' ∧
      past c H ρ x ps = past c H ρ x ps' ++ recs ρ (((((G i.castSucc).pk, a), r) :: l).map (·.1)) ∧
      (∀ v ∈ (((G i.castSucc).pk, a), r) :: l, v.1.2 ∈ (G i.castSucc).entries) ∧
      (¬ ρ.Marked b.2 → ∀ e, Chain c H (G i.castSucc) e a.1 ((((G i.castSucc).pk, a), r) :: l)) ∧
      ∀ u ∈ seen, ∀ v ∈ (((G i.castSucc).pk, a), r) :: l, u.1 = v.1 → u.2 = v.2 := by
  obtain ⟨k, a, l, hk, ha, se, wk⟩ := D.walk i hk' hb
  have ha' : a ∈ (ρ.left (G i.castSucc) (G i.succ)).entries := mem_left.2 ⟨(mem_anchors.1 ha).1, .inl (mem_anchors.1 ha).2⟩
  obtain ⟨ps', m', e, tl⟩ := back_walk D.safe hk.1 se ha' wk h m
  have sub : a :: l ⊆ _ := List.cons_subset.2 ⟨ha', leads_mem wk⟩
  have ch := fun q => leads_chain (mem_anchors.1 ha).1 wk (mt ((D.pass.closed i).2.2.marks b hb).2 q)
  refine ⟨k, a, _, _, ps', hk, ha, (leads_name wk).symm, m', tl, by simpa [Function.comp_def] using e, fun v hv => ?_, ch,
    fun u hu v hv q => ?_⟩ <;>
  rw [← List.map_cons (f := fun b => (((G i.castSucc).pk, b), rk c H k (G i.castSucc).pk b))] at hv <;>
  obtain ⟨v, mv, rfl⟩ := List.mem_map.1 hv
  · exact left_sub.subset (sub mv)
  have := D.safe.ours u hu k hk.1 (q ▸ se v (sub mv))
  rwa [q] at this
theorem old (j : Fin (n + 1)) {k : Key} (hk : Has c H w.old.keys (G j).pk k) {b : F × Entry F C} (hb : b ∈ (G j).anchors)
    {ps : Olds S F Key C} (h : Tail c H ρ false x k (G j).pk b ps) (m : Seen c H seen x ps) :
    ∀ a ∈ past c H ρ x ps, a.2.2.epoch < (G j).start := by
  induction j using Fin.induction generalizing k b ps with
  | zero =>
    have : b.2.kind = .registered := by_contra fun q => by simpa [D.pass.first] using carried_of hb q
    rw [Tail, if_pos this] at h; simp [h, past, recs]
  | succ i ih =>
    unfold Tail at h
    split at h <;> rename_i q
    · simp [h, past, recs]
    · obtain ⟨k, a, r, l, ps', hk, ha, -, m', tl, e, mem, -⟩ := D.backward i hk (carried_of hb q) h m
      rw [e]
      refine List.forall_mem_append.2 ⟨fun z hz => (ih hk ha tl m' z hz).trans (D.pass.closed i).1, fun z hz => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (recs_sub hz)
      exact ((D.closed i).epochs _ (mem v hv)).2
/-- What an anchor leads back to, and the anchor itself if it is a record, begin all that later anchors of the name lead back to. -/
theorem root (hk : Has c H w.old.keys (G j).pk k) {a : F × Entry F C} (ha : a ∈ (G j).anchors) (i : Fin (n + 1)) (lt : j < i) :
    (∃ k' b, Has c H w.old.keys (G i).pk k' ∧ b ∈ (G i).carried ∧ uOf c H k' (G i).pk b = uOf c H k (G j).pk a) ∧
    ∀ k' b ps, Has c H w.old.keys (G i).pk k' → b ∈ (G i).carried → uOf c H k' (G i).pk b = uOf c H k (G j).pk a →
      Back c H ρ false x (dOf c H k' (G i).pk b) ps → Seen c H seen x ps → ∃ ps', Seen c H seen x ps' ∧
        Tail c H ρ false x k (G j).pk a ps' ∧ past c H ρ x ps' ++ recs ρ [((G j).pk, a)] ⊆ past c H ρ x ps := by
  induction i using Fin.induction with
  | zero => exact absurd lt (by simp)
  | succ i ih =>
    rcases (Fin.le_castSucc_iff.2 lt).eq_or_lt with rfl | lt'
    · refine ⟨D.forward i hk ha, fun k' b ps hk' hb u bk m => ?_⟩
      obtain ⟨κ, a', r, l, ps', hκ, ha', u', m', tl, e1, -⟩ := D.backward i hk' hb bk m
      obtain rfl := D.safe.key _ _ _ hk hκ
      obtain rfl := D.same hk ha' ha (u'.trans u)
      exact ⟨ps', m', tl, e1 ▸ ((List.prefix_append_right_inj _).2 (recs_head _ _)).subset⟩
    · obtain ⟨⟨κ, b, hκ, hb, u⟩, I⟩ := ih lt'
      refine ⟨u ▸ D.forward i hκ (carried_anchor hb), fun k' b' ps hk' hb' u' bk m => ?_⟩
      obtain ⟨κ', a', r, l, ps', hκ', ha', u'', m', tl, e1, -⟩ := D.backward i hk' hb' bk m
      obtain rfl := D.safe.key _ _ _ hκ hκ'
      obtain rfl := D.same hκ ha' (carried_anchor hb) (u''.trans (u'.trans u.symm))
      rw [Tail, if_neg (by simp [(mem_carried.1 hb).2])] at tl
      obtain ⟨ps'', m'', tl', sub⟩ := I κ a' ps' hκ hb u tl m'
      exact ⟨ps'', m'', tl', e1 ▸ List.Subset.trans sub (List.subset_append_left ..)⟩

variable {e : ℕ} {α : Answer Key S F C} (acc : Accepts c H ρ st w.shown (G j) e x α) (hs : rebuilt c H ρ x (G j).pk α ⊆ seen)
include acc hs
theorem absent {y : F} (q : α = .absent y) (hk : Has c H w.old.keys (G j).pk k) {a : F × Entry F C} (ha : a ∈ (G j).anchors)
    (u : uOf c H k (G j).pk a = H.name x) : e < a.2.epoch := by
  subst q
  obtain ⟨stop, au⟩ := D.audited j
  obtain ⟨k', hk', lb⟩ := lookup_label D.safe au hs acc
  exact at_none.1 (Option.map_eq_none_iff.1 acc.2.2.2) a (mem_anchors.1 ha).1
    (by rw [D.label hk ha, u, D.safe.key j _ _ hk hk']; exact lb.symm)
/-- A second walk in the generation of the first lookup. -/
theorem close (hk : Has c H w.old.keys (G j).pk k) {a : F × Entry F C} (ha : a ∈ (G j).anchors) (u : uOf c H k (G j).pk a = H.name x)
    {r : Key} {l : List (Placed S F C × Key)} (ch : Chain c H (G j) e a.1 ((((G j).pk, a), r) :: l))
    (eq : ∀ u ∈ seen, ∀ v ∈ (((G j).pk, a), r) :: l, u.1 = v.1 → u.2 = v.2) {ps : Olds S F Key C} (m : Seen c H seen x ps)
    (tl : Tail c H ρ false x k (G j).pk a ps) (up : Rising (past c H ρ x ps ++ recs ρ (((((G j).pk, a), r) :: l).map (·.1)))) :
    Fits st (history c H ρ x (G j).pk α) (upTo e (past c H ρ x ps ++ recs ρ (((((G j).pk, a), r) :: l).map (·.1)))) := by
  obtain ⟨stop, au⟩ := D.audited j
  have late {b : Placed S F C} (hb : b.2 ∈ (G j).entries) (lt : e < b.2.2.epoch) : b.2.2.kind ≠ .carried := fun q =>
    absurd (au.atStart _ (mem_carried.2 ⟨hb, q⟩) ▸ lt) (not_lt.2 acc.1)
  cases α with
  | absent y =>
    have lt := D.absent acc hs rfl hk ha u
    have nc := late (b := ((G j).pk, a)) ch.2.2.1 lt
    have : ps = [] := by
      have := (mem_anchors.1 ha).2; unfold Tail at tl; cases q : a.2.kind <;> simp_all
    subst this
    rw [List.map_cons, recs_cons (record_of nc)] at up ⊢
    rw [upTo_split (by simp [past, recs]) (up.right.late lt)]; exact .refl _
  | present y d chain ps' =>
    obtain ⟨k', b, r', l', hk', hb, rfl, u', tl', fo, ch', early, -, sub⟩ := present_ok D.safe au hs acc
    obtain rfl := D.safe.key j _ _ hk hk'
    obtain rfl := D.same hk ha hb (u.trans u'.symm)
    obtain ⟨rest, r1, r2⟩ := ch'.compare au.distinct ch early fun u hu => eq u (sub hu)
    rw [r1, recs_append, ← List.append_assoc] at up ⊢
    rw [history_present, fo]
    refine (upTo_split (List.forall_mem_append.2 ⟨fun z hz => (D.old j hk ha tl m z hz).le.trans acc.1, fun z hz => ?_⟩) ?_).symm ▸
      (tail_unique D.safe tl' tl (seen_present hs) m).append _
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (recs_sub hz); exact early v hv
    · cases rest with
      | nil => simp [recs]
      | cons z rest =>
        have := r2 z rfl
        have up := up.right
        rw [recs_cons (record_of (late this.2 this.1))] at up ⊢
        exact up.late this.1
omit D acc hs
variable (c H ρ w G seen j x st e α) in
/-- What holds in each generation after that of the first lookup. -/
def After (i : Fin (n + 1)) : Prop :=
  ((∃ y, α = .absent y) ∨ ∃ k b, Has c H w.old.keys (G i).pk k ∧ b ∈ (G i).carried ∧ uOf c H k (G i).pk b = H.name x) ∧
  ∀ k b ps, Has c H w.old.keys (G i).pk k → b ∈ (G i).carried → uOf c H k (G i).pk b = H.name x → ¬ ρ.Marked b.2 →
    Back c H ρ false x (dOf c H k (G i).pk b) ps → Seen c H seen x ps → Rising (past c H ρ x ps) → Clear ρ e (past c H ρ x ps) →
    Fits st (history c H ρ x (G j).pk α) (upTo e (past c H ρ x ps))
include D
theorem later {i : Fin (n + 1)} (lt : e < (G i).start) (I : After c H ρ w G seen j x st e α i) (hk : Has c H w.old.keys (G i).pk k)
    {a : F × Entry F C} (ha : a ∈ (G i).anchors) (u : uOf c H k (G i).pk a = H.name x) {ps : Olds S F Key C} (m : Seen c H seen x ps)
    (tl : Tail c H ρ false x k (G i).pk a ps) {r : Key} {l : List (Placed S F C × Key)}
    (mem : ∀ v ∈ (((G i).pk, a), r) :: l, v.1.2 ∈ (G i).entries)
    (up : Rising (past c H ρ x ps ++ recs ρ (((((G i).pk, a), r) :: l).map (·.1))))
    (cl : Clear ρ e (past c H ρ x ps ++ recs ρ (((((G i).pk, a), r) :: l).map (·.1)))) :
    Fits st (history c H ρ x (G j).pk α) (upTo e (past c H ρ x ps ++ recs ρ (((((G i).pk, a), r) :: l).map (·.1)))) := by
  obtain ⟨stop, au⟩ := D.audited i
  rw [upTo_late _ fun z hz => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (recs_sub hz); exact lt.trans_le (au.epochs _ (mem v hv)).1]
  unfold Tail at tl
  split at tl <;> rename_i q
  · rcases I.1 with ⟨y, rfl⟩ | ⟨k', b, hk', hb, u'⟩
    · rw [tl]; exact .refl _
    · obtain rfl := D.safe.key i _ _ hk hk'
      obtain rfl := D.same hk ha (carried_anchor hb) (u.trans u'.symm)
      simp [(mem_carried.1 hb).2] at q
  · refine I.2 k a ps hk (carried_of ha q) u (fun mk => ?_) tl m up.left fun z hz => cl z (List.mem_append_left _ hz)
    exact absurd (cl ((G i).pk, a) (List.mem_append_right _ (mem_recs.2 ⟨.head _, mk.record⟩)) mk)
      (not_le.2 (lt.trans_le (au.epochs _ (mem_anchors.1 ha).1).1))
include acc hs
theorem after (du : During G j e) (i : Fin (n + 1)) (lt : j < i) : After c H ρ w G seen j x st e α i := by
  refine ⟨?_, ?_⟩
  · cases α with
    | absent y => exact .inl ⟨y, rfl⟩
    | present y d chain ps' =>
      obtain ⟨_, au⟩ := D.audited j
      obtain ⟨k, a, -, -, hk, ha, -, u, -⟩ := present_ok D.safe au hs acc
      exact .inr (u ▸ (D.root (x := x) hk ha i lt).1)
  induction i using Fin.induction with
  | zero => exact absurd lt (by simp)
  | succ i ih =>
    intro k' b ps hk' hb u nm bk m up cl
    obtain ⟨k, a, r, l, ps', hk, ha, u', m', tl, e1, mem, ch, eq⟩ := D.backward i hk' hb bk m
    rw [e1] at up cl ⊢
    rcases (Fin.le_castSucc_iff.2 lt).eq_or_lt with rfl | lt'
    · exact D.close acc hs hk ha (u'.trans u) (ch nm e) eq m' tl up
    · refine D.later (du.2 _ lt') ⟨?_, ih lt'⟩ hk ha (u'.trans u) m' tl mem up cl
      cases α with
      | absent y => exact .inl ⟨y, rfl⟩
      | present y d chain ps' =>
        obtain ⟨_, au⟩ := D.audited j
        obtain ⟨k, a, -, -, hk, ha, -, u, -⟩ := present_ok D.safe au hs acc
        exact .inr (u ▸ (D.root (x := x) hk ha _ lt').1)
omit acc hs
variable {j' : Fin (n + 1)} {e' : ℕ} {α' : Answer Key S F C} (du' : During G j' e')
  (acc' : Accepts c H ρ false w.shown (G j') e' x α') (hs' : rebuilt c H ρ x (G j').pk α' ⊆ seen)
include du' acc' hs'
/-- An anchor of the name, with what it leads back to, is in each later history. -/
theorem rooted (jj : j ≤ j') (hk : Has c H w.old.keys (G j).pk k) {a : F × Entry F C} (ha : a ∈ (G j).anchors)
    (u : uOf c H k (G j).pk a = H.name x) (le : a.2.epoch ≤ e') : ∃ ps, Seen c H seen x ps ∧ Tail c H ρ false x k (G j).pk a ps ∧
      past c H ρ x ps ++ recs ρ [((G j).pk, a)] ⊆ history c H ρ x (G j').pk α' := by
  obtain ⟨stop, au⟩ := D.audited j'
  cases α' with
  | absent y' =>
    rcases jj.eq_or_lt with rfl | lt
    · exact absurd (D.absent acc' hs' rfl hk ha u) (not_lt.2 le)
    · obtain ⟨k', b, hk', hb, u'⟩ := (D.root (x := x) hk ha j' lt).1
      exact absurd (D.absent acc' hs' rfl hk' (carried_anchor hb) (u'.trans u)) (not_lt.2 (au.atStart b hb ▸ du'.1))
  | present y' d' chain' ps' =>
    obtain ⟨k', a', r, l, hk', ha', rfl, u', tl, fo, -⟩ := present_ok D.safe au hs' acc'
    rw [history_present, fo]
    rcases jj.eq_or_lt with rfl | lt
    · obtain rfl := D.safe.key j _ _ hk hk'
      obtain rfl := D.same hk ha ha' (u.trans u'.symm)
      exact ⟨ps', seen_present hs', tl, ((List.prefix_append_right_inj _).2 (recs_head _ _)).subset⟩
    · obtain ⟨⟨κ, b, hκ, hb, ub⟩, I⟩ := D.root (x := x) hk ha j' lt
      obtain rfl := D.safe.key _ _ _ hκ hk'
      obtain rfl := D.same hκ ha' (carried_anchor hb) (u'.trans (ub.trans u).symm)
      rw [Tail, if_neg (by simp [(mem_carried.1 hb).2])] at tl
      obtain ⟨ps, m, tl', sub⟩ := I κ a' ps' hκ hb ub tl (seen_present hs')
      exact ⟨ps, m, tl', List.Subset.trans sub (List.subset_append_left ..)⟩
theorem told {i : Fin (n + 1)} (le : i ≤ j') {b : F × Entry F C} (hb : b ∈ (G i).entries) (mk : ρ.Marked b.2)
    (hk : Has c H w.old.keys (G i).pk k) (lb : b.1 = lab c H k (G i).pk (H.name x)) : ((G i).pk, b) ∈ history c H ρ x (G j').pk α' := by
  have hc := mem_carried.2 ⟨hb, mk.1⟩
  obtain ⟨_, au⟩ := D.audited i
  have u : uOf c H k (G i).pk b = H.name x := by
    have := (D.label hk (carried_anchor hc)).symm.trans lb
    simpa [lab] using this
  obtain ⟨ps, -, -, sub⟩ := D.rooted du' acc' hs' le hk (carried_anchor hc) u (au.atStart b hc ▸ (D.mono.monotone le).trans du'.1)
  exact sub (List.mem_append_right _ (mem_recs.2 ⟨.head _, mk.record⟩))
variable (du : During G j e) (le : e ≤ e')
include acc hs du le
theorem order : j ≤ j' := not_lt.1 fun h => absurd (du'.2 j h) (not_lt.2 (du.1.trans le))
theorem grows (cl : Clear ρ e (history c H ρ x (G j').pk α')) :
    Fits st (history c H ρ x (G j).pk α) (upTo e (history c H ρ x (G j').pk α')) := by
  have jj := D.order acc hs du' acc' hs' du le
  obtain ⟨stop, au⟩ := D.audited j'
  cases α' with
  | absent y' =>
    cases α with
    | absent y => exact .refl _
    | present y d chain ps =>
      obtain ⟨_, au⟩ := D.audited j
      obtain ⟨k, a, r, l, hk, ha, -, u, -, -, -, early, -⟩ := present_ok D.safe au hs acc
      rcases jj.eq_or_lt with rfl | lt
      · exact absurd (D.absent acc' hs' rfl hk ha u) (not_lt.2 ((early _ (.head _)).trans le))
      · obtain ⟨_, au'⟩ := D.audited j'
        obtain ⟨k', b, hk', hb, u'⟩ := (D.root (x := x) hk ha j' lt).1
        exact absurd (D.absent acc' hs' rfl hk' (carried_anchor hb) (u'.trans u)) (not_lt.2 (au'.atStart b hb ▸ du'.1))
  | present y' d' chain' ps' =>
    obtain ⟨k, a, r, l, hk, ha, rfl, u, tl, fo, ch, -, -, sub⟩ := present_ok D.safe au hs' acc'
    have up : Rising _ := acc'.2.1
    rw [history_present, fo] at up cl ⊢
    rcases jj.eq_or_lt with rfl | lt
    · exact D.close acc hs hk ha u (ch.mono le) (fun u hu v hv => D.safe.both u hu v (sub hv)) (seen_present hs') tl up
    · exact D.later (du.2 _ lt) (D.after acc hs du j' lt) hk ha u (seen_present hs') tl ch.mem up cl
theorem stays : ∀ r ∈ history c H ρ x (G j).pk α, r.2.2.kind ≠ .update ∨ r.2.2.epoch < (G j).start → r ∈ history c H ρ x (G j').pk α' := by
  cases α with
  | absent y => simp [history, rebuilt]
  | present y d chain ps =>
    obtain ⟨_, au⟩ := D.audited j
    obtain ⟨k, a, r, l, hk, ha, -, u, tl, fo, ch, early, ups, -⟩ := present_ok D.safe au hs acc
    obtain ⟨ps', m, tl', sub⟩ := D.rooted du' acc' hs' (D.order acc hs du' acc' hs' du le) hk ha u ((early _ (.head _)).trans le)
    rw [history_present, fo]
    refine List.forall_mem_append.2 ⟨fun z hz _ => sub (List.mem_append_left _
      (Fits.sub (tail_unique D.safe tl tl' (seen_present hs) m) hz)), fun z hz q => ?_⟩
    obtain ⟨hz, rc⟩ := mem_recs.1 hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact sub (List.mem_append_right _ (mem_recs.2 ⟨.head _, rc⟩))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
      exact q.elim (absurd (ups v hv)) fun q => absurd q (not_lt.2 (au.epochs _ (ch.mem v (.tail _ hv))).1)
theorem spared (last : e + 1 = (G j').start) (kept : ∀ r ∈ history c H ρ x (G j).pk α, r.2.2.kind = .update →
    (G j).start ≤ r.2.2.epoch → ¬ ρ.out (G j').rest r.2.1) : Clear ρ e (history c H ρ x (G j').pk α') := by
  have lt : j < j' := D.mono.lt_iff_lt.1 (show (G j).start < (G j').start by have := du.1; omega)
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 ((Fin.zero_le _).trans_lt lt))
  obtain rfl : j = i.castSucc := (Fin.le_castSucc_iff.2 lt).eq_or_lt.elim id fun q => by
    have := du.2 _ q; have := (D.pass.closed i).1; omega
  have au := D.closed i
  have all : ∀ b ∈ (G i.castSucc).entries, b.2.epoch ≤ e := fun b hb => by have := (au.epochs b hb).2; omega
  obtain ⟨_, au'⟩ := D.audited i.succ
  cases α' with
  | absent y' => simp [Clear, history, rebuilt]
  | present y' d' chain' ps' =>
    obtain ⟨k', b, r', l', hk', hb, rfl, u', tl', fo', -, -, ups', -⟩ := present_ok D.safe au' hs' acc'
    rw [history_present, fo']
    refine List.forall_mem_append.2 ⟨fun z hz _ => by have := D.old _ hk' hb tl' (seen_present hs') z hz; omega, fun z hz mk => ?_⟩
    rcases List.mem_cons.1 (recs_sub hz) with rfl | hz; swap
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
      exact absurd ((ups' v hv).symm.trans mk.1) nofun
    have hc := mem_carried.2 ⟨(mem_anchors.1 hb).1, mk.1⟩
    obtain ⟨k, a, l, hk, ha, se, wk⟩ := D.walk i hk' hc
    have u : uOf c H k _ a = H.name x := (leads_name wk).symm.trans u'
    cases α with
    | absent y => exact absurd (D.absent acc hs rfl hk ha u) (not_lt.2 (all a (mem_anchors.1 ha).1))
    | present y d chain ps =>
      obtain ⟨κ, a', r, m, hκ, ha', rfl, u'', -, fo, ch, -, ups, sub⟩ := present_ok D.safe au hs acc
      obtain rfl := D.safe.key _ _ _ hk hκ
      obtain rfl := D.same hk ha ha' (u.trans u''.symm)
      rw [history_present, fo] at kept
      have pk : ∀ {y m}, Chain c H (G i.castSucc) e y m → ∀ v ∈ m, v.1.1 = (G i.castSucc).pk := fun {y m} ch => by
        induction m generalizing y with
        | nil => simp
        | cons v m ih => exact List.forall_mem_cons.2 ⟨ch.1, ih ch.2.2.2⟩
      have key {v} (hv : v ∈ (((G i.castSucc).pk, a), r) :: m) (q : v.1.2 ∈ (ρ.left (G i.castSucc) (G i.succ)).entries) :
          v.2 = rk c H k (G i.castSucc).pk v.1.2 := pk ch v hv ▸ D.safe.ours v (sub hv) k hk.1 (pk ch v hv ▸ se _ q)
      have ch' := ch.2.2.2
      rw [show r = _ from key (.head _) (mem_left.2 ⟨ch.2.2.1, .inl (mem_anchors.1 ha).2⟩)] at ch'
      refine absurd (((D.pass.closed i).2.2.marks b hc).1 mk) (leads_vacant au.distinct all wk
        ((D.pass.closed i).2.2.apart b hc) ch' fun v hv => ?_)
      have q := mem_left (ρ := ρ) (g' := G i.succ).2 ⟨ch.mem v (.tail _ hv), .inr (kept v.1 (List.mem_append_right _ (mem_recs.2
        ⟨List.mem_map_of_mem (.tail _ hv), record_of (by simp [ups v hv])⟩)) (ups v hv) (au.epochs _ (ch.mem v (.tail _ hv))).1)⟩
      exact ⟨q, ups v hv, key (.tail _ hv) q⟩
end Unbroken
theorem Fork.unbroken {P : Type} {o : Fork X Key S F Sh Ch C A P n} (h2 : ∀ s : Sh, s + s = 0) (p : o.Passes c H ρ w.shown γ)
    {ks : List Key} (sub : w.old.keys ⊆ ks) (nb : ∀ b ∈ o.suspects c H ρ ks, ¬ b.Holds c H)
    (good : ∀ (i : Fin n) k k', Has c H w.old.keys (o.g i.castSucc).pk k → Has c H w.old.keys (o.g i.succ).pk k' → ∃ k k',
      Has c H ks (o.g i.castSucc).pk k ∧ Has c H ks (o.g i.succ).pk k' ∧ ¬ t.Fooled (rows c H ρ k k' (o.closing i)) (γ i).1) :
    Unbroken c H ρ w o.g (rebuilt c H ρ o.x (o.g o.j).pk o.a ++ rebuilt c H ρ o.x (o.g o.j').pk o.a') γ o.top := by
  have s := safe (List.forall_mem_append.2 ⟨rebuilt_built _ _ _, rebuilt_built _ _ _⟩) nb
  refine ⟨h2, p.1, fun i k k' a b => ?_, fun j k k' a b => s.key j k k' ⟨sub a.1, a.2⟩ ⟨sub b.1, b.2⟩, s.both,
    fun a m k b => s.ours a m k (sub b), s.clients, s.tree⟩
  obtain ⟨κ, κ', a', b', n⟩ := good i k k' a b
  rwa [s.key _ _ _ ⟨sub a.1, a.2⟩ a', s.key _ _ _ ⟨sub b.1, b.2⟩ b']
theorem Fork.agrees {P : Type} {o : Fork X Key S F Sh Ch C A P n} (p : o.Passes c H ρ w.shown γ)
    (D : Unbroken c H ρ w o.g (rebuilt c H ρ o.x (o.g o.j).pk o.a ++ rebuilt c H ρ o.x (o.g o.j').pk o.a') γ o.top) : o.Agrees c H ρ :=
  let ⟨_, le, _, du, du', acc, acc'⟩ := p
  have l := List.subset_append_left ..
  have r := List.subset_append_right ..
  ⟨D.grows acc l du' acc' r du le, D.stays acc l du' acc' r du le, D.spared acc l du' acc' r du le⟩
theorem grows_proof : Grows := by
  intro X Key S F Sh Ch C Sd A P _ _ c t H ρ n o w γ ⟨_, h2⟩ p good nb
  rw [← old_keys] at nb ⊢
  have D := Fork.unbroken h2 p (List.Subset.refl _) nb fun i k k' a b => ⟨k, k', a, b, fun h => good i ⟨k, k', a.2, b.2, h⟩⟩
  exact ⟨Fork.agrees p D, fun i le b hb mk k m op lb =>
    D.told p.2.2.2.2.1 p.2.2.2.2.2.2 (List.subset_append_right ..) le hb mk ⟨m, op⟩ lb⟩
end Vrf.Transparency.Anchored.Changed
