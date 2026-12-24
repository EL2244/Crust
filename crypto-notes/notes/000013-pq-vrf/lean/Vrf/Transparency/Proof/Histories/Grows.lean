import Vrf.Transparency.Proof.Histories.Carry
/-! # Theorem 3, given the keys -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh C Sd A : Type} [Field F] [AddCommGroup Sh] {c : Cipher Key F Sh} {H : Hash X S F C Sd} {n : ℕ}
  {w : Proved c S} {G : Fin (n + 1) → Gen S F Sh C A} {seen : List (Placed S F C × Key)} {j : Fin (n + 1)} {x : X} {k : Key}
  {st : Bool}

def recs (l : List (Placed S F C)) : List (Placed S F C) := l.filter (·.2.2.kind ≠ .carried)
theorem recs_append (l l' : List (Placed S F C)) : recs (l ++ l') = recs l ++ recs l' := List.filter_append ..
theorem recs_cons {a : Placed S F C} (h : a.2.2.kind ≠ .carried) (l : List (Placed S F C)) : recs (a :: l) = a :: recs l := by
  simp [recs, h]
theorem recs_sub {l : List (Placed S F C)} : recs l ⊆ l := List.filter_sublist.subset
abbrev Olds (S F Key C : Type) := List (Pk S F × F × F × Opening Key C)
variable (c H x) in
def past (ps : Olds S F Key C) : List (Placed S F C) := recs (ps.reverse.map fun a => (older c H x a).1)
variable (c H x seen) in
def Seen (ps : Olds S F Key C) : Prop := ∀ a ∈ ps, older c H x a ∈ seen
def Rising (l : List (Placed S F C)) : Prop := (l.map (·.2.2.epoch)).Pairwise (· < ·)
theorem Rising.left {l l' : List (Placed S F C)} (h : Rising (l ++ l')) : Rising l := by
  simp only [Rising, List.map_append, List.pairwise_append] at h; exact h.1
theorem Rising.right {l l' : List (Placed S F C)} (h : Rising (l ++ l')) : Rising l' := by
  simp only [Rising, List.map_append, List.pairwise_append] at h; exact h.2.1
theorem Rising.late {a : Placed S F C} {l : List (Placed S F C)} {e : ℕ} (h : Rising (a :: l)) (lt : e < a.2.2.epoch) :
    ∀ b ∈ a :: l, e < b.2.2.epoch := by
  simp only [Rising, List.map_cons, List.pairwise_cons, List.forall_mem_map] at h
  exact List.forall_mem_cons.2 ⟨lt, fun b m => lt.trans (h.1 b m)⟩
def upTo (e : ℕ) (l : List (Placed S F C)) : List (Placed S F C) := l.filter (·.2.2.epoch ≤ e)
theorem upTo_split {e : ℕ} {l l' : List (Placed S F C)} (h : ∀ a ∈ l, a.2.2.epoch ≤ e) (h' : ∀ a ∈ l', e < a.2.2.epoch) :
    upTo e (l ++ l') = l := by
  rw [upTo, List.filter_append, List.filter_eq_self.2 (by simpa using h), List.filter_eq_nil_iff.2 (by simpa using h'),
    List.append_nil]
theorem upTo_late {e : ℕ} (l : List (Placed S F C)) {l' : List (Placed S F C)} (h' : ∀ a ∈ l', e < a.2.2.epoch) :
    upTo e (l ++ l') = upTo e l := by
  rw [upTo, List.filter_append, (List.filter_eq_nil_iff (l := l')).2 (by simpa using h'), List.append_nil, upTo]
def Fits {β : Type} (st : Bool) (h l : List β) : Prop := if st then h <:+ l else h = l
theorem Fits.refl {β : Type} (l : List β) : Fits st l l := by cases st <;> simp [Fits]
theorem Fits.append {β : Type} {h l : List β} (f : Fits st h l) (t : List β) : Fits st (h ++ t) (l ++ t) := by
  cases st
  · simp_all [Fits]
  · obtain ⟨u, rfl⟩ := f; exact ⟨u, by simp⟩
theorem history_present (p : Pk S F) (y d : F) (chain) (ps : Olds S F Key C) : (Answer.present y d chain ps).history c H x p =
    past c H x ps ++ recs ((follow c H x p y d chain).1.map (·.1)) := by
  simp [Answer.history, Answer.rebuilt, past, recs, older, Function.comp_def]
theorem past_cons (a) (ps : Olds S F Key C) : past c H x (a :: ps) = past c H x ps ++ recs [(older c H x a).1] := by
  simp [past, recs_append]
theorem seen_present {p : Pk S F} {y d : F} {chain} {ps : Olds S F Key C} (h : (Answer.present y d chain ps).rebuilt c H x p ⊆ seen) :
    Seen c H seen x ps := fun a m => h (List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_reverse.2 m, rfl⟩))

theorem back_unique (s : Safe c H w.keys G seen) {d : F} {ps ps' : Olds S F Key C} (h : Back c H st x d ps)
    (h' : Back c H false x d ps') (m : Seen c H seen x ps) (m' : Seen c H seen x ps') : Fits st (past c H x ps) (past c H x ps') := by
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
      have t := h.2.2; have t' := h'.2.2
      rw [p4, p3] at t
      split at t <;> rename_i q
      · rw [if_pos q] at t'
        exact ih t t' (fun b mb => m b (by simp [mb])) fun b mb => m' b (by simp [mb])
      · rw [if_neg q] at t'; rw [t, t']; exact .refl _
variable [CharP F 2]
theorem back_one (s : Safe c H w.keys G seen) (hk : k ∈ w.keys) {a : F × Entry F C} (ha : a ∈ (G j).entries)
    (se : Sealed c H k (G j).pk a) {ps : Olds S F Key C} (h : Back c H false x (gives c H k ((G j).pk, a)).2.2 ps) (m : Seen c H seen x ps) :
    ∃ ps', Seen c H seen x ps' ∧ past c H x ps = past c H x ps' ++ recs [((G j).pk, a)] ∧ Tail c H false x k (G j).pk a ps' := by
  rw [gives_eq] at h
  by_cases q : a.2.kind = .carried
  · exact ⟨ps, m, by simp [recs, q], by simpa [Tail, q] using h⟩
  · simp only [q, if_false] at h
    cases ps with
    | nil => exact absurd h (by simp [Back])
    | cons b ps =>
      have e1 : (older c H x b).1 = _ := s.tree _ (m b (by simp)) j a ha h.1
      refine ⟨ps, fun b mb => m b (by simp [mb]), by rw [past_cons, e1], ?_⟩
      have op := opened (x := x) (p := b.1) (y := b.2.1) (d := b.2.2.1) (o := b.2.2.2) (s.ours _ (m b (by simp)) k hk (e1 ▸ se))
      have e2 : (rebuild c H x b.1 b.2.1 b.2.2.1 b.2.2.2).2 = a := congrArg Prod.snd e1
      have e3 : b.1 = (G j).pk := congrArg Prod.fst e1
      have e4 : b.2.2.2.kind = a.2.kind := congrArg (·.2.2.kind) e1
      have t := h.2.2
      rw [e2, e3] at op
      rw [e4, ← op.2] at t
      unfold Tail
      cases hk : a.2.kind <;> simp_all
theorem back_walk (s : Safe c H w.keys G seen) (hk : k ∈ w.keys) (se : ∀ a ∈ (G j).entries, Sealed c H k (G j).pk a)
    {a : F × Entry F C} (ha : a ∈ (G j).entries) {l : List (F × Entry F C)} {z : Link F} (wk : Leads c H k (G j) a l z)
    {ps : Olds S F Key C} (h : Back c H false x z.2.2 ps) (m : Seen c H seen x ps) :
    ∃ ps', Seen c H seen x ps' ∧ past c H x ps = past c H x ps' ++ recs ((a :: l).map ((G j).pk, ·)) ∧ Tail c H false x k (G j).pk a ps' := by
  induction l generalizing a with
  | nil => exact back_one s hk ha (se a ha) (Eq.symm wk ▸ h) m
  | cons b l ih =>
    obtain ⟨p1, m1, e1, t1⟩ := ih wk.1 wk.2.2.2
    have : Back c H false x (gives c H k ((G j).pk, a)).2.2 p1 := by rw [wk.2.2.1]; simpa [Tail, wk.2.1, takes_eq] using t1
    obtain ⟨p2, m2, e2, t2⟩ := back_one s hk ha (se a ha) this m1
    exact ⟨p2, m2, by rw [e1, e2, List.append_assoc, ← recs_append]; rfl, t2⟩
theorem leads_name {g : Gen S F Sh C A} {a : F × Entry F C} {l : List (F × Entry F C)} {z : Link F} (h : Leads c H k g a l z) :
    z.2.1 = uOf c H k g.pk a := by
  induction l generalizing a with
  | nil => rw [← show _ = z from h, gives_eq]
  | cons b l ih => have := congrArg (·.2.1) h.2.2.1; simp only [gives_eq, takes_eq] at this; rw [this, ih h.2.2.2]
theorem leads_chain {g : Gen S F Sh C A} {a : F × Entry F C} (ha : a ∈ g.entries) {l : List (F × Entry F C)} {z : Link F}
    (h : Leads c H k g a l z) (v : z.1 ∉ g.entries.map (·.1)) (e : ℕ) :
    Chain c H g e a.1 ((a :: l).map fun b => ((g.pk, b), rk c H k g.pk b)) := by
  induction l generalizing a with
  | nil =>
    refine ⟨rfl, rfl, ha, at_none.2 fun b hb q => (v (List.mem_map.2 ⟨b, hb, ?_⟩)).elim⟩
    rw [← show _ = z from h, gives_eq]; exact q
  | cons b l ih =>
    have := congrArg (·.1) h.2.2.1; simp only [gives_eq, takes_eq] at this
    exact ⟨rfl, rfl, ha, (show c.E (rk c H k g.pk a) (H.points g.pk a.1 4) = b.1 from this) ▸ ih h.1 h.2.2.2⟩

variable (c H w G seen) in
/-- The audits pass, no challenge is bad and nothing breaks. -/
structure Unbroken (γ : Fin n → (Fin 4 → F) × Sd) (top : ℕ) : Prop where
  two : ∀ s : Sh, s + s = 0
  pass : H.Passes w.shown G γ top
  good : ∀ (i : Fin n) k k', Has c H w.keys (G i.castSucc).pk k → Has c H w.keys (G i.succ).pk k' →
    ¬ Under c H k k' (closing (G i.castSucc) (G i.succ)) (γ i).1
  safe : Safe c H w.keys G seen
variable {γ : Fin n → (Fin 4 → F) × Sd} {top : ℕ} (D : Unbroken c H w G seen γ top)
namespace Unbroken
include D
theorem audited (j : Fin (n + 1)) : ∃ stop, H.Audited w.shown (G j) stop := by
  induction j using Fin.lastCases with
  | last => exact ⟨_, D.pass.last⟩
  | cast i => exact ⟨_, (D.pass.closed i).2.1⟩
theorem mono : StrictMono fun j => (G j).start := Fin.strictMono_iff_lt_succ.2 fun i => (D.pass.closed i).1
theorem label (hk : Has c H w.keys (G j).pk k) {a : F × Entry F C} (ha : a ∈ (G j).anchors) :
    a.1 = lab c H k (G j).pk (uOf c H k (G j).pk a) := let ⟨_, au⟩ := D.audited j; (anchor_label D.safe au hk ha).2
theorem same (hk : Has c H w.keys (G j).pk k) {a b : F × Entry F C} (ha : a ∈ (G j).anchors) (hb : b ∈ (G j).anchors)
    (e : uOf c H k (G j).pk a = uOf c H k (G j).pk b) : a = b := let ⟨_, au⟩ := D.audited j
  same_label au.distinct (mem_anchors.1 ha).1 (mem_anchors.1 hb).1 (by rw [D.label hk ha, D.label hk hb, e])
theorem keys (i : Fin n) (h : (G i.castSucc).anchors ≠ [] ∨ (G i.succ).carried ≠ []) :
    ∃ k k', Has c H w.keys (G i.castSucc).pk k ∧ Has c H w.keys (G i.succ).pk k' := by
  have ct := (D.pass.closed i).2.2.count
  have : (G i.castSucc).anchors ≠ [] ∧ (G i.succ).carried ≠ [] := by
    simp only [← List.length_pos_iff] at *; omega
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ this.1
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ this.2
  obtain ⟨_, au⟩ := D.audited i.succ
  obtain ⟨k, hk, -⟩ := anchor_ok (D.pass.closed i).2.1 ha
  obtain ⟨k', hk', -⟩ := anchor_ok au (carried_anchor hb)
  exact ⟨k, k', hk, hk'⟩
theorem rotation (i : Fin n) {k k' : Key} (hk : Has c H w.keys (G i.castSucc).pk k) (hk' : Has c H w.keys (G i.succ).pk k') :
    (∀ a ∈ (G i.castSucc).entries, Sealed c H k (G i.castSucc).pk a) ∧
    ∃ σ : {a // a ∈ (G i.castSucc).anchors} ≃ {a // a ∈ (G i.succ).carried}, ∀ a, ∃ l,
      Leads c H k (G i.castSucc) a.1 l (takes c H k' ((G i.succ).closing (σ a).1.1) ((G i.succ).pk, (σ a).1)) :=
  let ⟨_, au⟩ := D.audited i.succ
  Anchored.rotation D.two (D.pass.closed i).2.1.distinct au.distinct (D.pass.closed i).2.2 (D.good i _ _ hk hk')
    (fun _ h => D.safe.key _ _ _ h hk) fun _ h => D.safe.key _ _ _ h hk'
theorem forward (i : Fin n) (hk : Has c H w.keys (G i.castSucc).pk k) {a : F × Entry F C} (ha : a ∈ (G i.castSucc).anchors) :
    ∃ k' b, Has c H w.keys (G i.succ).pk k' ∧ b ∈ (G i.succ).carried ∧ uOf c H k' (G i.succ).pk b = uOf c H k (G i.castSucc).pk a := by
  obtain ⟨-, k', -, hk'⟩ := D.keys i (.inl (List.ne_nil_of_mem ha))
  obtain ⟨-, σ, h⟩ := D.rotation i hk hk'
  obtain ⟨l, wk⟩ := h ⟨a, ha⟩
  exact ⟨k', _, hk', (σ ⟨a, ha⟩).2, leads_name wk⟩
theorem backward (i : Fin n) {k' : Key} (hk' : Has c H w.keys (G i.succ).pk k') {b : F × Entry F C} (hb : b ∈ (G i.succ).carried)
    {ps : Olds S F Key C} (h : Back c H false x (dOf c H k' (G i.succ).pk b) ps) (m : Seen c H seen x ps) :
    ∃ k a r, ∃ l : List (Placed S F C × Key), ∃ ps', Has c H w.keys (G i.castSucc).pk k ∧ a ∈ (G i.castSucc).anchors ∧
      uOf c H k (G i.castSucc).pk a = uOf c H k' (G i.succ).pk b ∧ Seen c H seen x ps' ∧ Tail c H false x k (G i.castSucc).pk a ps' ∧
      past c H x ps = past c H x ps' ++ recs (((((G i.castSucc).pk, a), r) :: l).map (·.1)) ∧
      (∀ e, Chain c H (G i.castSucc) e a.1 ((((G i.castSucc).pk, a), r) :: l)) ∧
      ∀ u ∈ seen, ∀ v ∈ (((G i.castSucc).pk, a), r) :: l, u.1 = v.1 → u.2 = v.2 := by
  obtain ⟨k, -, hk, -⟩ := D.keys i (.inr (List.ne_nil_of_mem hb))
  obtain ⟨se, σ, t⟩ := D.rotation i hk hk'
  obtain ⟨l, wk⟩ := t (σ.symm ⟨b, hb⟩)
  rw [σ.apply_symm_apply] at wk
  have ha := (σ.symm ⟨b, hb⟩).2
  generalize (σ.symm ⟨b, hb⟩).1 = a at wk ha
  obtain ⟨ps', m', e, tl⟩ := back_walk D.safe hk.1 se (mem_anchors.1 ha).1 wk h m
  have ch := leads_chain (mem_anchors.1 ha).1 wk ((D.pass.closed i).2.2.vacant b hb)
  refine ⟨k, a, _, _, ps', hk, ha, (leads_name wk).symm, m', tl, by simpa [Function.comp_def] using e, ch, fun u hu v hv q => ?_⟩
  have mv := (ch 0).mem v hv
  rw [← List.map_cons (f := fun b => (((G i.castSucc).pk, b), rk c H k (G i.castSucc).pk b))] at hv
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hv
  have := D.safe.ours u hu k hk.1 (q ▸ se v mv)
  rwa [q] at this
theorem old (j : Fin (n + 1)) {k : Key} (hk : Has c H w.keys (G j).pk k) {b : F × Entry F C} (hb : b ∈ (G j).anchors)
    {ps : Olds S F Key C} (h : Tail c H false x k (G j).pk b ps) (m : Seen c H seen x ps) : ∀ a ∈ past c H x ps, a.2.2.epoch < (G j).start := by
  induction j using Fin.induction generalizing k b ps with
  | zero =>
    have : b.2.kind = .registered := by
      have n1 := (mem_anchors.1 hb).2
      have n2 : b.2.kind ≠ .carried := fun q => by simpa [D.pass.first] using mem_carried.2 ⟨(mem_anchors.1 hb).1, q⟩
      cases q : b.2.kind <;> simp_all
    rw [Tail, if_pos this] at h; simp [h, past, recs]
  | succ i ih =>
    unfold Tail at h
    split at h <;> rename_i q
    · simp [h, past, recs]
    · have hc : b ∈ (G i.succ).carried := mem_carried.2 ⟨(mem_anchors.1 hb).1, by
        have := (mem_anchors.1 hb).2; cases q : b.2.kind <;> simp_all⟩
      obtain ⟨k, a, r, l, ps', hk, ha, -, m', tl, e, ch, -⟩ := D.backward i hk hc h m
      rw [e]
      refine List.forall_mem_append.2 ⟨fun z hz => (ih hk ha tl m' z hz).trans (D.pass.closed i).1, fun z hz => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (recs_sub hz)
      exact ((D.pass.closed i).2.1.epochs _ ((ch 0).mem v hv)).2

variable {e : ℕ} {α : Answer Key S F C} (acc : Accepts c H st w.shown (G j) e x α) (hs : α.rebuilt c H x (G j).pk ⊆ seen)
include acc hs
/-- A second walk in the generation of the first lookup. -/
theorem close (hk : Has c H w.keys (G j).pk k) {a : F × Entry F C} (ha : a ∈ (G j).anchors) (u : uOf c H k (G j).pk a = H.name x)
    {r : Key} {l : List (Placed S F C × Key)} (ch : Chain c H (G j) e a.1 ((((G j).pk, a), r) :: l))
    (eq : ∀ u ∈ seen, ∀ v ∈ (((G j).pk, a), r) :: l, u.1 = v.1 → u.2 = v.2) {ps : Olds S F Key C} (m : Seen c H seen x ps)
    (tl : Tail c H false x k (G j).pk a ps) (up : Rising (past c H x ps ++ recs (((((G j).pk, a), r) :: l).map (·.1)))) :
    Fits st (α.history c H x (G j).pk) (upTo e (past c H x ps ++ recs (((((G j).pk, a), r) :: l).map (·.1)))) := by
  obtain ⟨stop, au⟩ := D.audited j
  have late {b : Placed S F C} (hb : b.2 ∈ (G j).entries) (lt : e < b.2.2.epoch) : b.2.2.kind ≠ .carried := fun q =>
    absurd (au.atStart _ (mem_carried.2 ⟨hb, q⟩) ▸ lt) (not_lt.2 acc.1)
  cases α with
  | absent y =>
    obtain ⟨k', hk', lb⟩ := lookup_label D.safe au hs acc
    have : a.1 = y := by rw [D.label hk ha, u, D.safe.key j _ _ hk hk']; exact lb.symm
    have lt := at_none.1 (Option.map_eq_none_iff.1 acc.2.2.2) a ch.2.2.1 this
    have nc := late (b := ((G j).pk, a)) ch.2.2.1 lt
    have : ps = [] := by
      have := (mem_anchors.1 ha).2; unfold Tail at tl; cases q : a.2.kind <;> simp_all
    subst this
    rw [List.map_cons, recs_cons nc] at up ⊢
    rw [upTo_split (by simp [past, recs]) (up.right.late lt)]; exact .refl _
  | present y d chain ps' =>
    obtain ⟨k', b, r', l', hk', hb, rfl, u', tl', fo, ch', early⟩ := present_ok D.safe au hs acc
    obtain rfl := D.safe.key j _ _ hk hk'
    obtain rfl := D.same hk ha hb (u.trans u'.symm)
    obtain ⟨rest, r1, r2⟩ := ch'.compare au.distinct ch early fun u hu => eq u (hs (List.mem_append_right _ hu))
    have pe : Fits st (past c H x ps') (past c H x ps) := by
      unfold Tail at tl tl'
      split at tl <;> rename_i q
      · rw [if_pos q] at tl'; rw [tl, tl']; exact .refl _
      · rw [if_neg q] at tl'; exact back_unique D.safe tl' tl (seen_present hs) m
    rw [r1, recs_append, ← List.append_assoc] at up ⊢
    rw [history_present]
    refine (upTo_split (List.forall_mem_append.2 ⟨fun z hz => (D.old j hk ha tl m z hz).le.trans acc.1, fun z hz => ?_⟩) ?_).symm ▸
      pe.append _
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (recs_sub hz); exact early v hv
    · cases rest with
      | nil => simp [recs]
      | cons z rest =>
        have := r2 z rfl
        have up := up.right
        rw [recs_cons (late this.2 this.1)] at up ⊢
        exact up.late this.1
omit D acc hs
variable (c H w G seen j x st e α) in
/-- What holds in each generation after that of the first lookup. -/
def After (i : Fin (n + 1)) : Prop :=
  (α.history c H x (G j).pk = [] ∧ (∃ y, α = .absent y) ∨
    ∃ k b, Has c H w.keys (G i).pk k ∧ b ∈ (G i).carried ∧ uOf c H k (G i).pk b = H.name x) ∧
  ∀ k b ps, Has c H w.keys (G i).pk k → b ∈ (G i).carried → uOf c H k (G i).pk b = H.name x →
    Back c H false x (dOf c H k (G i).pk b) ps → Seen c H seen x ps → Rising (past c H x ps) → Fits st (α.history c H x (G j).pk) (upTo e (past c H x ps))
include D
theorem later {i : Fin (n + 1)} (lt : e < (G i).start) (I : After c H w G seen j x st e α i) (hk : Has c H w.keys (G i).pk k)
    {a : F × Entry F C} (ha : a ∈ (G i).anchors) (u : uOf c H k (G i).pk a = H.name x) {ps : Olds S F Key C} (m : Seen c H seen x ps)
    (tl : Tail c H false x k (G i).pk a ps) {y : F} {e' : ℕ} {l : List (Placed S F C × Key)} (ch : Chain c H (G i) e' y l)
    (up : Rising (past c H x ps ++ recs (l.map (·.1)))) :
    Fits st (α.history c H x (G j).pk) (upTo e (past c H x ps ++ recs (l.map (·.1)))) := by
  obtain ⟨stop, au⟩ := D.audited i
  rw [upTo_late _ fun z hz => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (recs_sub hz); exact lt.trans_le (au.epochs _ (ch.mem v hv)).1]
  unfold Tail at tl
  split at tl <;> rename_i q
  · rcases I.1 with h | ⟨k', b, hk', hb, u'⟩
    · rw [tl, h.1]; exact .refl _
    · obtain rfl := D.safe.key i _ _ hk hk'
      obtain rfl := D.same hk ha (carried_anchor hb) (u.trans u'.symm)
      simp [(mem_carried.1 hb).2] at q
  · exact I.2 k a ps hk (mem_carried.2 ⟨(mem_anchors.1 ha).1, by
      have := (mem_anchors.1 ha).2; cases q : a.2.kind <;> simp_all⟩) u tl m up.left
include acc hs
theorem after (du : During G j e) (i : Fin (n + 1)) (lt : j < i) : After c H w G seen j x st e α i := by
  induction i using Fin.induction with
  | zero => exact absurd lt (by simp)
  | succ i ih =>
    rcases (Fin.le_castSucc_iff.2 lt).eq_or_lt with rfl | lt'
    · refine ⟨?_, fun k' b ps hk' hb u bk m up => ?_⟩
      · cases α with
        | absent y => exact .inl ⟨rfl, y, rfl⟩
        | present y d chain ps' =>
          obtain ⟨k, a, -, -, hk, ha, -, u, -⟩ := present_ok D.safe (D.pass.closed i).2.1 hs acc
          exact .inr (u ▸ D.forward i hk ha)
      · obtain ⟨k, a, r, l, ps', hk, ha, u', m', tl, e1, ch, eq⟩ := D.backward i hk' hb bk m
        rw [e1] at up ⊢
        exact D.close acc hs hk ha (u'.trans u) (ch e) eq m' tl up
    · have I := ih lt'
      refine ⟨I.1.imp id fun ⟨k, a, hk, ha, u⟩ => u ▸ D.forward i hk (carried_anchor ha), fun k' b ps hk' hb u bk m up => ?_⟩
      obtain ⟨k, a, r, l, ps', hk, ha, u', m', tl, e1, ch, eq⟩ := D.backward i hk' hb bk m
      rw [e1] at up ⊢
      exact D.later (du.2 _ lt') I hk ha (u'.trans u) m' tl (ch 0) up
theorem grows (du : During G j e) {j' : Fin (n + 1)} {e' : ℕ} {α' : Answer Key S F C} (le : e ≤ e') (du' : During G j' e')
    (acc' : Accepts c H false w.shown (G j') e' x α') (hs' : α'.rebuilt c H x (G j').pk ⊆ seen) :
    Fits st (α.history c H x (G j).pk) (upTo e (α'.history c H x (G j').pk)) := by
  have jj : j ≤ j' := not_lt.1 fun h => absurd (du'.2 j h) (not_lt.2 (du.1.trans le))
  obtain ⟨stop, au⟩ := D.audited j'
  cases α' with
  | absent y' =>
    obtain ⟨k', hk', lb⟩ := lookup_label D.safe au hs' acc'
    have no {k a} (hk : Has c H w.keys (G j').pk k) (ha : a ∈ (G j').anchors) (u : uOf c H k (G j').pk a = H.name x) :
        e' < a.2.epoch := at_none.1 (Option.map_eq_none_iff.1 acc'.2.2.2) a (mem_anchors.1 ha).1 (by
      rw [D.label hk ha, u, D.safe.key j' _ _ hk hk']; exact lb.symm)
    rcases jj.eq_or_lt with rfl | lt
    · cases α with
      | absent y => exact .refl _
      | present y d chain ps =>
        obtain ⟨k, a, r, l, hk, ha, -, u, -, fo, -, early⟩ := present_ok D.safe au hs acc
        exact absurd (no hk ha u) (not_lt.2 ((early _ (fo ▸ List.mem_cons_self ..)).trans le))
    · rcases (D.after acc hs du j' lt).1 with h | ⟨k, b, hk, hb, u⟩
      · rw [h.1]; exact .refl _
      · exact absurd (no hk (carried_anchor hb) u) (not_lt.2 (au.atStart b hb ▸ du'.1))
  | present y' d' chain' ps' =>
    obtain ⟨k, a, r, l, hk, ha, rfl, u, tl, fo, ch, -⟩ := present_ok D.safe au hs' acc'
    have up : Rising _ := acc'.2.1
    rw [history_present] at up ⊢
    rcases jj.eq_or_lt with rfl | lt
    · have sub : (((G j).pk, a), r) :: l ⊆ seen := fun _ m => hs' (List.mem_append_right _ (fo ▸ m))
      rw [fo] at up ch ⊢
      exact D.close acc hs hk ha u (ch.mono le) (fun u hu v hv => D.safe.both u hu v (sub hv)) (seen_present hs') tl up
    · exact D.later (du.2 _ lt) (D.after acc hs du j' lt) hk ha u (seen_present hs') tl ch up
end Unbroken
theorem Fork.agrees {P : Type} {o : Fork X Key S F Sh C A P n} (h2 : ∀ s : Sh, s + s = 0) (p : o.Passes c H w.shown γ) {ks : List Key}
    (sub : w.keys ⊆ ks) (nb : ∀ b ∈ o.suspects c H ks, ¬ b.Holds c H)
    (good : ∀ i : Fin n, ∃ k k', Has c H ks (o.g i.castSucc).pk k ∧ Has c H ks (o.g i.succ).pk k' ∧ ¬ Under c H k k' (o.closing i) (γ i).1) :
    o.Agrees c H := by
  obtain ⟨p, le, _, du, du', acc, acc'⟩ := p
  have s := safe (List.forall_mem_append.2 ⟨rebuilt_built _ _ _, rebuilt_built _ _ _⟩) nb
  refine Unbroken.grows ⟨h2, p, fun i k k' a b => ?_, fun j k k' a b => s.key j k k' ⟨sub a.1, a.2⟩ ⟨sub b.1, b.2⟩, s.both,
    fun a m k b => s.ours a m k (sub b), s.clients, s.tree⟩ acc (List.subset_append_left ..) du le du' acc' (List.subset_append_right ..)
  obtain ⟨κ, κ', a', b', n⟩ := good i
  rwa [s.key _ _ _ ⟨sub a.1, a.2⟩ a', s.key _ _ _ ⟨sub b.1, b.2⟩ b']
theorem grows_proof : Grows := by
  intro X Key S F Sh C Sd A P _ _ c H n o w γ ⟨_, h2⟩ ⟨p, le, _, du, du', acc, acc'⟩ good nb
  have s := safe (List.forall_mem_append.2 ⟨rebuilt_built _ _ _, rebuilt_built _ _ _⟩) nb
  exact Unbroken.grows ⟨h2, p, fun i k k' a b h => good i ⟨k, k', a.2, b.2, h⟩, s⟩ acc (List.subset_append_left ..) du le du' acc' (List.subset_append_right ..)
end Vrf.Transparency.Anchored
