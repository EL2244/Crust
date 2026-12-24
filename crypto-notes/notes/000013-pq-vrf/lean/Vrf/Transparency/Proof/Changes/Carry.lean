import Vrf.Transparency.Statement.Marks
import Vrf.Transparency.Proof.Histories.Grows
/-! # Lemmas 3 and 4 under the changed carry check -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored.Changed
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh Ch C Sd A : Type} [Field F] [AddCommGroup Sh] {c : Cipher Key F Sh} {t : Test Ch F Sh} {H : Hash X S F C Sd}
  {ρ : Rule F C A} {n : ℕ}

def Proved.old (w : Proved c t S) : Anchored.Proved c S := w.map fun x => ⟨(x.1.1.plain, x.1.2), x.2.1⟩
theorem old_shown (w : Proved c t S) : w.old.shown = w.shown.map (·.plain) := by simp [Proved.old, Proved.shown, Anchored.Proved.shown]
theorem old_keys (w : Proved c t S) : w.old.keys = w.keys := by
  simp [Proved.old, Proved.keys, Anchored.Proved.keys, keys, List.flatMap_map]
theorem witness {w : Proved c t S} {s : Says S F Sh Ch} (h : s ∈ w.shown) :
    ∃ k k', k ∈ w.old.keys ∧ k' ∈ w.old.keys ∧ rel c t s (k, k') := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨_, _, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hx, by simp⟩, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hx, by simp⟩, x.2⟩
theorem gives_eq (k : Key) (p : Pk S F) (a : F × Entry F C) : gives c H ρ k (p, a) =
    (ptr c H k p a, uOf c H k p a, if ρ.Record a.2 then H.digest (p, a) else dOf c H k p a) := by
  by_cases h : ρ.Record a.2 <;> simp [gives, Cipher.given, ptr, uOf, dOf, rk, h]
theorem record_of {a : Entry F C} (h : a.kind ≠ .carried) : ρ.Record a := .inl h
theorem Rule.Marked.record {a : Entry F C} (h : ρ.Marked a) : ρ.Record a := .inr h.2
theorem follow_built (x : X) (p : Pk S F) (y d : F) (l : List (Opening Key C)) :
    ∀ a ∈ (follow c H ρ x p y d l).1, Built c H a := by
  induction l generalizing y d with
  | nil => simp [follow]
  | cons o l ih => exact List.forall_mem_cons.2 ⟨rfl, ih _ _⟩
theorem follow_updates (x : X) (p : Pk S F) (y d : F) {l : List (Opening Key C)} (h : ∀ o ∈ l, o.kind = .update) :
    ∀ a ∈ (follow c H ρ x p y d l).1, a.1.2.2.kind = .update := by
  induction l generalizing y d with
  | nil => simp [follow]
  | cons o l ih => exact List.forall_mem_cons.2 ⟨h o (.head _), ih _ _ fun o m => h o (.tail _ m)⟩
theorem rebuilt_built (x : X) (p : Pk S F) (a : Answer Key S F C) : ∀ b ∈ rebuilt c H ρ x p a, Built c H b := by
  cases a with
  | absent y => simp [rebuilt]
  | present y d chain past =>
    refine List.forall_mem_append.2 ⟨fun b hb => ?_, follow_built _ _ _ _ _⟩
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hb; rfl

section Lookup
variable {w : Proved c t S} {G : Fin (n + 1) → Gen S F Sh C A} {seen : List (Placed S F C × Key)} {j : Fin (n + 1)} {x : X} {st : Bool}
  {e stop : ℕ}
theorem follow_chain (s : Safe c H w.old.keys G seen) (y d : F) (l : List (Opening Key C))
    (hs : (follow c H ρ x (G j).pk y d l).1 ⊆ seen)
    (h : ∀ b ∈ (follow c H ρ x (G j).pk y d l).1,
      ((G j).at e b.1.2.1).map (fun a => H.digest ((G j).pk, b.1.2.1, a)) = some (H.digest b.1))
    (v : (G j).at e (follow c H ρ x (G j).pk y d l).2 = none) :
    Chain c H (G j) e y (follow c H ρ x (G j).pk y d l).1 ∧ ∀ a ∈ (follow c H ρ x (G j).pk y d l).1, a.1.2.2.epoch ≤ e := by
  induction l generalizing y d with
  | nil => exact ⟨v, by simp [follow]⟩
  | cons o l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨a, ha, da⟩ := Option.map_eq_some_iff.1 h1
    have e1 := s.tree _ (hs (List.mem_cons_self ..)) j _ (at_some ha).1 da.symm
    have := ih _ _ (fun _ m => hs (List.mem_cons_of_mem _ m)) h2 v
    have e2 : (rebuild c H x (G j).pk y d o).2 = (y, a) := congrArg Prod.snd e1
    exact ⟨⟨rfl, rfl, e2 ▸ (at_some ha).1, this.1⟩, List.forall_mem_cons.2 ⟨by
      show (rebuild c H x (G j).pk y d o).2.2.epoch ≤ e
      rw [e2]; exact (at_some ha).2, this.2⟩⟩
variable (c H ρ) in
/-- The older records lead back from what the entry takes. -/
def Tail (st : Bool) (x : X) (k : Key) (p : Pk S F) (a : F × Entry F C) (ps : Olds S F Key C) : Prop :=
  if a.2.kind = .registered then ps = [] else Back c H ρ st x (dOf c H k p a) ps
variable [CharP F 2]
theorem present_ok (s : Safe c H w.old.keys G seen) (au : H.Audited w.old.shown (G j) stop) {y d : F} {chain past}
    (hs : rebuilt c H ρ x (G j).pk (.present y d chain past) ⊆ seen)
    (h : Accepts c H ρ st w.shown (G j) e x (.present y d chain past)) :
    ∃ k a r l, Has c H w.old.keys (G j).pk k ∧ a ∈ (G j).anchors ∧ a.1 = y ∧ uOf c H k (G j).pk a = H.name x ∧
      Tail c H ρ st x k (G j).pk a past ∧ (follow c H ρ x (G j).pk y d chain).1 = (((G j).pk, a), r) :: l ∧
      Chain c H (G j) e y ((((G j).pk, a), r) :: l) ∧ (∀ v ∈ (((G j).pk, a), r) :: l, v.1.2.2.epoch ≤ e) ∧
      (∀ v ∈ l, v.1.2.2.kind = .update) ∧ (((G j).pk, a), r) :: l ⊆ seen := by
  obtain ⟨-, -, -, o, l, rfl, k1, k2, bk, h1, h2⟩ := h
  have hs' : (follow c H ρ x (G j).pk y d (o :: l)).1 ⊆ seen := fun _ m => hs (List.mem_append_right _ m)
  have ch := follow_chain s y d _ hs' h1 (Option.map_eq_none_iff.1 h2)
  have an : (rebuild c H x (G j).pk y d o).2 ∈ (G j).anchors := mem_anchors.2 ⟨ch.1.2.2.1, k1⟩
  obtain ⟨k, hk, se, -⟩ := anchor_ok au an
  have op := opened (x := x) (p := (G j).pk) (y := y) (d := d) (o := o) (s.ours _ (hs' (List.mem_cons_self ..)) k hk.1 se)
  refine ⟨k, _, _, _, hk, an, rfl, op.1, ?_, rfl, ch.1, ch.2, follow_updates _ _ _ _ k2, hs'⟩
  unfold Tail; rw [op.2]
  show if o.kind = .registered then _ else _
  cases hk : o.kind <;> simp_all
theorem lookup_label (s : Safe c H w.old.keys G seen) (au : H.Audited w.old.shown (G j) stop) {a : Answer Key S F C}
    (hs : rebuilt c H ρ x (G j).pk a ⊆ seen) (h : Accepts c H ρ st w.shown (G j) e x a) :
    ∃ k, Has c H w.old.keys (G j).pk k ∧ a.label = lab c H k (G j).pk (H.name x) := by
  cases a with
  | absent y => obtain ⟨-, -, ⟨l, hl, m⟩, -⟩ := h; exact direct_ok au.even (old_shown w ▸ List.mem_map_of_mem hl) m
  | present y d chain past =>
    obtain ⟨k, a, -, -, hk, an, rfl, u, -⟩ := present_ok s au hs h
    exact ⟨k, hk, u ▸ (anchor_label s au hk an).2⟩
end Lookup

variable {w : Proved c t S} {g g' : Gen S F Sh C A} {k k' : Key} {γ : Ch × Sd}
theorem mem_left {a : F × Entry F C} : a ∈ (ρ.left g g').entries ↔ a ∈ g.entries ∧ (a.2.kind ≠ .update ∨ ¬ ρ.out g'.rest a.1) := by
  simp [Rule.left, Rule.kept]
theorem left_anchors : (ρ.left g g').anchors = g.anchors := by
  simp only [Rule.left, Rule.kept, Gen.anchors, List.filter_filter]
  exact List.filter_congr fun a _ => by by_cases h : a.2.kind = .update <;> simp [h]
theorem left_sub : (ρ.left g g').entries.Sublist g.entries := List.filter_sublist
variable (c H ρ k g) in
def given : List (Link F) := g.entries.map fun a => gives c H ρ k (g.pk, a)
theorem rows_perm : (rows c H ρ k k' (closing g g')).flatten.Perm (given c H ρ (ρ.left g g') k ++ taken c H (ρ.left g g') g' k k') := by
  simp only [rows, closing, given, taken, List.flatten_append, List.map_map, Function.comp_def, ← List.append_assoc, Rule.left]
  refine List.Perm.append ?_ (.of_eq (by induction g'.carried <;> simp [*]))
  induction ρ.kept g.entries g'.rest with
  | nil => simp
  | cons a l ih =>
    by_cases h : a.2.kind = .update
    · simpa [h] using (ih.cons _).trans List.perm_middle.symm
    · simpa [h] using ih
theorem forall₂_zipIdx {α β δ : Type} {r : β → δ → Prop} {φ : α → β} {f : ℕ → δ} {l : List α} {s : ℕ}
    (h : ∀ a ∈ l.zipIdx s, r (φ a.1) (f a.2)) : List.Forall₂ r (l.map φ) ((l.zipIdx s).map fun a => f a.2) := by
  induction l generalizing s with
  | nil => exact .nil
  | cons a l ih => exact .cons (h (a, s) (.head _)) (ih fun b m => h b (.tail _ m))
/-- The rows of the carry check under the two keys. -/
theorem shares (h2 : ∀ s : Sh, s + s = 0) (ca : Carried H ρ w.shown g g' γ)
    (u : ∀ κ, Has c H w.old.keys g.pk κ → κ = k) (u' : ∀ κ, Has c H w.old.keys g'.pk κ → κ = k') :
    (∀ a ∈ (ρ.left g g').entries, Sealed c H k g.pk a) ∧ ∃ s, List.Forall₂ (t γ.1) (rows c H ρ k k' (closing g g')) s ∧ s.sum = 0 := by
  let N := (ρ.left g g').entries.length + g'.carried.length
  let m : ℕ → Sh := fun i => c.short (c.E k' (H.pad γ.2 i))
  let f : ℕ → Sh := fun i => g'.share i + (m i + m ((i + 1) % N))
  have old : ∀ a ∈ (ρ.left g g').entries.zipIdx, Sealed c H k g.pk a.1 ∧ t γ.1 (gives c H ρ k (g.pk, a.1) ::
      if a.1.2.kind = .update then [takes c H k a.1.1 (g.pk, a.1)] else []) (f a.2) := fun a ha => by
    obtain ⟨l, hl, r⟩ := ca.old a ha
    obtain ⟨κ, κ', m1, m2, ⟨o1, o2, -⟩, ok⟩ := witness hl
    obtain rfl := u κ ⟨m1, o1⟩
    obtain rfl := u' κ' ⟨m2, o2⟩
    have := ok _ _ _ _ rfl _ r
    refine ⟨this.1, ?_⟩
    have := this.2
    simp only [carryRow, links, Hash.carryRow, if_true, Bool.not_true, Bool.false_or, decide_eq_true_eq, map_add] at this
    exact this
  have new : ∀ a ∈ g'.carried.zipIdx (ρ.left g g').entries.length,
      t γ.1 [takes c H k' (g'.closing a.1.1) (g'.pk, a.1)] (f a.2) := fun a ha => by
    obtain ⟨l, hl, r⟩ := ca.new a ha
    obtain ⟨κ, κ', m1, m2, ⟨o1, o2, -⟩, ok⟩ := witness hl
    obtain rfl := u' κ ⟨m1, o1⟩
    obtain rfl := u' κ' ⟨m2, o2⟩
    have := (ok _ _ _ _ rfl _ r).2
    simp only [carryRow, links, Hash.carryRow, if_true, Bool.not_false, Bool.true_or, Bool.false_eq_true, if_false, map_add] at this
    exact this
  refine ⟨fun a ha => ?_, ((ρ.left g g').entries.zipIdx.map fun a => f a.2) ++
    (g'.carried.zipIdx (ρ.left g g').entries.length).map fun a => f a.2, ?_, ?_⟩
  · rw [← List.zipIdx_map_fst 0 (ρ.left g g').entries] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (old b hb).1
  · simp only [rows, closing, List.map_map]
    exact List.rel_append (forall₂_zipIdx fun a ha => (old a ha).2) (forall₂_zipIdx new)
  have z : ∑ i ∈ Finset.range N, f i = 0 := by
    simp only [f, Finset.sum_add_distrib]; rw [sum_cycle m, h2, add_zero]; exact ca.sum
  have e0 := sum_zipIdx f (ρ.left g g').entries 0
  rw [zero_add] at e0
  rw [sum_zipIdx, e0] at z
  simpa using z

theorem leads_concat {a b : F × Entry F C} {l : List (F × Entry F C)} {z : Link F} : Leads c H ρ k g a (l ++ [b]) z ↔
    b ∈ g.entries ∧ b.2.kind = .update ∧ Leads c H ρ k g a l (takes c H k b.1 (g.pk, b)) ∧ gives c H ρ k (g.pk, b) = z := by
  induction l generalizing a with
  | nil => simp [Leads]
  | cons d l ih => simp only [List.cons_append, Leads, ih]; tauto
theorem leads_unique (nd : (given c H ρ g k).Nodup) {a a' : F × Entry F C} (ha : a ∈ g.anchors) (ha' : a' ∈ g.anchors)
    {l l' : List (F × Entry F C)} {z : Link F} (h : Leads c H ρ k g a l z) (h' : Leads c H ρ k g a' l' z) : a = a' ∧ l = l' := by
  have inj := fun {a b} => List.inj_on_of_nodup_map nd (x := a) (y := b)
  rw [mem_anchors] at ha ha'
  induction l using List.reverseRecOn generalizing l' z with
  | nil =>
    rcases l'.eq_nil_or_concat' with rfl | ⟨l', b, rfl⟩
    · exact ⟨inj ha.1 ha'.1 (h.trans (Eq.symm h')), rfl⟩
    · rw [leads_concat] at h'; exact absurd (inj ha.1 h'.1 (h.trans h'.2.2.2.symm) ▸ h'.2.1) ha.2
  | append_singleton l b ih =>
    rw [leads_concat] at h
    rcases l'.eq_nil_or_concat' with rfl | ⟨l', b', rfl⟩
    · exact absurd (inj ha'.1 h.1 (Eq.trans h' h.2.2.2.symm) ▸ h.2.1) ha'.2
    · rw [leads_concat] at h'
      obtain rfl := inj h.1 h'.1 (h.2.2.2.trans h'.2.2.2.symm)
      obtain ⟨r, rfl⟩ := ih h.2.2.1 h'.2.2.1
      exact ⟨r, rfl⟩
theorem leads_ends (nd : (given c H ρ g k).Nodup) (sub : given c H ρ g k ⊆ taken c H g g' k k') {a : F × Entry F C} (ha : a ∈ g.anchors) :
    ∃ b ∈ g'.carried, ∃ l, Leads c H ρ k g a l (takes c H k' (g'.closing b.1) (g'.pk, b)) := by
  by_contra no
  have all (m : ℕ) : ∃ b : {b // b ∈ g.entries}, ∃ l, l.length = m ∧ Leads c H ρ k g a l (gives c H ρ k (g.pk, b)) := by
    induction m with
    | zero => exact ⟨⟨a, (mem_anchors.1 ha).1⟩, [], rfl, rfl⟩
    | succ m ih =>
      obtain ⟨b, l, len, h⟩ := ih
      rcases List.mem_append.1 (sub (List.mem_map_of_mem b.2)) with t | t <;> obtain ⟨d, hd, e⟩ := List.mem_map.1 t
      · simp only [List.mem_filter, decide_eq_true_eq] at hd
        exact ⟨⟨d, hd.1⟩, l ++ [d], by simp [len], leads_concat.2 ⟨hd.1, hd.2, e ▸ h, rfl⟩⟩
      · exact absurd ⟨d, hd, l, e ▸ h⟩ no
  choose b l len h using all
  have : Finite {b // b ∈ g.entries} := g.entries.finite_toSet
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite b
  exact ne ((len i).symm.trans ((leads_unique nd ha ha (h i) (e ▸ h j)).2 ▸ len j))
theorem rotation (h2 : ∀ s : Sh, s + s = 0) (nd : (g.entries.map (·.1)).Nodup) (nd' : (g'.entries.map (·.1)).Nodup)
    (ca : Carried H ρ w.shown g g' γ) (good : ¬ t.Fooled (rows c H ρ k k' (closing g g')) γ.1)
    (u : ∀ κ, Has c H w.old.keys g.pk κ → κ = k) (u' : ∀ κ, Has c H w.old.keys g'.pk κ → κ = k') :
    (∀ a ∈ (ρ.left g g').entries, Sealed c H k g.pk a) ∧ ∃ σ : {a // a ∈ g.anchors} ≃ {a // a ∈ g'.carried},
      ∀ a, ∃ l, Leads c H ρ k (ρ.left g g') a.1 l (takes c H k' (g'.closing (σ a).1.1) (g'.pk, (σ a).1)) := by
  obtain ⟨se, z⟩ := shares h2 ca u u'
  refine ⟨se, ?_⟩
  have ndt : (taken c H (ρ.left g g') g' k k').Nodup := by
    refine List.Nodup.of_map Prod.fst ?_
    simp only [taken, takes_eq, List.map_append, List.map_map, Function.comp_def]
    refine List.nodup_append.2 ⟨nd.sublist ((List.filter_sublist.trans left_sub).map _), ca.distinct, fun y hy y' hy' e => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact ca.apart b hb a ha.1 ha.2 e.symm
  have len := taken_length (c := c) (H := H) (g := ρ.left g g') (k := k) (k' := k') (ca.count.trans (congrArg _ left_anchors.symm))
  have pe : (taken c H (ρ.left g g') g' k k').Perm (given c H ρ (ρ.left g g') k) :=
    perm_of_even ndt (by simpa [given, Anchored.given] using len) fun x _ od => good ⟨⟨x, by rw [rows_perm.count_eq]; convert od⟩, z⟩
  have ndg := pe.nodup_iff.1 ndt
  have la (a : {a // a ∈ g.anchors}) : a.1 ∈ (ρ.left g g').anchors := by rw [left_anchors]; exact a.2
  choose f m l h using fun a : {a // a ∈ g.anchors} => leads_ends ndg pe.symm.subset (la a)
  have : Finite {a // a ∈ g'.carried} := g'.carried.finite_toSet
  have inj : Function.Injective fun a => (⟨f a, m a⟩ : {a // a ∈ g'.carried}) := fun a b e =>
    Subtype.ext (leads_unique ndg (la a) (la b) (h a)
      (by have := h b; rwa [← show f a = f b from Subtype.ext_iff.1 e] at this)).1
  refine ⟨.ofBijective _ (inj.bijective_of_nat_card_le ?_), fun a => ⟨l a, h a⟩⟩
  rw [card_mem (l := g'.carried) ((List.Nodup.of_map _ nd').filter _), card_mem (l := g.anchors) ((List.Nodup.of_map _ nd).filter _)]
  exact ca.count.le
theorem lemma4_proof : Lemma4 := by
  intro X Key S F Sh Ch C Sd A _ _ c t H ρ w g g' stop stop' γ k k' ⟨_, h2⟩ au au' ca good nb m o m' o'
  rw [← old_keys] at nb m m'
  have s := safe (by simp) nb
  exact (rotation h2 au.distinct au'.distinct ca (fun h => good ⟨k, k', o, o', h⟩) (fun κ h => s.key 0 _ _ h ⟨m, o⟩)
    fun κ h => s.key 1 _ _ h ⟨m', o'⟩).2
end Vrf.Transparency.Anchored.Changed
