import Vrf.Transparency.Proof.Histories.Basic
/-! # Lemma 4 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating
section Sums
variable {α M : Type} [AddCommGroup M]
theorem sum_zipIdx (f : ℕ → M) (l : List α) (s : ℕ) :
    ∑ i ∈ Finset.range (s + l.length), f i = ∑ i ∈ Finset.range s, f i + ((l.zipIdx s).map fun a => f a.2).sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, ← add_assoc, add_right_comm, ih, Finset.sum_range_succ]; simp [add_assoc]
theorem sum_zipIdx_eq {f : ℕ → M} {φ : α → M} {l : List α} {s : ℕ} (h : ∀ a ∈ l.zipIdx s, f a.2 = φ a.1) :
    ((l.zipIdx s).map fun a => f a.2).sum = (l.map φ).sum := by
  rw [List.map_congr_left h]; conv_rhs => rw [← List.zipIdx_map_fst s l, List.map_map]
  rfl
theorem sum_cycle (f : ℕ → M) (N : ℕ) : ∑ i ∈ Finset.range N, f ((i + 1) % N) = ∑ i ∈ Finset.range N, f i := by
  cases N with
  | zero => rfl
  | succ N =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' f, Nat.mod_self]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i h => by rw [Nat.mod_eq_of_lt (by simpa using h)])
theorem sum_odd [BEq α] [LawfulBEq α] [DecidableEq α] (h2 : ∀ s : M, s + s = 0) (f : α → M) (l : List α) :
    ∑ z ∈ l.toFinset.filter fun z => Odd (l.count z), f z = (l.map f).sum := by
  rw [Finset.sum_list_map_count, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : ∀ m : ℕ, m • f z = if Odd m then f z else 0 := fun m => by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · simp [two_mul, add_nsmul, h2]
    · simp [two_mul, add_nsmul, h2]
  rw [e]; congr!
theorem sum_ite_filter (p : α → Prop) [DecidablePred p] (f : α → M) (l : List α) :
    (l.map fun a => if p a then f a else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
theorem perm_of_even [BEq α] [LawfulBEq α] {l l' : List α} (nd : l'.Nodup) (len : l.length = l'.length)
    (h : ∀ z ∈ l', ¬ Odd ((l ++ l').count z)) : l'.Perm l := by
  refine (List.subperm_of_subset nd fun z m => by_contra fun n => h z m ?_).perm_of_length_le len.le
  rw [List.count_append, List.count_eq_zero_of_not_mem n, List.count_eq_one_of_mem nd m]; simp
end Sums

variable {X Key S F Sh C Sd A : Type} [Field F] [AddCommGroup Sh] {c : Cipher Key F Sh} {H : Hash X S F C Sd} {n : ℕ}
  {w : Proved c S} {g g' : Gen S F Sh C A} {k k' : Key} {γ : (Fin 4 → F) × Sd}
variable (c H k k' g g') in
def given : List (Link F) := g.entries.map fun a => gives c H k (g.pk, a)
variable (c H k k' g g') in
def taken : List (Link F) := (g.entries.filter (·.2.kind = .update)).map (fun a => takes c H k a.1 (g.pk, a)) ++
  g'.carried.map fun a => takes c H k' (g'.closing a.1) (g'.pk, a)
variable (c H k k') in
/-- The challenge is bad under these two keys. -/
def Under (x : Closing S F C A) (γ : Fin 4 → F) : Prop := (oddLinks c H k k' x).Nonempty ∧ ∑ l ∈ oddLinks c H k k' x, c.G γ l = 0
theorem oddLinks_eq : oddLinks c H k k' (closing g g') = (given c H g k ++ taken c H g g' k k').toFinset.filter
    fun z => Odd ((given c H g k ++ taken c H g g' k k').count z) := by
  simp [oddLinks, closing, given, taken, Function.comp_def]
theorem taken_length (h : g'.carried.length = g.anchors.length) : (given c H g k).length = (taken c H g g' k k').length := by
  simp only [given, taken, List.length_append, List.length_map, h, Gen.anchors]
  rw [List.length_eq_length_filter_add (fun a => decide (a.2.kind = .update))]; simp

/-- The rows of the carry check under the two keys. -/
theorem rows (h2 : ∀ s : Sh, s + s = 0) (sum : ∑ i ∈ Finset.range (g.entries.length + g'.carried.length), g'.share i = 0)
    (co : ∀ a ∈ g.entries.zipIdx, ∃ l, .carry (H.pub g.pk) (H.pub g'.pk) γ.1 l ∈ w.shown ∧ H.carryRow g g' γ.2 true a.2 a.1 ∈ l)
    (cn : ∀ a ∈ g'.carried.zipIdx g.entries.length,
      ∃ l, .carry (H.pub g'.pk) (H.pub g'.pk) γ.1 l ∈ w.shown ∧ H.carryRow g g' γ.2 false a.2 a.1 ∈ l)
    (u : ∀ κ, Has c H w.keys g.pk κ → κ = k) (u' : ∀ κ, Has c H w.keys g'.pk κ → κ = k') :
    (∀ a ∈ g.entries, Sealed c H k g.pk a) ∧ ((given c H g k ++ taken c H g g' k k').map (c.G γ.1)).sum = 0 := by
  let N := g.entries.length + g'.carried.length
  let m : ℕ → Sh := fun i => c.short (c.E k' (H.pad γ.2 i))
  let f : ℕ → Sh := fun i => g'.share i + (m i + m ((i + 1) % N))
  have old : ∀ a ∈ g.entries.zipIdx, Sealed c H k g.pk a.1 ∧ f a.2 = c.G γ.1 (gives c H k (g.pk, a.1)) +
      if a.1.2.kind = .update then c.G γ.1 (takes c H k a.1.1 (g.pk, a.1)) else 0 := fun a ha => by
    obtain ⟨l, hl, r⟩ := co a ha
    obtain ⟨κ, κ', m1, m2, o1, o2, ok⟩ := witness hl
    obtain rfl := u κ ⟨m1, o1⟩
    obtain rfl := u' κ' ⟨m2, o2⟩
    refine ⟨(ok _ r).1, ?_⟩
    have := (ok _ r).2
    simp only [Hash.carryRow, if_true, Bool.not_true, Bool.false_or, decide_eq_true_eq, map_add] at this
    simp only [f]; rw [this, add_assoc, h2, add_zero]; rfl
  have new : ∀ a ∈ g'.carried.zipIdx g.entries.length, f a.2 = c.G γ.1 (takes c H k' (g'.closing a.1.1) (g'.pk, a.1)) := fun a ha => by
    obtain ⟨l, hl, r⟩ := cn a ha
    obtain ⟨κ, κ', m1, m2, o1, o2, ok⟩ := witness hl
    obtain rfl := u' κ ⟨m1, o1⟩
    obtain rfl := u' κ' ⟨m2, o2⟩
    have := (ok _ r).2
    simp only [Hash.carryRow, if_true, Bool.not_false, Bool.true_or, Bool.false_eq_true, if_false, map_add, zero_add] at this
    simp only [f]; rw [this, add_assoc, h2, add_zero]; rfl
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [← List.zipIdx_map_fst 0 g.entries] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (old b hb).1
  have z : ∑ i ∈ Finset.range N, f i = 0 := by
    simp only [f, Finset.sum_add_distrib]; rw [sum_cycle m, h2, add_zero]; exact sum
  have e0 := sum_zipIdx f g.entries 0
  rw [zero_add] at e0
  rw [sum_zipIdx, e0, sum_zipIdx_eq (φ := fun a => c.G γ.1 (gives c H k (g.pk, a)) +
      if a.2.kind = .update then c.G γ.1 (takes c H k a.1 (g.pk, a)) else 0) fun a ha => (old a ha).2,
    sum_zipIdx_eq (φ := fun a => c.G γ.1 (takes c H k' (g'.closing a.1) (g'.pk, a))) new, List.sum_map_add, sum_ite_filter] at z
  simpa [given, taken, Function.comp_def, add_assoc] using z

theorem leads_concat {a b : F × Entry F C} {l : List (F × Entry F C)} {z : Link F} : Leads c H k g a (l ++ [b]) z ↔
    b ∈ g.entries ∧ b.2.kind = .update ∧ Leads c H k g a l (takes c H k b.1 (g.pk, b)) ∧ gives c H k (g.pk, b) = z := by
  induction l generalizing a with
  | nil => simp [Leads]
  | cons d l ih => simp only [List.cons_append, Leads, ih]; tauto
theorem leads_unique (nd : (given c H g k).Nodup) {a a' : F × Entry F C} (ha : a ∈ g.anchors) (ha' : a' ∈ g.anchors)
    {l l' : List (F × Entry F C)} {z : Link F} (h : Leads c H k g a l z) (h' : Leads c H k g a' l' z) : a = a' ∧ l = l' := by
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
theorem leads_ends (nd : (given c H g k).Nodup) (sub : given c H g k ⊆ taken c H g g' k k') {a : F × Entry F C} (ha : a ∈ g.anchors) :
    ∃ b ∈ g'.carried, ∃ l, Leads c H k g a l (takes c H k' (g'.closing b.1) (g'.pk, b)) := by
  by_contra no
  have all (m : ℕ) : ∃ b : {b // b ∈ g.entries}, ∃ l, l.length = m ∧ Leads c H k g a l (gives c H k (g.pk, b)) := by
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
theorem card_mem {α : Type} {l : List α} (h : l.Nodup) : Nat.card {a // a ∈ l} = l.length := by
  rw [← List.toFinset_card_of_nodup h]; exact Nat.subtype_card _ fun _ => List.mem_toFinset

theorem rotation (h2 : ∀ s : Sh, s + s = 0) (nd : (g.entries.map (·.1)).Nodup) (nd' : (g'.entries.map (·.1)).Nodup)
    (ca : H.Carried w.shown g g' γ) (good : ¬ Under c H k k' (closing g g') γ.1)
    (u : ∀ κ, Has c H w.keys g.pk κ → κ = k) (u' : ∀ κ, Has c H w.keys g'.pk κ → κ = k') :
    (∀ a ∈ g.entries, Sealed c H k g.pk a) ∧ ∃ σ : {a // a ∈ g.anchors} ≃ {a // a ∈ g'.carried},
      ∀ a, ∃ l, Leads c H k g a.1 l (takes c H k' (g'.closing (σ a).1.1) (g'.pk, (σ a).1)) := by
  obtain ⟨se, z⟩ := rows h2 ca.sum ca.old ca.new u u'
  refine ⟨se, ?_⟩
  have ndt : (taken c H g g' k k').Nodup := by
    refine List.Nodup.of_map Prod.fst ?_
    simp only [taken, takes_eq, List.map_append, List.map_map, Function.comp_def]
    refine List.nodup_append.2 ⟨nd.sublist (List.filter_sublist.map _), ca.distinct, fun y hy y' hy' e => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy'
    exact ca.vacant b hb (e ▸ (List.filter_sublist.map _).subset hy)
  have pe : (taken c H g g' k k').Perm (given c H g k) := perm_of_even ndt (taken_length ca.count) fun x m od =>
    good ⟨⟨x, by rw [oddLinks_eq]; simp [m, -List.count_append, od]⟩, by rw [oddLinks_eq, sum_odd h2, z]⟩
  have ndg := pe.nodup_iff.1 ndt
  choose f m l h using fun a : {a // a ∈ g.anchors} => leads_ends ndg pe.symm.subset a.2
  have : Finite {a // a ∈ g'.carried} := g'.carried.finite_toSet
  have inj : Function.Injective fun a => (⟨f a, m a⟩ : {a // a ∈ g'.carried}) := fun a b e =>
    Subtype.ext (leads_unique ndg a.2 b.2 (h a) (by have := h b; rwa [← show f a = f b from Subtype.ext_iff.1 e] at this)).1
  refine ⟨.ofBijective _ (inj.bijective_of_nat_card_le ?_), fun a => ⟨l a, h a⟩⟩
  rw [card_mem (l := g'.carried) ((List.Nodup.of_map _ nd').filter _), card_mem (l := g.anchors) ((List.Nodup.of_map _ nd).filter _)]
  exact ca.count.le
theorem lemma4_proof : Lemma4 := by
  intro X Key S F Sh C Sd A _ _ c H w g g' stop stop' γ k k' ⟨_, h2⟩ au au' ca good nb m o m' o'
  have s := safe (by simp) nb
  exact (rotation h2 au.distinct au'.distinct ca (fun h => good ⟨k, k', o, o', h⟩) (fun κ h => s.key 0 _ _ h ⟨m, o⟩) fun κ h => s.key 1 _ _ h ⟨m', o'⟩).2
end Vrf.Transparency.Anchored
