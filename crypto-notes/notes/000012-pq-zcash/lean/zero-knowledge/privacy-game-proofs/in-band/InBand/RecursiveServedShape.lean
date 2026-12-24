import InBand.RecursivePlay
import InBand.GhostBuild
namespace PrivacyGame.Recursive
open PrunedLedger Hide
variable {U : Nat} {P : Params} {p : Side (sig U)}
local notation "G" => sig U
theorem sl_aux (l : List (Slot G × Nat)) : ((l.filterMap fun x => x.1.in?.map fun _ => x.2) ++
    (l.filterMap Slot.out?).map (·.1)).Perm (l.map (·.2)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases x with ⟨_ | _ | _, j⟩
    exacts [ih.cons j, List.perm_middle.trans (ih.cons j), List.perm_middle.trans (ih.cons j)]
theorem sl_perm (p : Side G) : (sl p).Perm (List.range p.slots.length) := by
  simpa [List.range_eq_range', sl, Side.outs] using sl_aux p.slots.zipIdx
theorem sl_nd (p : Side G) : (sl p).Nodup := (sl_perm p).nodup_iff.2 List.nodup_range
theorem ins_aux : ∀ (l : List (Slot G)) (k : Nat), List.Forall₂ (fun x j => k ≤ j ∧ l[j - k]? = some (.inp x))
    (l.filterMap Slot.in?) ((l.zipIdx k).filterMap fun x => x.1.in?.map fun _ => x.2)
  | [], _ => .nil
  | x :: l, k => by
    have := (ins_aux l (k + 1)).imp (S := fun y j => k ≤ j ∧ (x :: l)[j - k]? = some (.inp y)) fun y j a =>
      ⟨by omega, by rw [show j - k = j - (k + 1) + 1 by omega]; exact a.2⟩
    cases x
    exacts [.cons (by simp) this, this, this]
theorem sl_in {i : Nat} {x} (e : p.ins[i]? = some x) : p.slots[(sl p).getD i 0]? = some (.inp x) := by
  obtain ⟨j, a, -, b⟩ := (f2_get (ins_aux p.slots 0)).1 e
  simpa [sl, List.getD, get_app a] using b
theorem sl_out {i : Nat} {o} (e : p.outs[i]? = some o) : (sl p).getD (p.ins.length + i) 0 = o.1 := by
  simp [sl, List.getD, Side.ins, (ins_aux p.slots 0).length_eq, List.getElem?_append_right, e]
theorem sl_len (p : Side G) : p.ins.length + p.outs.length = p.slots.length := by
  simpa [sl, Side.ins, (ins_aux p.slots 0).length_eq] using (sl_perm p).length_eq
theorem outs_idx {i i' : Nat} {o o'} (e : p.outs[i]? = some o) (e' : p.outs[i']? = some o') (g : o.1 = o'.1) : i = i' := by
  have := (List.nodup_append.1 (sl_nd p)).2.1
  exact (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 e).1) this).1 (by simp [e, e', g])
theorem fullChain_flat (L : Chain) : (fullChain P L).flatten = L.flatten := by simp [fullChain]
theorem mem_keys {m} {κ : Key} : κ ∈ keysOf P m ↔ κ.Ok P m := by
  rcases κ with _ | ⟨_, _ | _⟩ | _ <;> simp [keysOf, Key.Ok]
theorem actAt_eq {E : Env U T} {e : Entry U T} {q : Nat} {z} (g : (e.ord E)[q]? = some z) : actAt E e q = z.2 := by
  simp [actAt, List.getD, g]
theorem word_form {y ℓ wd} {κ : Key} (o : κ.Ok P p.slots.length) : word (formOf P p y ℓ wd) κ = wd κ := by
  rcases κ with _ | ⟨_, _ | _⟩ | _ <;> simp_all [word, formOf, Key.Ok, Eff.a, List.getD]
theorem adrs_add (K : Book G) (t a w w') : adrs (K.add t a (.addr w)) w' = adrs K w' ++ if w = w' then [a] else [] := by
  simp only [adrs, Book.add, List.filter_append, List.map_append]; split <;> simp [*]
theorem adr_idx {K : Book G} {a w} (e : K.adr.lookup a = some w) : (adrs K w)[(adrs K w).idxOf a]? = some a :=
  List.getElem?_idxOf (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨look_mem e, by simp⟩, rfl⟩)
theorem f2_look {h : Hon U} {a} : ∀ l : List Hd, (∀ x ∈ l, ∃ y, h.notes.lookup x = some y ∧ y.a = a) →
    List.Forall₂ (fun x (y : Nat × Note T) => h.notes.lookup x = some ⟨a, y.1, y.2⟩) l
      (l.filterMap fun x => (h.notes.lookup x).map fun y => (y.k, y.N))
  | [], _ => .nil
  | x :: l, g => by
    obtain ⟨y, e, rfl⟩ := g x (.head _)
    simp only [List.filterMap_cons, e, Option.map_some]
    exact .cons e (f2_look l fun z m => g z (.tail _ m))
theorem mem_lands {C : Pub G} {a b x} (m : x ∈ lands C a b) :
    x.1 ∉ C.landed ∧ ∃ r ∈ a.ups, r.1.u = x.1 ∧ r.1.f = x.2 ∧ holds b r.2 := by
  simp only [lands, List.mem_filterMap, Option.map_eq_some_iff, List.mem_insertionSort, List.mem_filter,
    decide_eq_true_eq] at m
  obtain ⟨u, ⟨-, c⟩, r, e, rfl⟩ := m
  have := List.find?_some e; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨c, r, List.mem_of_find?_eq_some e, this.1, rfl, this.2⟩
theorem pk_adr (a b) : pkOf (adr a b) = a := by simp [pkOf, adr]
theorem ek_adr (a b) : ekOf (adr a b) = b ∨ ekOf (adr a b) = 0 := by unfold ekOf; split <;> simp [adr]
theorem seed_inj {k i j k' i' j'} (e : seed U k i j = seed U k' i' j') : k = k' ∧ i = i' ∧ j = j' := by
  simpa [seed, Nat.pair_eq_pair] using e
theorem oi_out {k : Nat} {o} (g : p.outs[k]? = some o) : oi p o.1 = k := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 g
  have := (List.nodup_append.1 (sl_nd p)).2.1.idxOf_getElem (i := k) (by simpa using l)
  rwa [List.getElem_map] at this
theorem opn_out {j o} (g : p.opn j = some o) : p.outs[oi p j]? = some (j, false, .inl o.1, o.2) := by
  unfold Side.opn at g; split at g <;> cases g
  obtain ⟨k, e⟩ := List.mem_iff_getElem?.1 (mem_outs.2 ⟨_, ‹_›, rfl⟩ : (j, false, .inl _, _) ∈ p.outs)
  rw [show oi p j = k from oi_out e]; exact e
theorem texts_len : (texts p).length = p.memo.length := by simp [texts]
theorem mem_full {l : List Nat} {j} : j ∈ l.filter (full p) ↔ j ∈ l ∧ ∃ o, p.opn j = some o ∧ pkOf o.1 ≠ 0 := by
  simp [full, Option.any_eq_true]
theorem ord_nd {l c} (d : l.Nodup) : (ord p c l).Nodup ∧ c ≤ (ord p c l).length := by
  have : (ord p c l).Nodup := List.nodup_append.2 ⟨(d.filter _).map_on fun j m j' m' e => by
      obtain ⟨-, o, a, -⟩ := mem_full.1 m; obtain ⟨-, o', a', -⟩ := mem_full.1 m'
      exact congrArg Prod.fst (Option.some.inj ((opn_out a).symm.trans (e ▸ opn_out a'))), List.nodup_range.filter _,
    fun a m b m' e => of_decide_eq_true (List.mem_filter.1 m').2 (e ▸ m)⟩
  refine ⟨this, List.length_range.ge.trans (List.nodup_range.subperm fun k m => ?_).length_le⟩
  by_cases e : k ∈ (l.filter (full p)).map (oi p)
  exacts [List.mem_append_left _ e, List.mem_append_right _ (List.mem_filter.2 ⟨m, decide_eq_true e⟩)]
theorem ord_perm {l} (d : l.Nodup) (r : Roomy p) : (ord p p.memo.length l).Perm (List.range p.memo.length) :=
  (List.perm_ext_iff_of_nodup (ord_nd d).1 List.nodup_range).2 fun k => ⟨fun m => (List.mem_append.1 m).elim (fun m => by
    obtain ⟨j, m', rfl⟩ := List.mem_map.1 m; obtain ⟨-, o, a, b⟩ := mem_full.1 m'
    exact List.mem_range.2 ((r _ (mem_zi (opn_out a))).resolve_right fun c => b (c.2 _ rfl))) fun m => (List.mem_filter.1 m).1,
    fun m => by
      by_cases e : k ∈ (l.filter (full p)).map (oi p)
      exacts [List.mem_append_left _ e, List.mem_append_right _ (List.mem_filter.2 ⟨m, decide_eq_true e⟩)]⟩
end PrivacyGame.Recursive
namespace PrivacyGame.Recursive
open PrunedLedger Hide
variable {U : Nat} {P : Params} {R : Pubr} {C : Pub (sig U)} {ps : List (Nat × Pay (sig U))}
local notation "G" => sig U
theorem shape_iff {H : Hist G} {β u p} (j : J H β) (a : H.pays.lookup u = some p)
    (c : (p false).common = (p true).common) (d) : Shape P R (p d) ↔ Shape P R (p false) := by
  cases d; rfl
  simp only [Side.common, Prod.mk.injEq] at c
  obtain ⟨-, τ, k, e⟩ := j.1.perm (look_mem a)
  simp only [Shape, ← c]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i l => ?_, fun h i l => ?_⟩
  · rw [(j.2.1 _ (look_mem a) i l).1]; exact h _ (e i l ▸ (k i).2 l)
  · have := h _ ((k.symm i).2 l)
    rwa [(j.2.1 _ (look_mem a) _ ((k.symm i).2 l)).1, ← e _ ((k.symm i).2 l), Equiv.apply_symm_apply] at this
theorem news_look {q x} (m : x ∈ C.news q) : (C.add P.E q).pays.lookup x.1 = some x.2 := by
  obtain ⟨y, e⟩ := look_some (List.mem_map_of_mem m)
  obtain ⟨u, p⟩ := x
  cases List.inj_on_of_nodup_map (news_nodup C q) (look_mem e) m rfl
  simp [Pub.add, List.lookup_append, (mem_news m).2.1, e]
theorem step_set {s t E rq h a q γ} : stepT P R s t E rq C h a (q.set γ) = stepT P R s t E rq C h a q := by
  rcases q with ⟨i, _⟩ | _ | _ | ⟨_ | _ | _, _⟩ | _ | _ <;> rfl
/-- if the plans of a Build have a served shape, they are named -/
def Named (P : Params) (R : Pubr) (C : Pub G) (q : Query G) : Prop := ∀ k x β, q = .build k x β → ∀ s,
  (∀ y ∈ C.vers false q, ∀ p ∈ (C.add P.E q).pays.lookup y.u, Shape P R (p s)) → ∀ y ∈ C.vers false q, y.u ∈ C.pays.map (·.1)
theorem early_spec (g : Ghost ps C) {q} (al : (C.real ps).allows P.E P.M (X P R) q) :
    Ghost ps (C.real (C.pays ++ early P R C q)) ∧ ((early P R C q).map (·.1)).Nodup ∧
    (∀ x ∈ early P R C q, C.pays.lookup x.1 = none ∧ ∀ d, (C.K d).pays.lookup x.1 = some (x.2 d) ∧ Shape P R (x.2 d) ∧
      (x.2 false).common = (x.2 d).common) ∧ (early P R C q = [] ∨ ∃ γ, J (C.real (C.pays ++ early P R C q)).toHist γ) ∧
    ∃ γ, (C.real (C.pays ++ early P R C q)).allows P.E P.M (X P R) (q.set γ) ∧
      Named P R (C.real (C.pays ++ early P R C q)) (q.set γ) := by
  have x : ∀ l γ, X P R ((C.real l).real ps) q = X P R (C.real l) (q.set γ) := fun _ _ => by cases q <;> rfl
  obtain ⟨γ, a⟩ := g.allows (x C.pays) al
  cases q <;> try (simp only [early, List.append_nil]; exact ⟨g, .nil, nofun, .inl trivial, γ, a, nofun⟩)
  rename_i k z β
  have a' := a
  simp only [Pub.allows, Query.set, Bool.and_eq_true, decide_eq_true_eq] at a'
  obtain ⟨⟨-, p⟩, -, j⟩ := a'
  have p := of_decide_eq_true (Bool.and_eq_true_iff.1 p).1
  have cm : ∀ x ∈ C.news (.build k z γ), ∃ y ∈ C.vers false (.build k z γ), y.u = x.1 ∧ (x.2 false).common = (x.2 true).common :=
    fun x m => by
      obtain ⟨y, b, e⟩ := List.mem_map.1 (mem_news m).1
      obtain ⟨_, c, d⟩ := p y b
      cases (news_look m).symm.trans (e ▸ c); exact ⟨y, b, e, d⟩
  simp only [early]; split
  · rename_i c
    have g' : Ghost ps (C.real (C.pays ++ C.news (.build k z β))) :=
      ⟨List.subset_append_of_subset_left _ g.1, g.pre _, g.3, ⟨γ, j.1, j.2.1⟩, g.5, add_nd g.nd' _⟩
    refine ⟨g', news_nodup .., fun x m => ⟨(mem_news m).2.1, fun d => ⟨(mem_news m).2.2 d, c x m d, by
      cases d; exacts [rfl, (cm x m).choose_spec.2.2]⟩⟩, .inr ?_, (g'.allows (x _) al).imp fun _ b => ⟨b, fun _ _ _ _ _ _ y m => ?_⟩⟩
    · obtain ⟨τ, b⟩ := adm_ex j
      exact (b.mono (H := ⟨_, C.forms, C.asks⟩) (H' := C.add P.E _) ⟨List.prefix_rfl, List.subset_append_left .., List.subset_append_left ..⟩).imp
        fun _ => And.left
    · obtain ⟨_, b, -⟩ := p y m; exact List.mem_map.2 ⟨_, look_mem b, rfl⟩
  · rename_i c
    simp only [List.append_nil]
    refine ⟨g, .nil, nofun, .inl trivial, γ, a, fun _ _ _ _ s sh => absurd (fun x m d => ?_) c⟩
    obtain ⟨y, b, e, f⟩ := cm x m
    exact (shape_iff j (news_look m) f d).2 ((shape_iff j (news_look m) f s).1 (sh y b _ (e ▸ news_look m)))
end PrivacyGame.Recursive
