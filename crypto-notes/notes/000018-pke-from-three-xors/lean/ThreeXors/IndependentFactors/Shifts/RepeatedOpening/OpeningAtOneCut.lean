import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PostingOneFactor

/-! # Opening many vertices at one cut

Definition 23.14 and Lemma 23.15, after the core terms of Lemma 23.5. Posting leaves a sum of many opened vertices, each
multiplied by a cofactor. Their products merge into one product of each type, plus a remainder
(`Forest.sum_opened_mul`). If the vertices have the same cut, then the merged factors respect it, and if they have
different names, then the cross terms in the remainder gain the set of a short term. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {Src Ty Cmp : Type}

/-- Sets of at most `n` nodes of the set system. -/
abbrev Nodes (Nd : Type) (n : ℕ) : Type := {s : Finset Nd // s.card ≤ n}

/-- A set of nodes is a consistent term, for any pool. -/
theorem Nodes.fresh {n : ℕ} (m : Nodes Nd n) {own : Lit Nd C → Prop} : Fresh own n (m.1.image .node) :=
  ⟨by simp [NoClash], Finset.card_image_le.trans m.2, by grind⟩

/-- The pool of the literals of one region code. -/
def OfCode (c : C.Region) (l : Lit Nd C) : Prop := source l = some (.inl c)

namespace CutLaw
variable (L : CutLaw σ Src Ty Cmp)

/-- A core term consists of the literal of a source and a type, and a few nodes. The factors of a generator respect its
cut inside the set of such a term. -/
noncomputable def coreTerm (so : Src) (ty : Ty) (m : Nodes Nd L.size) : Finset (Lit Nd C) :=
  insert (L.cell so ty) (m.1.image .node)

/-- A core term is consistent, and only one of its literals is not a node. -/
theorem coreTerm_fresh (so ty m) : Fresh (· = L.cell so ty) (L.size + 1) (L.coreTerm so ty m) :=
  m.fresh.insert rfl (by simp)

/-- A core term is a short term from the pool of its source (Lemma 23.5). -/
theorem coreTerm_fresh_own (so ty m) : Fresh (L.own so) (L.size + 1) (L.coreTerm so ty m) :=
  (L.coreTerm_fresh so ty m).mono (fun _ e => e ▸ L.own_cell so ty) le_rfl

/-- Two core terms with the same source and type are consistent with each other (Lemma 23.5). -/
theorem coreTerm_union_fresh (so ty m m') :
    Fresh (L.own so) (2 * L.size + 1) (L.coreTerm so ty m ∪ L.coreTerm so ty m') := by
  rw [two_mul, coreTerm, coreTerm, Finset.insert_union, Finset.union_insert, Finset.insert_idem]
  exact (m.fresh.union_of_not_clash m'.fresh (by simp)).insert (L.own_cell so ty)
    (by simp [or_imp, forall_and])

/-- **Lemma 23.5.** Every window of a factor of the generator contains its side of the cut, within the set of some core
term. -/
theorem exists_coreTerm_subset (so n S r w) :
    ∃ m, σ.meet (L.coreTerm so r.1 m) ∩ cutSide S r.2 ⊆ L.win so n S (some r, w) := by
  have fresh := L.core_fresh so n S r w
  have inj : (Lit.node : Nd → Lit Nd C).Injective := fun _ _ => Lit.node.inj
  refine ⟨⟨(L.core so n S r w).preimage .node inj.injOn, le_trans ?_ fresh.card_le⟩,
    (Finset.inter_subset_inter_right (System.meet_antitone fun l hl => ?_)).trans (L.core_subset so n S r w)⟩
  · exact Finset.card_le_card_of_injOn .node (fun _ => Finset.mem_preimage.1) inj.injOn
  · obtain ⟨ν, rfl⟩ | rfl := fresh.mem l hl <;> simp [coreTerm, *]

end CutLaw

namespace Forest
variable {L : CutLaw σ Src Ty Cmp} {Rt Rc : Type} (F : Forest L Rt Rc) [Fintype Ty] [Fintype Cmp] {K : Type}
  (s : Finset K) (ν : K → F.Node) (b : K → Poly X F.Node)

/-- The merged left factor of type `ty` (Definition 23.14). It takes in the cofactors `b k` of the vertices `ν k`. -/
noncomputable def openLeft (ty : Ty) : Poly X F.Node := ∑ k ∈ s, b k * F.word (ν k) (some (ty, 0))

/-- The merged right factor of type `ty`. -/
noncomputable def openRight (ty : Ty) : Poly X F.Node := ∑ k ∈ s, F.word (ν k) (some (ty, 1))

/-- The remainder of the merging. It has the first summands of the opened vertices and the cross terms between different
vertices, each times a cofactor. -/
noncomputable def openRest : Poly X F.Node := ∑ k ∈ s, b k *
  (F.word (ν k) none + ∑ ty, ∑ k' ∈ s with k' ≠ k, F.word (ν k) (some (ty, 0)) * F.word (ν k') (some (ty, 1)))

/-- **Lemma 23.15(a).** A sum of opened vertices times cofactors is one product of each type, plus the remainder. -/
theorem sum_opened_mul : ∑ k ∈ s, F.opened (ν k) * b k =
    ∑ ty, F.openLeft s ν b ty * F.openRight s ν ty + F.openRest s ν b := by
  simp only [openLeft, openRest, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [opened, openRight, ← Finset.add_sum_erase s _ hk, Finset.filter_ne', mul_assoc, ← Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  rw [add_assoc, add_left_comm _ (b k * F.word _ none), CharTwo.add_self_eq_zero]
  ring

/-- **Definition 23.14.** The vertices are alike: they have the class `c`, the cut `S`, windows that contain `D`, and
different names. -/
structure Alike (c : NodeClass Rc Ty) (S D : Finset X) : Prop where
  cl : ∀ k ∈ s, F.cl (ν k) = c
  cut : ∀ k ∈ s, F.cut (ν k) = S
  subset : ∀ k ∈ s, D ⊆ F.win (ν k)
  name : Set.InjOn (fun k => F.name (ν k)) s

variable {F s ν b} {c : NodeClass Rc Ty} {S D : Finset X} {p : K → Triples X (NodeClass Rc Ty)}

omit [Fintype Ty] [Fintype Cmp] in
/-- The symbol of a child has any window made from parts of its parent's window and of its window in the generator. -/
theorem child_mem {ν : F.Node} {c : Role Ty × Cmp} {V : Finset X} (hD : D ⊆ F.win ν)
    (hV : V ⊆ L.win (F.src (F.cl ν)) (F.name ν) (F.cut ν) c) :
    MvPolynomial.X (F.child ν c) ∈ F.symbols.Mon (D ∪ V) .univ {{(F.cl ν).child c.1}} :=
  Symbols.Mon_mono ((Finset.union_subset_union hD hV).trans (F.win_child ν c).ge) (by grind)
    (by simp [symbols, cl_child, NodeClass.child]) (Symbols.X_mem_Mon (S := F.symbols) (F.child ν c))

section
omit [Fintype Ty]

/-- **Lemma 23.8(a).** A factor of an opened vertex has the window of the vertex, and also its side of the cut within
the set of a core term. -/
theorem word_mem_span (ν : F.Node) (r : Ty × Fin 2) : F.word ν (some r) ∈ F.symbols.span fun W G t =>
    ∃ m, W = F.win ν ∪ σ.meet (L.coreTerm (F.src (F.cl ν)) r.1 m) ∩ cutSide (F.cut ν) r.2 ∧ G = .univ ∧
      t = {(F.cl ν).child (some r)} :=
  sum_mem fun w _ =>
    let ⟨m, hm⟩ := L.exists_coreTerm_subset _ (F.name ν) (F.cut ν) r w
    Symbols.Mon_le_span_of ⟨m, rfl, rfl, rfl⟩ (child_mem subset_rfl hm)

/-- **Lemma 23.8(b).** The first summand of an opened vertex has the window of the vertex, and also the set of a short
term. -/
theorem word_none_mem_span (ν : F.Node) : F.word ν none ∈ F.symbols.span fun W G t =>
    ∃ x, Fresh (L.own (F.src (F.cl ν))) L.size x ∧ W = F.win ν ∪ σ.meet x ∧ G = .univ ∧
      t = {(F.cl ν).child none} :=
  sum_mem fun w _ =>
    let ⟨x, hx, sub⟩ := L.short _ (F.name ν) (F.cut ν) (none, w)
    Symbols.Mon_le_span_of ⟨x, hx, rfl, rfl, rfl⟩ (child_mem subset_rfl (by simpa using sub))

/-- The factors of vertices that are alike are sums on the same triples. -/
theorem Alike.word_mem (h : F.Alike s ν c S D) {k : K} (hk : k ∈ s) (r : Ty × Fin 2) :
    F.word (ν k) (some r) ∈ F.symbols.span fun W G t =>
      ∃ m, W = D ∪ σ.meet (L.coreTerm (F.src c) r.1 m) ∩ cutSide S r.2 ∧ G = .univ ∧ t = {c.child (some r)} := by
  refine Symbols.span_le_span ?_ (h.cl k hk ▸ h.cut k hk ▸ word_mem_span (ν k) r)
  rintro _ _ _ ⟨m, rfl, rfl, rfl⟩
  exact ⟨_, _, ⟨m, rfl, rfl, rfl⟩, Finset.union_subset_union_left (h.subset k hk), by grind⟩

end

/-- What multiplies a cofactor in the remainder has the window `D` and the set of a short term. For the cross terms,
this is because the two vertices have different names. -/
theorem Alike.cofactor_mem (h : F.Alike s ν c S D) {k : K} (hk : k ∈ s) :
    F.word (ν k) none + ∑ ty, ∑ k' ∈ s with k' ≠ k, F.word (ν k) (some (ty, 0)) * F.word (ν k') (some (ty, 1)) ∈
      F.symbols.span fun W G t =>
        ∃ x, Fresh (L.own (F.src c)) (2 * L.size) x ∧ W = D ∪ σ.meet x ∧ G = .univ ∧ t ∈ c.opened := by
  refine add_mem (Symbols.span_le_span ?_ (h.cl k hk ▸ word_none_mem_span (ν k))) <|
    sum_mem fun ty _ => sum_mem fun k' hk' => ?_
  -- The first summand (Lemma 23.8(b)).
  · rintro _ _ _ ⟨x, hx, rfl, rfl, rfl⟩
    exact ⟨_, _, ⟨x, hx.mono le_rfl (by omega), rfl, rfl, .inl rfl⟩, Finset.union_subset_union_left (h.subset k hk),
      by grind⟩
  -- A cross term multiplies children of two vertices with different names, so their windows share the set of a term.
  obtain ⟨hk', ne⟩ := Finset.mem_filter.1 hk'
  rw [word, word, Finset.sum_mul_sum]
  refine sum_mem fun w _ => sum_mem fun w' _ => ?_
  obtain ⟨x, hx, sub⟩ := L.pair (F.src c) _ _ (F.cut (ν k)) (F.cut (ν k')) (some (ty, 0), w) (some (ty, 1), w')
    (h.name.ne hk hk' ne.symm)
  rw [Finset.univ_inter, Finset.subset_inter_iff] at sub
  have := Symbols.mul_mem_Mon (child_mem (h.subset k hk) (h.cl k hk ▸ sub.1))
    (child_mem (h.subset k' hk') (h.cl k' hk' ▸ sub.2))
  rw [h.cl k hk, h.cl k' hk'] at this
  exact Symbols.Mon_le_span_of ⟨x, hx, rfl, rfl, .inr ⟨ty, rfl⟩⟩ (Symbols.Mon_mono (by simp) (by grind) (by simp) this)

omit [Fintype Ty] in
/-- The merged right factor has the window `D`, and the cut within the set of a core term (Lemma 23.15(c)). -/
theorem Alike.right_mem (h : F.Alike s ν c S D) (ty : Ty) : F.openRight s ν ty ∈ F.symbols.span fun W G t =>
    ∃ m, W = D ∪ σ.meet (L.coreTerm (F.src c) ty m) ∩ S ∧ G = .univ ∧ t = {c.child (some (ty, 1))} :=
  sum_mem fun _ hk => h.word_mem hk (ty, 1)

omit [Fintype Ty] in
/-- The merged left factor has the window `D` and the complement of the cut within the set of a core term, as far as the
cofactors have them too (Lemma 23.15(c)). -/
theorem Alike.left_mem (h : F.Alike s ν c S D) (hb : ∀ k ∈ s, b k ∈ F.symbols.span (p k)) (ty : Ty) :
    F.openLeft s ν b ty ∈ F.symbols.span fun W G t => ∃ k ∈ s, ∃ W' G' t' m, p k W' G' t' ∧
      W = W' ∩ (D ∪ σ.meet (L.coreTerm (F.src c) ty m) ∩ Sᶜ) ∧ G = W' ∪ G' ∧ t = t' + {c.child (some (ty, 0))} :=
  sum_mem fun k hk => Symbols.mul_mem_span_of_subset (hb k hk) (h.word_mem hk (ty, 0))
    fun W' G' t' _ _ _ hp ⟨m, hW, hG, ht⟩ => ⟨_, _, ⟨k, hk, W', G', t', m, hp, rfl, rfl, by rw [ht]⟩,
      by simp [hW, cutSide], by grind⟩

/-- The remainder has the window `D` and the set of a short term, as far as the cofactors have them too (Lemma
23.15(c)). -/
theorem Alike.rest_mem (h : F.Alike s ν c S D) (hb : ∀ k ∈ s, b k ∈ F.symbols.span (p k)) :
    F.openRest s ν b ∈ F.symbols.span fun W G t => ∃ k ∈ s, ∃ W' G' t' x, ∃ t₀ ∈ c.opened, p k W' G' t' ∧
      Fresh (L.own (F.src c)) (2 * L.size) x ∧ W = W' ∩ (D ∪ σ.meet x) ∧ G = W' ∪ G' ∧ t = t' + t₀ :=
  sum_mem fun k hk => Symbols.mul_mem_span_of_subset (hb k hk) (h.cofactor_mem hk)
    fun W' G' t' _ _ t₀ hp ⟨x, hx, hW, hG, ht⟩ => ⟨_, _, ⟨k, hk, W', G', t', x, t₀, ht, hp, hx, rfl, rfl, rfl⟩,
      hW ▸ subset_rfl, by grind⟩

variable {A : Set F.Node}

section
omit [Fintype Ty]

/-- A role sum reads only children of its vertex. -/
theorem word_mem_supported {ν : F.Node} (h : ∀ c, F.child ν c ∈ A) (ρ : Role Ty) :
    F.word ν ρ ∈ supported (Table X) A := sum_mem fun _ _ => X_mem_supported.2 (h _)

/-- The merged right factor reads only children of the vertices (Lemma 23.15(b)). -/
theorem openRight_mem_supported (h : ∀ k ∈ s, ∀ c, F.child (ν k) c ∈ A) (ty : Ty) :
    F.openRight s ν ty ∈ supported (Table X) A :=
  sum_mem fun k hk => word_mem_supported (h k hk) _

/-- The merged left factor reads only children of the vertices and what the cofactors read. -/
theorem openLeft_mem_supported (h : ∀ k ∈ s, ∀ c, F.child (ν k) c ∈ A) (hb : ∀ k ∈ s, b k ∈ supported (Table X) A)
    (ty : Ty) : F.openLeft s ν b ty ∈ supported (Table X) A :=
  sum_mem fun k hk => mul_mem (hb k hk) (word_mem_supported (h k hk) _)

end

/-- The remainder reads only children of the vertices and what the cofactors read. -/
theorem openRest_mem_supported (h : ∀ k ∈ s, ∀ c, F.child (ν k) c ∈ A) (hb : ∀ k ∈ s, b k ∈ supported (Table X) A) :
    F.openRest s ν b ∈ supported (Table X) A :=
  sum_mem fun k hk => mul_mem (hb k hk) <| add_mem (word_mem_supported (h k hk) _) <| sum_mem fun _ _ =>
    sum_mem fun k' hk' => mul_mem (word_mem_supported (h k hk) _)
      (word_mem_supported (h k' (Finset.mem_filter.1 hk').1) _)

end Forest

end Pke.IndependentFactors
