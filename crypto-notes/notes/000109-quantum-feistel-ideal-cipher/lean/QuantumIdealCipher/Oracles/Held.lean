import QuantumIdealCipher.Oracles.Entries
import QuantumIdealCipher.Background.Forms

/-! # The entries that a compressed oracle holds

The set `O.held K` has no useless entry and grows with `K`. Learning the answer at a known point adds just the entry at
that point (`held_learn`), and learning a word that is independent of everything adds nothing (`held_sup_uniform`). -/

noncomputable section
namespace QuantumIdealCipher
open Submodule LinearMap
variable {σ : Shape} {V : Type} [AddCommGroup V] [Module F2 V] {K K' U : Submodule F2 V} {A B : Set (Entry σ V)}
  {e : Entry σ V} {z : Point σ V} {O : Oracle σ V}

/-! ## Entries in a subspace -/

/-- All the words of the entry lie in `U`. -/
def Entry.In (e : Entry σ V) (U : Submodule F2 V) : Prop := ∀ p, e.word p ∈ U

/-- All the words of the point lie in `U`. -/
def Point.In (z : Point σ V) (U : Submodule F2 V) : Prop := ∀ i, z.word i ∈ U

theorem Entry.In.mono (h : e.In K) (le : K ≤ K') : e.In K' := fun p => le (h p)

theorem Point.In.mono (h : z.In K) (le : K ≤ K') : z.In K' := fun i => le (h i)

theorem Entry.In.point (h : e.In U) (back : Bool) : (e.point back).In U := fun _ => h _

theorem Entry.in_of_point {back : Bool} (hz : (e.point back).In U) (ha : ∀ l, e.answer back l ∈ U) : e.In U := by
  intro p
  rcases σ.asked_or_answered back p with ⟨i, rfl⟩ | ⟨l, rfl⟩
  · exact hz i
  · exact ha l

theorem Point.In.entry (hz : z.In U) {a : Fin σ.width → V} (ha : ∀ l, a l ∈ U) : (z.entry a).In U :=
  Entry.in_of_point (back := z.back) (by rwa [z.entry_point]) (by rwa [z.entry_answer])

theorem spanOf_le : spanOf A ≤ U ↔ ∀ e ∈ A, e.In U :=
  span_le.trans ⟨fun h e he p => h ⟨e, he, p, rfl⟩, fun h _ ⟨e, he, p, hp⟩ => hp ▸ h e he p⟩

theorem in_spanOf (he : e ∈ A) : e.In (spanOf A) := spanOf_le.1 le_rfl e he

theorem spanOf_mono (h : A ⊆ B) : spanOf A ≤ spanOf B := spanOf_le.2 fun _ he => in_spanOf (h he)

theorem spanOf_fg (h : A.Finite) : (spanOf A).FG := by
  have words := (h.prod (Set.finite_univ (α := σ.Part))).image fun q => q.1.word q.2
  exact fg_span (words.subset fun _ ⟨e, he, p, hp⟩ => ⟨(e, p), ⟨he, trivial⟩, hp⟩)

/-- Over the field with two elements, a subspace of finite dimension is a finite set. -/
theorem finite_of_fg (h : U.FG) : (U : Set V).Finite :=
  have := Module.Finite.iff_fg.2 h
  Module.finite_of_finite F2 (M := U)

theorem finite_in (h : U.FG) : {e : Entry σ V | e.In U}.Finite := by
  have : Finite U := (finite_of_fg h).to_subtype
  refine (Set.finite_range fun q : σ.Tag × (σ.Part → U) => (⟨q.1, fun p => q.2 p⟩ : Entry σ V)).subset ?_
  exact fun e he => ⟨(e.tag, fun p => ⟨_, he p⟩), rfl⟩

theorem Shape.answered_injective (back : Bool) : Function.Injective (σ.answered back) :=
  fun _ _ h => congrArg Prod.snd (Sum.inr_injective h)

/-! ## Free words and useless entries -/

theorem Free.mono {p : σ.Part} (h : Free K' B e p) (le : K ≤ K') (sub : A ⊆ B) : Free K A e p :=
  h.imp fun _ ⟨known, one, others⟩ => ⟨fun v hv => known v (le hv), one, fun e' he' => others e' (sub he')⟩

theorem Useless.mono (h : Useless K' B e) (le : K ≤ K') (sub : A ⊆ B) : Useless K A e :=
  h.imp fun _ free l => (free l).mono le sub

theorem Reduced.mono (h : Reduced K A) (le : K ≤ K') : Reduced K' A :=
  fun e he useless => h e he (useless.mono le subset_rfl)

theorem Free.notMem {p : σ.Part} (h : Free K A e p) : e.word p ∉ K := by
  obtain ⟨f, known, one, -⟩ := h
  exact fun mem => zero_ne_one ((known _ mem).symm.trans one)

/-- If one point of a useless entry is known, it is the answer at that point that is free. -/
theorem Useless.free_answer {back : Bool} (h : Useless K A e) (hz : (e.point back).In K) (l : Fin σ.width) :
    Free K A e (σ.answered back l) := by
  obtain ⟨back', free⟩ := h
  rcases σ.asked_or_answered back (σ.answered back' l) with ⟨i, asked⟩ | ⟨l', answered⟩
  · exact ((free l).notMem (asked ▸ hz i)).elim
  · obtain rfl : l = l' := congrArg Prod.snd (Sum.inr_injective answered)
    exact answered ▸ free l

/-- An entry all of whose words are known keeps no other entry from being useless. -/
theorem Reduced.diff_known (h : Reduced K A) (known : e.In K) : Reduced K (A \ {e}) := by
  rintro e' ⟨he', -⟩ ⟨back, free⟩
  refine h e' he' ⟨back, fun l => ?_⟩
  obtain ⟨f, kills, one, others⟩ := free l
  refine ⟨f, kills, one, fun e'' he'' p ne => ?_⟩
  by_cases same : e'' = e
  · exact kills _ (same ▸ known p)
  · exact others e'' ⟨he'', same⟩ p ne

/-- Neither do known words `v` that are independent of `K` and of the entries, as the functionals `f` witness. -/
theorem Reduced.of_independent {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → V}
    (h : Reduced (K ⊔ span F2 (Set.range v)) A) (f : ι → V →ₗ[F2] F2) (hK : ∀ i, K ≤ ker (f i))
    (hA : ∀ i, ∀ e ∈ A, e.In (ker (f i))) (hv : ∀ i j, f i (v j) = if i = j then 1 else 0) : Reduced K A := by
  rintro e he ⟨back, free⟩
  refine h e he ⟨back, fun l => ?_⟩
  obtain ⟨g, known, one, others⟩ := free l
  -- Correct `g` so that it vanishes on the words `v` too.
  let g' := g + ∑ i, g (v i) • f i
  have same (u : V) (hu : ∀ i, f i u = 0) : g' u = g u := by simp [g', LinearMap.sum_apply, hu]
  have kills : K ⊔ span F2 (Set.range v) ≤ ker g' := by
    refine sup_le (fun u hu => (same u fun i => hK i hu).trans (known u hu)) (span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    simp [g', LinearMap.sum_apply, hv, ZModModule.add_self]
  refine ⟨g', kills, (same _ fun i => hA i e he _).trans one, fun e' he' p ne => ?_⟩
  exact (same _ fun i => hA i e' he' p).trans (others e' he' p ne)

/-! ## The held entries -/

namespace Oracle

theorem held_subset_entries : O.held K ⊆ O.entries := fun _ ⟨_, sub, _, _, he⟩ => sub he

theorem subset_held (sub : A ⊆ O.entries) (finite : A.Finite) (h : Reduced K A) : A ⊆ O.held K :=
  fun _ he => ⟨A, sub, finite, h, he⟩

theorem reduced_held (O : Oracle σ V) (K : Submodule F2 V) : Reduced K (O.held K) :=
  fun e ⟨_, sub, finite, reduced, he⟩ useless => reduced e he (useless.mono le_rfl (subset_held sub finite reduced))

theorem held_mono (le : K ≤ K') : O.held K ⊆ O.held K' :=
  fun _ ⟨A, sub, finite, reduced, he⟩ => ⟨A, sub, finite, reduced.mono le, he⟩

/-- An oracle with no answer words holds nothing. -/
theorem held_eq_empty (h : σ.width = 0) : O.held K = ∅ :=
  Set.eq_empty_of_forall_notMem fun e he => O.reduced_held K e he ⟨false, fun l => absurd l.2 (by omega)⟩

/-- An entry all of whose words are known is held. -/
theorem mem_held_of_in (pos : 0 < σ.width) (he : e ∈ O.entries) (h : e.In K) : e ∈ O.held K := by
  refine ⟨{e}, Set.singleton_subset_iff.2 he, Set.finite_singleton e, ?_, rfl⟩
  rintro _ rfl ⟨_, free⟩
  exact (free ⟨0, pos⟩).notMem (h _)

/-- A uniform word makes no difference to the held entries. -/
theorem held_sup_uniform {v : V} (f : V →ₗ[F2] F2) (hK : K ≤ ker f) (one : f v = 1)
    (kills : ∀ e ∈ O.held (K ⊔ span F2 {v}), e.In (ker f)) : O.held (K ⊔ span F2 {v}) = O.held K := by
  refine Set.Subset.antisymm (fun e ⟨A, sub, finite, reduced, he⟩ => ⟨A, sub, finite, ?_, he⟩) (held_mono le_sup_left)
  exact Reduced.of_independent (v := fun _ : Unit => v) (by rwa [Set.range_const]) (fun _ => f) (fun _ => hK)
    (fun _ e he => kills e (subset_held sub finite reduced he)) fun _ _ => one

/-! ## Learning an answer -/

/-- What is known once the answer at `z` has been added to `K`. -/
def learn (O : Oracle σ V) (K : Submodule F2 V) (z : Point σ V) : Submodule F2 V := K ⊔ span F2 (Set.range (O.answer z))

theorem le_learn : K ≤ O.learn K z := le_sup_left

theorem answer_mem_learn (l : Fin σ.width) : O.answer z l ∈ O.learn K z := mem_sup_right (subset_span ⟨l, rfl⟩)

theorem learn_le (hK : K ≤ U) (h : (O.entryAt z).In U) : O.learn K z ≤ U :=
  sup_le hK (span_le.2 fun _ ⟨l, hl⟩ => hl ▸ z.entry_answered (O.answer z) l ▸ h _)

theorem learn_fg (h : K.FG) : (O.learn K z).FG := h.sup (fg_span (Set.finite_range _))

theorem entryAt_in_learn (hz : z.In K) : (O.entryAt z).In (O.learn K z) := (hz.mono le_learn).entry answer_mem_learn

/-- Let `A` be reduced once the answer at `z` is known. Before that, the entry at `z` can take over the task of keeping
`A` reduced, unless it is useless itself. -/
theorem subset_held_or_free (hz : z.In K) (sub : A ⊆ O.entries) (finite : A.Finite) (h : Reduced (O.learn K z) A) :
    insert (O.entryAt z) A ⊆ O.held K ∨ ∀ l, Free K (insert (O.entryAt z) A) (O.entryAt z) (σ.answered z.back l) := by
  by_cases dropped : Useless K (insert (O.entryAt z) A) (O.entryAt z)
  · exact .inr (dropped.free_answer (by rwa [entryAt, z.entry_point]))
  refine .inl (subset_held (Set.insert_subset (O.entryAt_mem z) sub) (finite.insert _) fun e he useless => ?_)
  have ne : e ≠ O.entryAt z := fun same => dropped (by rwa [same] at useless)
  refine h e (he.resolve_left ne) (useless.imp fun back free l => ?_)
  obtain ⟨f, known, one, others⟩ := free l
  have answer : (O.entryAt z).In (ker f) := fun p => others _ (.inl rfl) p fun same => ne (congrArg Prod.fst same).symm
  exact ⟨f, learn_le (U := ker f) known answer, one, fun e' he' => others e' (.inr he')⟩

/-- At a known point whose entry is not held, the answer is free. -/
theorem free_answer (hz : z.In K) (finite : (O.held K).Finite) (new : O.entryAt z ∉ O.held K) (l : Fin σ.width) :
    Free K (insert (O.entryAt z) (O.held K)) (O.entryAt z) (σ.answered z.back l) := by
  rcases subset_held_or_free hz held_subset_entries finite ((O.reduced_held K).mono le_learn) with held | free
  · exact (new (held (.inl rfl))).elim
  · exact free l

/-- Learning the answer at a known point adds the entry at that point, and nothing else. -/
theorem held_learn (pos : 0 < σ.width) (hz : z.In K) : O.held (O.learn K z) = insert (O.entryAt z) (O.held K) := by
  have added := mem_held_of_in pos (O.entryAt_mem z) (entryAt_in_learn hz)
  refine Set.Subset.antisymm ?_ (Set.insert_subset added (held_mono le_learn))
  rintro e ⟨A, sub, finite, reduced, he⟩
  rcases subset_held_or_free hz sub finite reduced with held | free
  · exact .inr (held (.inr he))
  -- The answer is independent of the rest of `A`, which is therefore reduced without it.
  choose f known one others using free
  have dual (l l' : Fin σ.width) : f l (O.answer z l') = if l = l' then 1 else 0 := by
    rw [← z.entry_answered (O.answer z) l']
    split_ifs with same
    · exact same ▸ one l
    · exact others l _ (.inl rfl) _ fun h => same (σ.answered_injective _ (congrArg Prod.snd h)).symm
  have rest : Reduced K (A \ {O.entryAt z}) :=
    (reduced.diff_known (entryAt_in_learn hz)).of_independent f known
      (fun l e he p => others l e (.inr he.1) p fun h => he.2 (congrArg Prod.fst h)) dual
  exact or_iff_not_imp_left.2 fun ne => subset_held (fun _ h => sub h.1) (finite.subset fun _ h => h.1) rest ⟨he, ne⟩

end Oracle
end QuantumIdealCipher
