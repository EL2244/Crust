import ThreeXors.IndependentFactors.Rows.RowsWithRevealedFactors

/-! # Adding products and additional sets

Two ways to get pseudorandom rows from pseudorandom rows. Further products can be added to a scheme
(`Rows.Plain.extend`). This is needed because here the gate system may depend on the windows, so that it fills only a
part of the scheme `rows`. And each row can be made blind to an additional set inside the windows of all common factors,
by setting those coordinates to zero (`Rows.holds_of_plain`, Lemma 20.12). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys

/-! ## Parts of the coins -/

section Parts
variable {Ω Ω' A A' ι : Type} {get : Ω → A} {set : Ω → A → Ω} {get' : Ω' → A'} {set' : Ω' → A' → Ω'}

/-- A part of the first coins and a part of the second form a part of the pair. -/
private theorem isPart_prod (h : IsPart get set) (h' : IsPart get' set') :
    IsPart (Prod.map get get') fun (p : Ω × Ω') a => (set p.1 a.1, set' p.2 a.2) :=
  ⟨fun _ _ => Prod.ext (h.get_set ..) (h'.get_set ..), fun _ => Prod.ext (h.set_get _) (h'.set_get _),
    fun _ _ _ => Prod.ext (h.set_set ..) (h'.set_set ..)⟩

/-- The same part of each of several coins is a part of the family. -/
private theorem isPart_pi (h : IsPart get set) :
    IsPart (fun (ω : ι → Ω) i => get (ω i)) fun ω a i => set (ω i) (a i) :=
  ⟨fun _ _ => funext fun _ => h.get_set .., fun _ => funext fun _ => h.set_get _,
    fun _ _ _ => funext fun _ => h.set_set ..⟩

/-- The coins are a part of themselves. -/
private theorem isPart_whole : IsPart (fun ω : Ω => ω) fun _ a => a := {}

variable {X J J' : Type} {W : J → Finset X} {W' : J' → Finset X} {e : J ↪ J'}

/-- In a family of tables, those whose index lies in the range of `e` form a part of the family. -/
private theorem exists_isPart_range (h : ∀ j, W' (e j) = W j) :
    ∃ (get : (∀ j, Bl (W' j)) → ∀ j, Bl (W j)) (set : (∀ j, Bl (W' j)) → (∀ j, Bl (W j)) → ∀ j, Bl (W' j)),
      IsPart get set ∧ (∀ v u j, (set v u (e j) : Table X) = u j) ∧ ∀ v u j, j ∉ Set.range e → set v u j = v j := by
  let val (v : ∀ j, Bl (W' j)) (u : ∀ j, Bl (W j)) : J' → Table X := Function.extend e (u ·) (v ·)
  have inside (v u j) : val v u (e j) = u j := e.injective.extend_apply ..
  have outside (v u j) (hj : j ∉ Set.range e) : val v u j = v j := Function.extend_apply' _ _ _ hj
  have mem (v u j) : val v u j ∈ Bl (W' j) := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hj
      rw [inside, h]
      exact (u j).2
    · rw [outside _ _ _ hj]
      exact (v j).2
  have part := isPart_extend (B := Table X) e.injective
  exact ⟨fun v j => ⟨v (e j), h j ▸ (v (e j)).2⟩, fun v u j => ⟨_, mem v u j⟩,
    ⟨fun v u => funext fun j => Subtype.ext (inside v u j),
      fun v => funext fun j => Subtype.ext (congrFun (part.set_get (v ·)) j),
      fun v u u' => funext fun j => Subtype.ext (congrFun (part.set_set (v ·) (u ·) (u' ·)) j)⟩,
    inside, fun v u j hj => Subtype.ext (outside v u j hj)⟩

end Parts

/-! ## Setting coordinates to zero -/

section Cut
variable {X : Type} [DecidableEq X] {W E : Finset X}

/-- Evaluates a table at the point obtained by setting the coordinates in `E` to zero. -/
private def zeroOnBlind (W E : Finset X) : Bl W →+ Bl (W ∪ E) :=
  AddMonoidHom.mk' (fun f => ⟨fun x => f.1 (zeroOn E x), Finset.union_comm E W ▸ Bl.comp_zeroOn f.2 E⟩) fun _ _ => rfl

/-- Setting the coordinates in `E` to zero turns a uniform table blind to `W` into a uniform table blind to `W ∪ E`. -/
private theorem law_cut [Fintype X] (W E : Finset X) : law (zeroOnBlind W E) = unif (Bl (W ∪ E)) :=
  law_of_surjective _ fun f => ⟨⟨f, Bl.mono f.2 Finset.subset_union_left⟩,
    Subtype.ext (funext (Bl.apply_zeroOn (Bl.mono f.2 Finset.subset_union_right)))⟩

end Cut

variable {X Name Name' Col Col' Mask I : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Name'] [Fintype Col]
  [Fintype Col'] [Fintype Mask] [Fintype I] {G : Rows X Name Col Mask} {G' : Rows X Name' Col' Mask} {idx s : ℕ} {ε : ℝ}

omit [DecidableEq X] in
/-- Rows that look uniform in a space still do so after independent elements of that space are added. -/
private theorem indist_add_independent {Ω Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] {W : Finset X}
    {R : Ω → I → Table X} (h : law R ≈[s, ε] law fun (t : I → Bl W) i => (t i : Table X)) (c : Ξ → I → Bl W) :
    ((unif Ξ).bind fun ξ => law fun ω i => R ω i + c ξ i) ≈[s, ε] law fun (t : I → Bl W) i => (t i : Table X) := by
  rw [← (unif Ξ).bind_const (law fun (t : I → Bl W) i => (t i : Table X))]
  refine Indist.bind _ fun ξ => ?_
  rw [← law_comp (law_add_right (c ξ))]
  exact h.map_shift (f := fun T => T + fun i => (c ξ i : Table X)) (by fun_prop)

/-- A sum splits into the terms inside and outside the range of an injection. -/
private theorem sum_eq_sum_range_add {J J' M : Type} [Fintype J] [Fintype J'] [DecidableEq J'] [AddCommMonoid M]
    (e : J ↪ J') (F : J' → M) : ∑ j, F j = ∑ j, F (e j) + ∑ j ∈ (Finset.univ.map e)ᶜ, F j := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]

omit [DecidableEq X] in
/-- A scheme stays pseudorandom when further products are added. The new keyed common factors are taken to be zero, and
the new columns add an independent table blind to the base. -/
theorem Rows.Plain.extend (h : G.Plain I s ε) (f : Name ↪ Name') (g : Col ↪ Col') (base : G'.base = G.base)
    (mask : G'.mask = G.mask) (common : ∀ y, G'.common (y.map f g) = G.common y)
    (own : ∀ y, G'.own (y.map f g) = G.own y) (inside : ∀ w, G'.base ⊆ G'.common (.inr w) ∧ G'.base ⊆ G'.own (.inr w)) :
    G'.Plain I s ε := by
  classical
  obtain ⟨Ω, _, _, A, hA, h⟩ := h
  obtain ⟨base', common', own', mask'⟩ := G'
  obtain rfl : base' = G.base := base
  obtain rfl : mask' = G.mask := mask
  dsimp only at common own inside
  -- Extend the keyed common factors by zero.
  obtain ⟨A', old, new⟩ : ∃ A' : Ω → Name' → Table X,
      (∀ ω y, A' ω (f y) = A ω y) ∧ ∀ ω, ∀ y ∉ Set.range f, A' ω y = 0 :=
    ⟨fun ω => Function.extend f (A ω) 0, fun _ _ => f.injective.extend_apply ..,
      fun _ _ hy => Function.extend_apply' _ _ _ hy⟩
  refine ⟨Ω, ‹_›, ‹_›, A', fun ω y => ?_, ?_⟩
  · by_cases hy : y ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hy
      rw [old]
      exact Bl.mono (hA ω y) (common (.inl y)).le
    · rw [new _ _ hy]
      exact zero_mem _
  -- The uniform tables of the old scheme are a part of those of the new one.
  obtain ⟨_, setC, partC, oldC, newC⟩ := exists_isPart_range (W' := fun w => common' (.inr w)) (e := g)
    fun w => common (.inr w)
  obtain ⟨_, setO, partO, oldO, newO⟩ := exists_isPart_range (W' := own') (e := f.sumMap g) own
  -- A new row is an old row plus `rest`, the sum of the products at the added columns.
  let rest (c : ∀ w, Bl (common' (.inr w))) (o : ∀ y, Bl (own' y)) : Bl G.base :=
    ⟨∑ w ∈ (Finset.univ.map g)ᶜ, (o (.inr w) : Table X) * c w,
      sum_mem fun w _ => Bl.mul (Bl.mono (o _).2 (inside w).2) (Bl.mono (c w).2 (inside w).1)⟩
  have names (ω o o') : ∑ y, (setO o' o (.inl y) : Table X) * A' ω y = ∑ y, (o (.inl y) : Table X) * A ω y := by
    rw [sum_eq_sum_range_add f, Finset.sum_eq_zero (s := _ᶜ) fun y hy => by rw [new ω y (by simpa using hy), mul_zero],
      add_zero]
    exact Finset.sum_congr rfl fun y _ => congrArg₂ _ (oldO o' o (.inl y)) (old ω y)
  have columns (c c' o o') : ∑ w, (setO o' o (.inr w) : Table X) * setC c' c w =
      ∑ w, (o (.inr w) : Table X) * c w + rest c' o' := by
    rw [sum_eq_sum_range_add g]
    refine congrArg₂ _ (Finset.sum_congr rfl fun w _ => congrArg₂ _ (oldO o' o (.inr w)) (oldC c' c w))
      (Finset.sum_congr rfl fun w hw => ?_)
    rw [newC _ _ _ (by simpa using hw), newO _ _ _ (by simpa using hw)]
  -- Fix the added tables. Then `rest` is a constant, which the pseudorandom old rows absorb.
  rw [(isPart_prod (isPart_prod isPart_whole partC) (isPart_prod isPart_whole (isPart_pi partO))).law_eq]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, names, columns, ← add_assoc] at h ⊢
  exact indist_add_independent h fun (p : (Ω × _) × (I → ∀ m, Bl (G.mask m)) × (I → _)) i => rest p.1.2 (p.2.2 i)

/-- **Lemma 20.12.** A scheme that is pseudorandom on all small sets of rows is secure. In row `i` set the coordinates
in `E i` to zero, which does not change the common factors. -/
theorem Rows.holds_of_plain (h : ∀ (I : Type) [Fintype I], Fintype.card I ≤ 2 ^ idx → G.Plain I s ε) :
    G.Holds idx s ε := by
  intro I _ card E hE
  obtain ⟨Ω, _, _, A, hA, h⟩ := h I card
  refine ⟨Ω, ‹_›, ‹_›, A, hA, ?_⟩
  -- Setting coordinates to zero gives the masks, the own factors and the uniform rows their required distributions.
  have masks := law_pi_unif fun i => law_pi_unif fun m => law_cut (G.mask m) (E i)
  have owns := law_pi_unif fun i => law_pi_unif fun y => law_cut (G.own y) (E i)
  rw [← law_comp_snd fun _ => law_pair_unif masks fun _ => owns,
    ← law_comp (law_pi_unif fun i => law_cut G.base (E i))]
  refine Eq.subst (motive := (· ≈[s, ε] _)) (law_congr fun p => funext₂ fun i x => ?_)
    (h.map_proj (f := fun T i x => T i (zeroOn (E i) x)) (by fun_prop))
  -- It commutes with sums and products, and leaves the common factors as they are.
  have fixed (y : Name ⊕ Col) : y.elim (A p.1.1) (fun w => (p.1.2 w : Table X)) (zeroOn (E i) x) =
      y.elim (A p.1.1) (fun w => (p.1.2 w : Table X)) x := by
    refine Bl.apply_zeroOn (Bl.mono ?_ (hE i y)) x
    cases y
    exacts [hA _ _, (p.1.2 _).2]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, fixed]
  rfl

end Pke.IndependentFactors
