import ThreeXors.Compression.NoiseSpaces.ValidGrids

/-! # Intersections of grids

Section 24.4. Grids overlap for one of two reasons. After the last pass, any R/2 of them do, because we can pick a term
of a different pass in each (`exists_term_of_full`). During the passes, aligned grids overlap if they fit one label
(`exists_term_of_fits`). Either reason makes sixteen grids sheet-feasible (`Realizable`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys

/-- The choice of indices in Lemma 24.16. At most R/2 grids can be given different indices `q x ≥ 2`, none of which is
the grade `dep y (q y)` of another. We always take the largest index that is still free. The last clause is the
invariant of the induction: everything above a chosen index is used up. -/
private theorem exists_distinct_passes {ι : Type} {R : ℕ} (G : Finset ι) (dep : ι → Fin (R + 1) → ℕ)
    (lt : ∀ x ∈ G, ∀ q : Fin (R + 1), 2 ≤ q.1 → dep x q < q) (le : 2 * #G ≤ R) :
    ∃ q : ι → Fin (R + 1), (∀ x ∈ G, 2 ≤ (q x).1) ∧
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y → q x ≠ q y ∧ (q x).1 ≠ dep y (q y)) ∧
      ∀ x ∈ G, ∀ k, (q x).1 ≤ k → k ≤ R → ∃ y ∈ G, k = q y ∨ k = dep y (q y) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a G ha ih =>
    rw [card_insert_of_notMem ha] at le
    obtain ⟨q, two, ne, passed⟩ := ih (fun x hx => lt x (mem_insert_of_mem hx)) (by omega)
    -- Each earlier grid uses up two indices, its own and its grade. Let k be the largest index that is left.
    let used : Finset ℕ := G.image (fun y => (q y).1) ∪ G.image fun y => dep y (q y)
    have mem_used {k : ℕ} : k ∈ used ↔ ∃ y ∈ G, k = q y ∨ k = dep y (q y) := by
      simp only [used, mem_union, mem_image]
      grind
    have card : #used ≤ #G + #G := (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
    have free : (Icc 2 R \ used).Nonempty := sdiff_nonempty_of_card_lt_card (by rw [Nat.card_Icc]; omega)
    obtain ⟨k, hk, max⟩ := exists_max_image _ id free
    simp only [mem_sdiff, mem_Icc, id, mem_used] at hk max
    have old {y : ι} (hy : y ∈ G) : Function.update q a ⟨k, by omega⟩ y = q y :=
      Function.update_of_ne (ne_of_mem_of_not_mem hy ha) _ _
    -- By the invariant, k is below the earlier indices, and so is its grade.
    have below {y : ι} (hy : y ∈ G) : k < q y := not_le.1 fun e => hk.2 (passed y hy k e hk.1.2)
    have new := lt a (mem_insert_self ..) ⟨k, by omega⟩ hk.1.1
    refine ⟨Function.update q a ⟨k, by omega⟩, fun x hx => ?_, fun x hx y hy e => ?_, fun x hx j hj hR => ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · simpa using hk.1.1
      · simpa [old hx] using two x hx
    -- So k differs from the earlier indices and grades, and its grade differs from the earlier indices.
    · rw [mem_insert] at hx hy
      obtain rfl | hx := hx <;> obtain rfl | hy := hy
      · exact absurd rfl e
      · rw [old hy, Function.update_self]
        exact ⟨fun e => hk.2 ⟨y, hy, .inl (congrArg Fin.val e)⟩, fun e => hk.2 ⟨y, hy, .inr e⟩⟩
      · rw [old hx, Function.update_self]
        exact ⟨fun e => hk.2 ⟨x, hx, .inl (congrArg Fin.val e).symm⟩, (new.trans (below hx)).ne'⟩
      · rw [old hx, old hy]
        exact ne x hx y hy e
    -- The invariant still holds, because k was the largest free index.
    · have le : k ≤ j := by
        rcases mem_insert.1 hx with rfl | hx
        · simpa using hj
        · exact (below hx).le.trans (old hx ▸ hj)
      obtain rfl | lt := le.eq_or_lt
      · exact ⟨a, mem_insert_self .., .inl (by simp)⟩
      · obtain ⟨y, hy, e⟩ : ∃ y ∈ G, j = q y ∨ j = dep y (q y) :=
          by_contra fun none => lt.not_ge (max j ⟨⟨by omega, hR⟩, none⟩)
        exact ⟨y, mem_insert_of_mem hy, by rwa [old hy]⟩

namespace Palette

variable {p : Consts} {Nd : Type} {C : Codes} {L : Palette p Nd C} {c : Bool} {m n : ℕ}
  {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X}

/-- Choose a term in each list of each grid. If no two of them conflict, then their union is a short term inside all the
grids. -/
private theorem exists_term_of_choice {G : Finset (Grid p Nd C)} (valid : ∀ x ∈ G, L.Valid c m x) (card : #G ≤ n)
    (q : Grid p Nd C → Fam p.R → p.Ix) (serves : ∀ x ∈ G, ∀ f, x.len f = 0 ∨ IsListIndex (x.len f) (q x f))
    (apart : ∀ x ∈ G, ∀ y ∈ G, ∀ f g, ∀ l ∈ x.term f (q x f), ∀ l' ∈ y.term g (q y g), ¬l.Clash l') :
    ∃ t, Fresh (L.Colored c) (n * Fintype.card (Fam p.R) * m) t ∧ (∀ l ∈ t, ∃ x ∈ G, ∃ f q, l ∈ x.term f q) ∧
      ∀ x ∈ G, σ.meet t ⊆ x.set σ := by
  let t := (G ×ˢ univ).biUnion fun a : Grid p Nd C × Fam p.R => a.1.term a.2 (q a.1 a.2)
  have mem {l : Lit Nd C} : l ∈ t ↔ ∃ x ∈ G, ∃ f, l ∈ x.term f (q x f) := by simp [t]
  refine ⟨t, ⟨fun l hl l' hl' => ?_, ?_, fun l hl => ?_⟩, fun l hl => ?_, fun x hx => Grid.meet_subset_set fun f =>
    (serves x hx f).imp_right fun e => ⟨_, e, fun l hl => mem.2 ⟨x, hx, f, hl⟩⟩⟩
  · obtain ⟨x, hx, f, hl⟩ := mem.1 hl
    obtain ⟨y, hy, g, hl'⟩ := mem.1 hl'
    exact apart x hx y hy f g l hl l' hl'
  · refine (card_biUnion_le_card_mul _ _ m fun a ha => ((valid _ (mem_product.1 ha).1).fresh ..).card_le).trans ?_
    rw [card_product, card_univ]
    gcongr
  · obtain ⟨x, hx, f, hl⟩ := mem.1 hl
    exact (((valid x hx).fresh ..).mem l hl).imp_right Allowed.colored
  · obtain ⟨x, hx, f, hl⟩ := mem.1 hl
    exact ⟨x, hx, f, _, hl⟩

/-- A literal of a grid that conflicts with something is not a node, so it lies in the pool of its term. -/
private theorem Valid.allowed_of_clash {x : Grid p Nd C} (hx : L.Valid c m x) {f : Fam p.R} {q : p.Ix}
    {l l' : Lit Nd C} (hl : l ∈ x.term f q) (e : l.Clash l') : L.Allowed c f q (x.dep q) l :=
  ((hx.fresh f q).mem l hl).resolve_left fun ⟨ν, e'⟩ => not_node_clash ν l' (e' ▸ e)

/-- **Lemma 24.16.** Any R/2 full grids contain the set of a common consistent term of bounded width. We take the terms
of a different pass from each grid, avoiding the passes whose marks occur in the other chosen terms. -/
theorem exists_term_of_full {G : Finset (Grid p Nd C)} (valid : ∀ x ∈ G, L.Valid c m x) (full : ∀ x ∈ G, x.Full)
    (card : #G ≤ n) (le : 2 * n ≤ p.R) :
    ∃ t, Fresh (L.Colored c) (n * Fintype.card (Fam p.R) * m) t ∧ ∀ x ∈ G, σ.meet t ⊆ x.set σ := by
  -- Choose the passes, and take the union of all terms that the grids have there.
  obtain ⟨q, two, ne, -⟩ := exists_distinct_passes G Grid.dep
    (fun x hx q hq => ((valid x hx).dep_lt q).elim (by omega) And.right) (by omega)
  obtain ⟨t, ht, -, h⟩ := exists_term_of_choice (σ := σ) valid card (fun x _ => q x)
    (fun x hx f => (full x hx f).imp_right fun e => .inr ⟨two x hx, (q x).2.trans_eq e.symm⟩)
    fun x hx y hy f g l hl l' hl' e => by
      -- Two literals that conflict have the same color, and come from different terms.
      have col := L.litColor_eq_of_clash e
      have a := (valid x hx).allowed_of_clash hl e
      have a' := (valid y hy).allowed_of_clash hl' e.symm
      have := two x hx
      have := two y hy
      have same (e' : f = g) : x ≠ y := by
        rintro rfl
        subst e'
        exact ((valid x hx).fresh f _).noClash l hl l' hl' e
      -- Each has the color of its pass or is a mark of its grade. The choice of the passes leaves only the case of two
      -- marks, and marks never conflict.
      rcases a with a | a | ⟨-, rfl, mark, a⟩ <;> [skip; omega; skip] <;>
        rcases a' with a' | a' | ⟨-, rfl, mark', a'⟩ <;> [skip; omega; skip; skip; omega; skip] <;>
        simp only [a, a', Option.some.injEq, Prod.mk.injEq, true_and] at col
      · exact (ne x hx y hy (same col.1)).1 (Fin.ext col.2)
      · exact (ne x hx y hy (same col.1)).2 col.2
      · exact (ne y hy x hx (same col.1).symm).2 col.2.symm
      · exact L.mark_not_clash l l' mark mark' e
  exact ⟨t, ht, h⟩

/-- The last terms of two aligned grids that fit one label do not conflict. Their marks come from earlier passes than
their other literals. -/
private theorem not_clash_newest {x y : Grid p Nd C} {ω : C.Label} (hx : L.Valid c m x) (hy : L.Valid c m y)
    (fx : L.Fits c ω x) (fy : L.Fits c ω y) (joins : x.Joins y) {f g : Fam p.R} {q r : p.Ix}
    (hq : q.1 = x.len f - 1) (hr : r.1 = y.len g - 1) {l l' : Lit Nd C} (hl : l ∈ x.term f q) (hl' : l' ∈ y.term g r) :
    ¬l.Clash l' := fun e => by
  classical
  have pos {x : Grid p Nd C} {f : Fam p.R} {q : p.Ix} {l : Lit Nd C} (hl : l ∈ x.term f q)
      (h : q.1 = 1 ∨ L.litColor l = some (c, f, q.1)) : l ∈ L.pos c x :=
    mem_biUnion.2 ⟨(f, q), mem_univ _, mem_filter.2 ⟨hl, h⟩⟩
  have len {x : Grid p Nd C} (hx : L.Valid c m x) {f : Fam p.R} {q : p.Ix} {l : Lit Nd C} (hl : l ∈ x.term f q) :
      x.len f ≠ 0 := fun e => by simp [hx.off f q (by simp [e, IsListIndex])] at hl
  -- A literal in a conflict is satisfied by the label, or else is a mark of an earlier pass at the inputs.
  have kind {x : Grid p Nd C} (hx : L.Valid c m x) {f : Fam p.R} {q : p.Ix} {l l' : Lit Nd C} (hl : l ∈ x.term f q)
      (e : l.Clash l') :
      (l ∈ L.pos c x ∧ ∀ d, L.litColor l = some (c, .inp, d) → f = .inp ∧ d = q) ∨
        f = .inp ∧ L.mark l ∧ ∃ d < q.1, L.litColor l = some (c, .inp, d) := by
    rcases hx.allowed_of_clash hl e with a | ⟨a, f', q', above, a'⟩ | ⟨two, rfl, mark, a⟩
    · exact .inl ⟨pos hl (.inr a), fun d e => by simp_all⟩
    · refine .inl ⟨pos hl (.inl a), fun d e => ?_⟩
      obtain rfl : f' = .inp := by simp_all
      exact above.elim
    · exact .inr ⟨rfl, mark, _, (hx.dep_lt q).elim (by omega) And.right, a⟩
  -- Two literals of the same kind do not conflict. Two of different kinds have different colors, because the grids are
  -- aligned.
  have col := L.litColor_eq_of_clash e
  have := len hx hl
  have := len hy hl'
  have := joins .inp
  rcases kind hx hl e with ⟨a, b⟩ | ⟨rfl, mark, d, lt, a⟩ <;>
    rcases kind hy hl' e.symm with ⟨a', b'⟩ | ⟨rfl, mark', d', lt', a'⟩
  · exact Lit.not_clash_of_holds (fx l a) (fy l' a') e
  · obtain ⟨rfl, _⟩ := b d' (col.trans a')
    omega
  · obtain ⟨rfl, _⟩ := b' d (col.symm.trans a)
    omega
  · exact L.mark_not_clash l l' mark mark' e

/-- **Lemma 24.17.** Aligned grids that fit one label contain the set of a common consistent term, which may include a
term `τ` of unused literals. We take the last term of every list. -/
theorem exists_term_of_fits {G : Finset (Grid p Nd C)} {ω : C.Label} {τ : Finset (Lit Nd C)} {k : ℕ}
    (valid : ∀ x ∈ G, L.Valid c m x) (fits : ∀ x ∈ G, L.Fits c ω x) (joins : ∀ x ∈ G, ∀ y ∈ G, x.Joins y)
    (card : #G ≤ n) (hτ : Fresh (fun l => L.Colored c l ∧ ∀ x ∈ G, L.Unused c x l) k τ) :
    ∃ t, Fresh (L.Colored c) (n * Fintype.card (Fam p.R) * m + k) t ∧ τ ⊆ t ∧ ∀ x ∈ G, σ.meet t ⊆ x.set σ := by
  -- The last terms of all lists have a consistent union.
  let q (x : Grid p Nd C) (f : Fam p.R) : p.Ix := ⟨min (x.len f - 1) p.R, by omega⟩
  have hq {x} (hx : x ∈ G) (f) : (q x f).1 = x.len f - 1 := min_eq_left (by have := (valid x hx).len_le f; omega)
  obtain ⟨t, ht, mem, h⟩ := exists_term_of_choice (σ := σ) valid card q
    (fun x hx f => by have := (valid x hx).len_ne f; rw [hq hx, IsListIndex]; omega)
    fun x hx y hy f g l hl l' hl' => not_clash_newest (valid x hx) (valid y hy) (fits x hx) (fits y hy)
      (joins x hx y hy) (hq hx f) (hq hy g) hl hl'
  -- The unused literals of τ conflict with none of them.
  refine ⟨t ∪ τ, ht.union_of_not_clash (hτ.mono (fun _ => And.left) le_rfl) fun l hl l' hl' e => ?_,
    subset_union_right, fun x hx => (System.meet_antitone subset_union_left).trans (h x hx)⟩
  obtain ⟨x, hx, f, r, hl⟩ := mem l hl
  rcases hτ.mem l' hl' with ⟨ν, rfl⟩ | unused
  exacts [not_clash_node ν l e, (valid x hx).not_clash (unused.2 x hx) hl e.symm]

variable {θ θ' : Finset (Atom p Nd C)}

/-- Corollary 24.19(a): a subset of a sheet-feasible set is sheet-feasible. -/
theorem Realizable.mono (h : L.Realizable c σ θ') (sub : θ ⊆ θ') : L.Realizable c σ θ :=
  let ⟨t, ht, e⟩ := h.term
  ⟨(card_le_card sub).trans h.card, fun a ha => h.mem a (sub ha), t, ht, e.trans (inf_mono sub)⟩

/-- **Corollary 24.19(b).** Any sixteen output grids form a sheet-feasible set. -/
theorem realizable_outputs (card : #θ ≤ 16) (h : ∀ a ∈ θ, ∃ x, L.Output c x ∧ a = .grid x) :
    L.Realizable c σ θ := by
  let G := θ.preimage .grid Atom.grid_injective.injOn
  have out (x) (hx : x ∈ G) : L.Output c x := by
    obtain ⟨y, hy, e⟩ := h _ (mem_preimage.1 hx)
    exact Atom.grid_injective e ▸ hy
  obtain ⟨t, ht, sub⟩ := exists_term_of_full (σ := σ) (n := 16) (fun x hx => (out x hx).valid)
    (fun x hx => (out x hx).full)
    ((card_le_card_of_injOn .grid (fun _ => mem_preimage.1) Atom.grid_injective.injOn).trans card)
    (by have := p.le_R; omega)
  refine ⟨card.trans (Nat.le_add_left ..), fun a ha => ?_, t, ht.mono le_rfl (Nat.le_add_right ..),
    Finset.le_inf fun a ha => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := h a ha
  exacts [hx.valid, sub x (mem_preimage.2 ha)]

/-- **Corollary 24.19(c).** So do sixteen aligned grids that fit one label, together with a short term of unused
literals. -/
theorem realizable_of_fits {G : Finset (Grid p Nd C)} {ω : C.Label} {τ : Finset (Lit Nd C)}
    (valid : ∀ x ∈ G, L.Valid c p.wt x) (fits : ∀ x ∈ G, L.Fits c ω x) (joins : ∀ x ∈ G, ∀ y ∈ G, x.Joins y)
    (card : #G ≤ 16) (hτ : Fresh (fun l => L.Colored c l ∧ ∀ x ∈ G, L.Unused c x l) p.nS τ) :
    L.Realizable c σ (Atom.ofTerm τ ∪ G.map ⟨.grid, Atom.grid_injective⟩) := by
  obtain ⟨t, ht, sub, h⟩ := exists_term_of_fits (σ := σ) valid fits joins card hτ
  refine ⟨(card_union_le ..).trans ?_, fun a ha => ?_, t, ht, Finset.le_inf fun a ha => ?_⟩
  · rw [Atom.ofTerm, card_map, card_map]
    exact Nat.add_le_add hτ.card_le card
  all_goals rcases mem_union.1 ha with ha | ha <;> obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
  exacts [(hτ.mem b hb).imp_right And.left, valid b hb, inf_le (sub hb), h b hb]

end Palette

end Pke.IndependentFactors
