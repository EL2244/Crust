import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.ErrorTermNormalForm

/-! # The identity of the normal form

Theorem 23.22(a), (d) and (e). Where the relations hold and the aggregates vanish, the known parts of the terms with one
unknown add up to one product for each bin and type, plus remainders (`Forest.Norm.identity`). The messages and the
remainders are described monomial by monomial, so that the next pass can treat each remainder as a new unknown term. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {Src Ty Cmp : Type}

/-- Multiplying out a product of sums Σ f + g gives the product of the `g j` and one summand for each choice. -/
theorem prod_sum_add {Pos R : Type} [Fintype Pos] [Fintype Ty] [CommRing R] (f : Pos → Ty → R) (g : Pos → R) :
    ∏ j, (∑ ty, f j ty + g j) = ∏ j, g j + ∑ τ : Choice Pos Ty, ∏ j, (τ.1 j).elim (g j) (f j) := by
  have one (j : Pos) : ∑ ty, f j ty + g j = ∑ o : Option Ty, o.elim (g j) (f j) := by
    rw [Fintype.sum_option, add_comm]
    rfl
  simp only [one]
  rw [Fintype.prod_sum, Fintype.sum_eq_add_sum_subtype_ne _ fun _ => none]
  rfl

namespace Forest.Norm
variable {L : CutLaw σ Src Ty Cmp} {Rt Rc Pos : Type} [Fintype Pos] {Cell : Pos → Type} {m : ℕ}
  {F : Forest L Rt Rc} {Dbt Tg U : Type} (ν : F.Norm Cell m Dbt Tg U)
  [Fintype Nd] [Fintype Ty] [Fintype Cmp] [∀ j, Fintype (Cell j)] [Fintype Dbt]

omit [∀ j, Fintype (Cell j)] in
/-- Sorting the opened roots into bins and merging them gives the products and the remainder of each bin. -/
theorem sum_rootsOpened [Fintype Tg] (u : U) :
    ∑ d with ν.label d = u, ∑ τ, F.rootsOpened (ν.pad (d, τ)) * ν.cof (d, τ) =
      ∑ y with ν.labelTg y = u, (∑ ty, ν.left y ty * ν.right y ty + ν.restOpen y) := by
  simp only [left, right, restOpen, ← F.sum_opened_mul, roots]
  rw [Finset.sum_fiberwise_eq_sum_filter _ _ fun k : ν.Root => (k.2.1 : Tg), Finset.sum_filter,
    Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  have (h : ν.sets.Comp d) : ν.labelTg h.1 = ν.label d := ν.label_near d _ h.1.2
  simp only [Finset.mem_filter_univ, this, rootsOpened, Finset.sum_mul, rootNode]
  split_ifs <;> simp

/-- **Theorem 23.22(a),** for the terms and bins with the unknown `u`. Rename the vertices of each term, multiply out,
replace each message by the roots under which it is posted, and merge these by bins. -/
theorem identity [Fintype Tg] {φ : Poly X F.Node →+* F2} {A : Dbt → Poly X F.Node}
    (node : ∀ j κ, F.OpensAt φ ((ν.ren j).node κ)) (padRen : ∀ j o h, F.OpensAt φ ((ν.ren j).pad o h, []))
    (pad : ∀ o h, F.OpensAt φ (ν.pad o h, [])) (letterRen : ∀ j l, φ ((ν.ren j).letter l) = 0)
    (letter : ∀ l, φ (ν.letter A l) = 0) (u : U) :
    φ (∑ d with ν.label d = u ∧ ν.used d, A d * ∏ j, MvPolynomial.X (ν.node d j)) =
      φ (∑ y with ν.labelTg y = u, (∑ ty, ν.left y ty * ν.right y ty + ν.restOpen y) +
        ∑ d with ν.label d = u, (ν.restAll A d + ν.restData A d + ν.restPads d)) := by
  -- The known part of one term is its opened roots times their cofactors, plus its three remainders.
  have debt (d) : φ (if ν.used d then A d * ∏ j, MvPolynomial.X (ν.node d j) else 0) =
      φ (∑ τ, F.rootsOpened (ν.pad (d, τ)) * ν.cof (d, τ) + (ν.restAll A d + ν.restData A d + ν.restPads d)) := by
    -- Rename each vertex (Theorem 23.20(a)) and multiply out.
    have expand : φ (if ν.used d then A d * ∏ j, MvPolynomial.X (ν.node d j) else 0) =
        φ (ν.restAll A d + ∑ τ, ν.msg A (d, τ) * ν.cof (d, τ)) := by
      simp only [restAll, msg, cof]
      split_ifs
      · rw [map_mul, map_prod, Finset.prod_congr (f := fun j => φ (.X (ν.node d j))) rfl fun j _ =>
          (ν.ren j).identity (node j) (padRen j) (letterRen j) (ν.sets.cell d j) (ν.sets.word d),
          ← map_prod, ← map_mul, prod_sum_add, mul_add, Finset.mul_sum]
        refine congrArg (fun s => φ (_ + s)) (Finset.sum_congr rfl fun τ _ => ?_)
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
        cases τ.1 j <;> simp [xi]
      · simp
    -- Replace each message by its roots (Lemma 23.12).
    have post (τ) := Post.identity (o := (d, τ)) (letter τ) (fun o => map_roots (pad o)) (ν.cof (d, τ))
    rw [expand, map_add, map_sum, Finset.sum_congr rfl fun τ _ => post τ, ← map_sum, ← map_add]
    simp only [Post.foreign_add, add_mul, Finset.sum_add_distrib, restData, restPads]
    exact congrArg φ (by ring)
  -- Add up over the terms with the unknown `u`, and merge the roots by bins.
  rw [← Finset.filter_filter, Finset.sum_filter, ← ν.sum_rootsOpened, ← Finset.sum_add_distrib, map_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => debt d

omit [Fintype Dbt] in
/-- Theorem 23.20(c) in the words of the normal form. A monomial of Ξ keeps only the part of `Y d` that lies in `Y e`,
for one term `e`. -/
theorem xi_mem (d j) : ν.xi d j ∈ F.symbols.span fun W G t => G = .univ ∧ ∃ e θ,
    Fresh (ν.ren j).Own (3 * L.size + 6) θ ∧ W = ν.sets.Y d ∩ ν.sets.Y e ∪ σ.meet θ ∧ (ν.ren j).Small t := by
  refine Symbols.span_le_span ?_ ((ν.ren j).xi_mem _ _ _)
  rintro _ _ t ⟨κ', θ, hθ, rfl, rfl, ht⟩
  obtain ⟨e, he⟩ := ν.good.owner j κ'
  exact ⟨_, _, ⟨rfl, e, θ, hθ, rfl, ht⟩,
    Finset.union_subset_union_left (Finset.inter_subset_inter (ν.good.Y_subset d j) he), by grind⟩

omit [Fintype Nd] [Fintype Ty] [Fintype Cmp] [∀ j, Fintype (Cell j)] [Fintype Dbt] in
/-- Equation (23.1). The window of a root of another term meets a window of the cofactor in a set that contains `B d'`
within the set of a short term. The reason is that the two terms have different strings. -/
theorem exists_term_of_foreign_root {d d' : Dbt} (ne : d' ≠ d) (τ : Choice Pos Ty) (h : ν.sets.Comp d')
    (n : Pos → Nodes Nd L.size) :
    ∃ θ, Fresh ν.sets.Own (Fintype.card Pos * (3 * L.size + 6)) θ ∧
      ν.sets.car h.1 ∩ ν.sets.Y d ∪ ν.sets.B d' ∩ σ.meet θ ⊆ ν.sets.win (d', τ) h ∩
        (ν.sets.Y d ∪ Finset.univ.inf fun j => (τ.1 j).elim .univ fun ty =>
          (ν.ren j).right (ν.sets.cell d j) (ν.sets.word d) ty (n j)) := by
  -- At each index the two windows meet in a large set (Lemma 23.17(c)), and the pools of the indices do not conflict.
  obtain ⟨θ, hθ, sub⟩ := Inside.inf (σ := σ) (c := 3 * L.size + 6) .univ (W := fun j =>
    (τ.1 j).elim (σ.meet (h.2 j).1) (fun ty => (ν.ren j).left (ν.sets.cell d' j) (ν.sets.word d') ty (h.2 j).2) ∩
      (τ.1 j).elim .univ fun ty => (ν.ren j).right (ν.sets.cell d j) (ν.sets.word d) ty (n j))
    (fun j _ => by
      cases τ.1 j with
      | none => exact ⟨_, (h.2 j).1.2, by simp⟩
      | some ty =>
        exact (ν.ren j).distinct.inside_left_inter_right (fun e => ne (ν.good.word (congrArg Prod.snd e)))
          (by rw [ν.good.length, ν.good.length]) ..) ν.good.apart
  refine ⟨θ, hθ.mono (fun l ⟨j, _, hl⟩ => .inr ⟨j, hl⟩) le_rfl, ?_⟩
  rw [Finset.univ_inter] at sub
  exact Finset.subset_inter
    (Finset.union_subset_union Finset.inter_subset_left (Finset.inter_subset_inter_left (sub.trans
      (Finset.inf_mono_fun fun _ _ => Finset.inter_subset_left))))
    (Finset.union_subset_union Finset.inter_subset_right (Finset.inter_subset_right.trans (sub.trans
      (Finset.inf_mono_fun fun _ _ => Finset.inter_subset_right))))

omit [∀ j, Fintype (Cell j)] in
/-- The triples of the remainder from the roots of other terms (Theorem 23.22(e)). -/
theorem restPads_mem (d) : ν.restPads d ∈ F.symbols.span fun W G t => ∃ d' ≠ d, ∃ y ∈ ν.sets.near d', ∃ θ,
    Fresh ν.sets.Own (Fintype.card Pos * (3 * L.size + 6)) θ ∧
      W = ν.sets.car y ∩ ν.sets.Y d ∪ ν.sets.B d' ∩ σ.meet θ ∧ G = .univ ∧ ν.Small t := by
  refine sum_mem fun _ _ => Post.foreign_mul_mem (fun o => F.rootsOpened_mem (ν.pad o)) (ν.cof_mem _) ?_
  rintro ⟨d', _⟩ ne rfl _ _ t _ _ _ ⟨h, rfl, rfl, ht⟩ ⟨n, rfl, rfl, rfl⟩
  have ne : d' ≠ d := fun e => ne (by rw [e])
  obtain ⟨θ, hθ, sub⟩ := ν.exists_term_of_foreign_root ne _ h n
  exact ⟨_, _, ⟨d', ne, _, h.1.2, θ, hθ, rfl, rfl, add_comm t _ ▸ ν.small_add_opened _ (ν.cls_pad _ h ▸ ht)⟩,
    ν.win_pad _ h ▸ sub, by grind⟩

variable {ν} {A : Dbt → Poly X F.Node} {Γ : Dbt → Finset X} {T : Dbt → Set (Multiset (NodeClass Rc Ty))}

omit [Fintype Dbt] in
/-- A stronger form of Theorem 23.22(d). Each monomial of a message has the window of one of its roots. Its multidegree
is one of the datum plus a part from each renaming, which is small together with the right factor that is kept there. -/
theorem msg_mem_win (hA : ∀ d, A d ∈ F.symbols.Mon (ν.sets.Y d ∪ ν.sets.B d) (Γ d) (T d)) (o) :
    ν.msg A o ∈ F.symbols.span fun W G t => ∃ h, ∃ t₁ ∈ T o.1, ∃ t₀ : Pos → Multiset (NodeClass Rc Ty),
      W = ν.sets.win o h ∧ G = ν.sets.Y o.1 ∪ ν.sets.B o.1 ∪ Γ o.1 ∧ t = t₁ + ∑ j, t₀ j ∧
      ∀ j, (ν.ren j).Small (t₀ j + (o.2.1 j).elim 0 ((ν.ren j).rightDegree m)) := by
  -- The choice has a type at some index `j₀`.
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 o.2.2
  obtain ⟨ty₀, hty₀⟩ := Option.ne_none_iff_exists'.1 hj₀
  unfold msg
  split_ifs
  swap
  · exact zero_mem _
  -- Multiply the triples of the datum by those of the factors at the indices. Each factor keeps the part of `Y` that it
  -- shares with some term `e`, and at `j₀` this is the term itself.
  refine Symbols.mul_mem_span_of_subset (Symbols.Mon_le_span
    (p := fun W G t => W = _ ∧ G = _ ∧ t ∈ T o.1) (fun _ ht => ⟨rfl, rfl, ht⟩) (hA o.1)) (Symbols.prod_mem_span .univ
    (p := fun j W t => ∃ (e : Dbt) (h : Terms (ν.ren j).Own (3 * L.size + 6) × CutLaw.Renaming.Comp L),
      W = ν.sets.Y o.1 ∩ ν.sets.Y e ∪ (o.2.1 j).elim (σ.meet h.1)
        (fun ty => (ν.ren j).left (ν.sets.cell o.1 j) (ν.sets.word o.1) ty h.2) ∧ (j = j₀ → e = o.1) ∧
      (ν.ren j).Small (t + (o.2.1 j).elim 0 ((ν.ren j).rightDegree m))) fun j _ => ?_) ?_
  swap
  -- By (Enough bins), the carrier of some bin lies in all these parts. This bin completes the component.
  · rintro _ _ t₁ _ _ _ ⟨rfl, rfl, ht₁⟩ ⟨rfl, w, t₀, h, rfl, rfl⟩
    choose e h hw he small using fun j => h j (Finset.mem_univ j)
    obtain ⟨y, hy, sub⟩ := ν.good.meet o.1 e j₀
    have near := ν.good.near _ y hy
    have sub' (j : Pos) : ν.sets.car y ⊆ ν.sets.Y (e j) := if ej : j = j₀ then by rwa [he j ej] else sub j ej
    have : ν.sets.win o ⟨⟨y, hy⟩, h⟩ ⊆ (ν.sets.Y o.1 ∪ ν.sets.B o.1) ∩ Finset.univ.inf w :=
      Finset.subset_inter (Finset.union_subset_union near Finset.inter_subset_left) (Finset.le_inf fun j _ =>
        hw j ▸ Finset.union_subset_union (Finset.subset_inter near (sub' j))
          (Finset.inter_subset_right.trans (Finset.inf_le (Finset.mem_univ j))))
    exact ⟨_, _, ⟨⟨⟨y, hy⟩, h⟩, t₁, ht₁, t₀, rfl, rfl, rfl, small⟩, this, by grind⟩
  -- The factor at an index is a remainder Ξ or a left factor π, and Theorem 23.20 describes both.
  · cases hj : o.2.1 j with
    | none =>
      refine Symbols.span_le_span ?_ (ν.xi_mem _ j)
      rintro _ _ t ⟨rfl, e, θ, hθ, rfl, ht⟩
      exact ⟨_, _, ⟨rfl, e, (⟨θ, hθ⟩, ty₀, ⟨∅, by simp⟩, ⟨∅, by simp⟩), rfl, fun ej => absurd (ej ▸ hj) hj₀,
        by simpa using ht⟩, subset_rfl, subset_rfl⟩
    | some ty =>
      refine Symbols.span_le_span ?_ ((ν.ren j).pi_mem _ _ ty)
      rintro _ _ _ ⟨h, rfl, rfl, rfl⟩
      exact ⟨_, _, ⟨rfl, o.1, (⟨∅, .empty⟩, h), rfl, fun _ => rfl,
        (ν.ren j).small_left_add_right (by rw [ν.good.length]) ..⟩,
        Finset.union_subset_union_left (Finset.inter_subset_left.trans (ν.good.Y_subset _ j)), by grind⟩

omit [Fintype Dbt] in
/-- **Theorem 23.22(d).** Each monomial of a message has the window of one of the roots under which it is posted, so
these roots can hide it. -/
theorem msg_mem (hA : ∀ d, A d ∈ F.symbols.Mon (ν.sets.Y d ∪ ν.sets.B d) (Γ d) (T d)) (o) :
    ν.msg A o ∈ F.symbols.span fun W _ _ => ∃ h, W = F.rootWin (ν.pad o h) :=
  Symbols.span_le_span (fun W G _ ⟨h, _, _, _, hW, _⟩ => ⟨W, G, ⟨h, hW.trans (ν.win_pad o h).symm⟩, subset_rfl,
    subset_rfl⟩) (msg_mem_win hA o)

/-- The triples of the remainder from the messages of other terms (Theorem 23.22(e)). -/
theorem restData_mem (hA : ∀ d, A d ∈ F.symbols.Mon (ν.sets.Y d ∪ ν.sets.B d) (Γ d) (T d)) (d) :
    ν.restData A d ∈ F.symbols.span fun W G t => ∃ d' ≠ d, ∃ y ∈ ν.sets.near d', ∃ θ, ∃ t₁ ∈ T d', ∃ t₀,
      Fresh ν.sets.Own (Fintype.card Pos * (3 * L.size + 6)) θ ∧
      W = ν.sets.car y ∩ ν.sets.Y d ∪ ν.sets.B d' ∩ σ.meet θ ∧ G = ν.sets.Y d' ∪ ν.sets.B d' ∪ Γ d' ∧
      t = t₁ + t₀ ∧ ν.Small t₀ := by
  refine sum_mem fun _ _ => Post.foreign_mul_mem (msg_mem_win hA) (ν.cof_mem _) ?_
  rintro ⟨d', τ⟩ ne rfl _ _ _ _ _ _ ⟨h, t₁, ht₁, t₀, rfl, rfl, rfl, small⟩ ⟨n, rfl, rfl, rfl⟩
  have ne : d' ≠ d := fun e => ne (by rw [e])
  have : Nonempty Pos := ⟨(Function.ne_iff.1 τ.2).choose⟩
  obtain ⟨θ, hθ, sub⟩ := ν.exists_term_of_foreign_root ne _ h n
  exact ⟨_, _, ⟨d', ne, _, h.1.2, θ, t₁, ht₁, _, hθ, rfl, rfl, by rw [add_assoc, ← Finset.sum_add_distrib],
    ν.small_sum small⟩, sub, by grind⟩

omit [Fintype Dbt] in
/-- The triples of the summand that takes the remainder Ξ at every index (Theorem 23.22(e)). -/
theorem restAll_mem [Nonempty Pos] (hA : ∀ d, A d ∈ F.symbols.Mon (ν.sets.Y d ∪ ν.sets.B d) (Γ d) (T d)) (d) :
    ν.restAll A d ∈ F.symbols.span fun W G t => ∃ (e : Pos → Dbt) (θ : _), ∃ t₁ ∈ T d, ∃ t₀,
      Fresh ν.sets.Own (Fintype.card Pos * (3 * L.size + 6)) θ ∧
      W = (ν.sets.Y d ∩ Finset.univ.inf fun j => ν.sets.Y (e j)) ∪ ν.sets.B d ∩ σ.meet θ ∧
      G = ν.sets.Y d ∪ ν.sets.B d ∪ Γ d ∧ t = t₁ + t₀ ∧ ν.Small t₀ := by
  unfold restAll
  split_ifs
  swap
  · exact zero_mem _
  -- Multiply the triples of the datum by those of the remainders Ξ.
  refine Symbols.mul_mem_span_of_subset (Symbols.Mon_le_span
    (p := fun W G t => W = _ ∧ G = _ ∧ t ∈ T d) (fun _ ht => ⟨rfl, rfl, ht⟩) (hA d))
    (Symbols.prod_mem_span .univ fun j _ => ν.xi_mem d j) ?_
  rintro _ _ t₁ _ _ _ ⟨rfl, rfl, ht₁⟩ ⟨rfl, w, t₀, h, rfl, rfl⟩
  choose e θ hθ hw small using fun j => h j (Finset.mem_univ j)
  -- Their terms come from pools that do not conflict, so they combine into one.
  obtain ⟨ϑ, hϑ, sub⟩ := Inside.inf (σ := σ) .univ (fun j _ => ⟨θ j, hθ j, Finset.inter_subset_right⟩) ν.good.apart
  have : (ν.sets.Y d ∩ Finset.univ.inf fun j => ν.sets.Y (e j)) ∪ σ.meet ϑ ⊆ Finset.univ.inf w :=
    Finset.le_inf fun j hj => hw j ▸ Finset.union_subset_union (Finset.inter_subset_inter_left (Finset.inf_le hj))
      ((Finset.univ_inter _).ge.trans (sub.trans (Finset.inf_le hj)))
  exact ⟨_, _, ⟨e, ϑ, t₁, ht₁, _, hϑ.mono (fun l ⟨j, _, hl⟩ => .inr ⟨j, hl⟩) le_rfl, rfl, rfl, rfl, ν.small_sum small⟩,
    by grind, by grind⟩

end Forest.Norm

end Pke.IndependentFactors
