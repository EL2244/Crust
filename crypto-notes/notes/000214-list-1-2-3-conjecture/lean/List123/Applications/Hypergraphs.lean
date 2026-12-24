import List123.Applications.Conditions

/-!
# Edge weightings of hypergraphs (Corollaries 6.6 and 6.7)

Both corollaries use the forms `ℓ_uv`, whose variables are the edges that contain exactly one of `u` and `v`. The weak
version follows the paper. For the strong version the paper counts in each component of the graph of pairs. Here the same
inequality is proved by handing out tokens, as in Lemma 2.1.
-/

open Finset

namespace List123

variable {K V E : Type*} [Field K] [DecidableEq V] {H : E → Finset V} {r : ℕ}

variable (K H) in
/-- The forms `ℓ_uv`: the sum at `u` minus the sum at `v`. -/
def hyperForms : Matrix (V × V) E K := .of fun p e => (if p.1 ∈ H e then 1 else 0) - if p.2 ∈ H e then 1 else 0

theorem hyperForms_eq_zero {p : V × V} {e : E} : hyperForms K H p e = 0 ↔ (p.1 ∈ H e ↔ p.2 ∈ H e) := by
  by_cases h₁ : p.1 ∈ H e <;> by_cases h₂ : p.2 ∈ H e <;> simp [hyperForms, h₁, h₂]

variable [Fintype E]

theorem hyperForms_dotProduct (u v : V) (y : E → K) : hyperForms K H (u, v) ⬝ᵥ y = hyperSum H y u - hyperSum H y v := by
  simp [hyperForms, hyperSum, dotProduct, sub_mul, sum_filter]

/-! ## The weak version -/

variable (H) in
/-- The edge `e` has no vertex of degree one. -/
def IsInnerEdge (e : E) : Prop := ∀ v ∈ H e, ∃ e' ≠ e, v ∈ H e'

/-- In a uniform hypergraph, the edges with no vertex of degree one can be assigned distinct adjacent edges. -/
theorem exists_distinct_adjacent_edges (hr : 0 < r) (hH : ∀ e, #(H e) = r) :
    ∃ f : {e // IsInnerEdge H e} → E, f.Injective ∧ ∀ e, f e ≠ e.1 ∧ (H e.1 ∩ H (f e)).Nonempty := by
  classical
  let adjacent (e : E) : Finset E := {e' | e' ≠ e ∧ (H e ∩ H e').Nonempty}
  have hall (J : Finset E) (hJ : ∀ e ∈ J, IsInnerEdge H e) : #J ≤ #(J.biUnion adjacent) := by
    have meets {e e' v} (he : e ∈ J) (hne : e' ≠ e) (hv : v ∈ H e) (hv' : v ∈ H e') : e' ∈ J.biUnion adjacent :=
      mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, hne, v, mem_inter.2 ⟨hv, hv'⟩⟩⟩
    generalize J.biUnion adjacent = N at meets
    -- The edges of `J \ N` are pairwise disjoint, and their vertices are covered by the edges of `N \ J`.
    have disjoint : ((J \ N : Finset E) : Set E).PairwiseDisjoint H := fun e he e' he' hne =>
      disjoint_left.2 fun v hv hv' => (mem_sdiff.1 he').2 (meets (mem_sdiff.1 he).1 hne.symm hv hv')
    have covered : (J \ N).biUnion H ⊆ (N \ J).biUnion H := by
      simp only [subset_iff, mem_biUnion, mem_sdiff]
      rintro v ⟨e, ⟨heJ, heN⟩, hv⟩
      obtain ⟨e', hne, hv'⟩ := hJ e heJ v hv
      exact ⟨e', ⟨meets heJ hne hv hv', fun he' => heN (meets he' hne.symm hv' hv)⟩, hv'⟩
    have : #(J \ N) * r ≤ #(N \ J) * r := by
      simpa [card_biUnion disjoint, hH] using (card_le_card covered).trans card_biUnion_le
    exact card_sdiff_le_card_sdiff_iff.1 (Nat.le_of_mul_le_mul_right this hr)
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective fun e : {e // IsInnerEdge H e} => adjacent e).1
    fun J => by
      simpa [card_image_of_injective J Subtype.val_injective, image_biUnion] using
        hall (J.image Subtype.val) (forall_mem_image.2 fun e _ => e.2)
  exact ⟨f, inj, fun e => (mem_filter.1 (hf e)).2⟩

/-- With positive weights, a vertex that lies only in `e` has a smaller sum than one that lies in `e` and another edge. -/
theorem hyperSum_lt_of_degree_one {y : E → ℝ} (hy : ∀ e, 0 < y e) {e e' : E} {u v : V} (hne : e' ≠ e) (hu : u ∈ H e)
    (hu' : u ∈ H e') (hv : ∀ e' ≠ e, v ∉ H e') : hyperSum H y v < hyperSum H y u :=
  sum_lt_sum_of_subset (i := e') (fun x hx => by grind) (by simpa) (by simpa using hv e' hne) (hy e') fun x _ _ => (hy x).le

/-- **Corollary 6.6.** -/
theorem weak_hypergraph_weighting : WeakHypergraphWeighting := by
  classical
  intro V E _ _ _ H r hr hH simple meets L hL
  obtain ⟨f, inj, hf⟩ := exists_distinct_adjacent_edges (by omega) hH
  -- Each inner edge `e` gets a form `ℓ_uv` in which the variable of `f e` occurs.
  have pair (e : {e // IsInnerEdge H e}) : ∃ u ∈ H e, ∃ v ∈ H e, hyperForms ℝ H (u, v) (f e) ≠ 0 := by
    obtain ⟨hne, u, hu⟩ := hf e
    obtain ⟨v, hv, hv'⟩ := not_subset.1 fun h : H e ⊆ H (f e) =>
      hne (simple (eq_of_subset_of_card_le h (by simp [hH]))).symm
    exact ⟨u, (mem_inter.1 hu).1, v, hv, by simp [hyperForms_eq_zero, (mem_inter.1 hu).2, hv']⟩
  choose u hu v hv occurs using pair
  obtain ⟨y, hy, hne⟩ := exists_ne_of_two_mul_le ((hyperForms ℝ H).submatrix (fun e => (u e, v e)) id) (c := 2)
    (fun _ => True) (fun _ => 0) (fun e => (hL e).1) fun J _ =>
      Nat.mul_le_mul_left 2 (card_le_card_of_injOn f (fun e he => mem_occurring.2 ⟨e, he, occurs e⟩) inj.injOn)
  refine ⟨y, hy, fun e => ?_⟩
  by_cases inner : IsInnerEdge H e
  · refine ⟨_, hu ⟨e, inner⟩, _, hv ⟨e, inner⟩, ?_⟩
    rw [← sub_ne_zero, ← hyperForms_dotProduct]
    exact hne ⟨e, inner⟩ trivial
  · obtain ⟨v, hv, alone⟩ : ∃ v ∈ H e, ∀ e' ≠ e, v ∉ H e' := by simpa [IsInnerEdge] using inner
    obtain ⟨e', hne, u, hu⟩ := meets e
    rw [mem_inter] at hu
    exact ⟨v, hv, u, hu.1, (hyperSum_lt_of_degree_one (fun e => (hL e).2 _ (hy e)) hne hu.1 hu.2 alone).ne⟩

theorem uniform_one_two_three : UniformOneTwoThree := by
  classical
  intro V E _ _ _ H r hr hH simple meets
  obtain ⟨y, hy, hne⟩ := weak_hypergraph_weighting V E H r hr hH simple meets (fun _ => (Icc 1 3).image Nat.cast)
    fun _ => ⟨by rw [card_image_of_injective _ Nat.cast_injective]; simp,
      forall_mem_image.2 fun k hk => Nat.cast_pos.2 (mem_Icc.1 hk).1⟩
  choose k hk hky using fun e => mem_image.1 (hy e)
  have cast (v : V) : hyperSum H y v = (hyperSum H k v : ℕ) := by simp [hyperSum, hky]
  exact ⟨k, hk, by simpa only [cast, ne_eq, Nat.cast_inj] using hne⟩

/-! ## The strong version

Fix the set `N` of the edges that occur in some of the forms. At each vertex `u` of each edge `e ∈ N` there are `r - 1` tokens.
They go to the pairs `uv` inside one edge at `u`, the *host*. -/

section Tokens
variable (H) (N : Finset E)

open Classical in
/-- The host is an edge at `u` outside `N` if there is one, and otherwise `e` itself. -/
noncomputable def host (u : V) (e : E) : E := if h : ∃ e' ∉ N, u ∈ H e' then h.choose else e

/-- The edges from which the pair `uv` takes a token at `u`. -/
noncomputable def tokensAt (u v : V) : Finset E := {e ∈ N | u ∈ H e ∧ v ∈ (H (host H N u e)).erase u}

variable {H N}

theorem sum_card_tokensAt_le [Fintype V] (hH : ∀ e, #(H e) ≤ r) :
    ∑ p : V × V, #(tokensAt H N p.1 p.2) ≤ #N * (r * (r - 1)) := by
  have few {e u} (hu : u ∈ H e) : #((H (host H N u e)).erase u) ≤ r - 1 := by
    have : u ∈ H (host H N u e) := by
      unfold host
      split_ifs with h
      exacts [h.choose_spec.2, hu]
    exact (card_erase_of_mem this).trans_le (Nat.sub_le_sub_right (hH _) 1)
  calc ∑ p : V × V, #(tokensAt H N p.1 p.2) = ∑ e ∈ N, ∑ u ∈ H e, #((H (host H N u e)).erase u) := by
        simp only [tokensAt, card_filter, sum_comm (t := N), Fintype.sum_prod_type, ite_and]
        simp [-mem_erase]
    _ ≤ #N * (r * (r - 1)) := sum_le_card_nsmul _ _ _ fun e _ =>
        (sum_le_card_nsmul _ _ _ fun _ => few).trans (Nat.mul_le_mul_right _ (hH e))

/-- Let `u` and `v` lie in the same edges outside `N`. Their pair takes a token at `u` from each edge of `N` that
contains both, and from every edge of `N` at `u` if they share an edge outside `N`. -/
theorem mem_tokensAt {u v : V} {e : E} (hne : u ≠ v) (same : ∀ e ∉ N, u ∈ H e → v ∈ H e) (he : e ∈ N) (hu : u ∈ H e)
    (hv : v ∈ H e ∨ ∃ e' ∉ N, u ∈ H e') : e ∈ tokensAt H N u v := by
  refine mem_filter.2 ⟨he, hu, mem_erase.2 ⟨hne.symm, ?_⟩⟩
  unfold host
  split_ifs with h
  exacts [same _ h.choose_spec.1 h.choose_spec.2, hv.resolve_right h]

/-- A pair in a common edge, with all the variables of its form in `N`, gets as many tokens as it needs spare values. -/
theorem le_card_tokensAt {u v : V} {e : E} (hu : u ∈ H e) (hv : v ∈ H e) (notTwins : ¬ ∀ e, u ∈ H e ↔ v ∈ H e)
    (same : ∀ e ∉ N, u ∈ H e ↔ v ∈ H e) :
    1 + extraCopies (hyperForms K H) (u, v) ≤ #(tokensAt H N u v) + #(tokensAt H N v u) := by
  classical
  have hne : u ≠ v := fun h => notTwins (by simp [h])
  have atU {e} := mem_tokensAt (e := e) hne fun e he => (same e he).1
  have atV {e} := mem_tokensAt (e := e) hne.symm fun e he => (same e he).2
  by_cases he : e ∈ N
  · -- The common edge gives a token at each of the two vertices.
    exact add_le_add (card_pos.2 ⟨e, atU he hu (.inl hv)⟩)
      ((extraCopies_le_one _ _).trans (card_pos.2 ⟨e, atV he hv (.inl hu)⟩))
  · -- Every variable of the form gives a token, and there is at least one variable.
    have occurs {x} : x ∈ occurring (hyperForms K H) {(u, v)} ↔ ¬ (u ∈ H x ↔ v ∈ H x) := by simp [hyperForms_eq_zero]
    have each : occurring (hyperForms K H) {(u, v)} ⊆ tokensAt H N u v ∪ tokensAt H N v u := fun x hx => by
      rw [occurs] at hx
      have hxN : x ∈ N := by_contra fun h => hx (same x h)
      obtain h | h : u ∈ H x ∨ v ∈ H x := by grind
      exacts [mem_union_left _ (atU hxN h (.inr ⟨e, he, hu⟩)), mem_union_right _ (atV hxN h (.inr ⟨e, he, hv⟩))]
    have h₁ := card_pos.2 ((not_forall.1 notTwins).imp fun _ => occurs.2)
    have h₂ := (card_le_card each).trans (card_union_le _ _)
    unfold extraCopies
    split <;> omega

end Tokens

/-- **Corollary 6.7.** -/
theorem strong_hypergraph_weighting : StrongHypergraphWeighting := by
  intro K _ _ V E _ _ _ H r _ hH noTwins a L hL
  let _ : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  have count (J : Finset (V × V)) (hJ : ∀ p ∈ J, p.1 < p.2 ∧ ∃ e, p.1 ∈ H e ∧ p.2 ∈ H e) :
      ∑ p ∈ J, (1 + extraCopies (hyperForms K H) p) ≤ (r ^ 2 - r) * #(occurring (hyperForms K H) J) := by
    let N := occurring (hyperForms K H) J
    calc ∑ p ∈ J, (1 + extraCopies (hyperForms K H) p)
        ≤ ∑ p ∈ J, (#(tokensAt H N p.1 p.2) + #(tokensAt H N p.2 p.1)) := sum_le_sum fun p hp => by
          obtain ⟨lt, e, hu, hv⟩ := hJ p hp
          exact le_card_tokensAt hu hv (fun h => lt.ne (noTwins _ _ h)) fun e he =>
            hyperForms_eq_zero.1 (by_contra fun h => he (mem_occurring.2 ⟨p, hp, h⟩))
      _ ≤ ∑ p : V × V, #(tokensAt H N p.1 p.2) := sum_add_swap_le (fun p hp => (hJ p hp).1) _
      _ ≤ #N * (r * (r - 1)) := sum_card_tokensAt_le hH
      _ = (r ^ 2 - r) * #N := by rw [mul_comm, Nat.mul_sub_one, sq]
  obtain ⟨y, hy, hne⟩ := exists_ne_of_count (hyperForms K H) _ (fun p => a p.2 - a p.1) hL count
  simp only [Prod.forall, hyperForms_dotProduct] at hne
  refine ⟨y, hy, fun e u hu v hv huv eq => ?_⟩
  rcases lt_or_gt_of_ne huv with lt | lt
  · exact hne u v ⟨lt, e, hu, hv⟩ (by linear_combination eq)
  · exact hne v u ⟨lt, e, hv, hu⟩ (by linear_combination -eq)

end List123
