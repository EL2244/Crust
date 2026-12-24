import DenseCNF.Matroids.Polytope
import DenseCNF.Matroids.Rado
import Shared.Algebra.Graphs.Matchings
/-!
# A vertex of the polytope (Section 10.2)

An element is a clause together with one of its equations. Each clause spreads the weight `1 + a` over its elements, so
that no set of elements weighs more than its rank. We take a vertex of this polytope, and regard each element as an edge
between its clause and its part. This graph is a forest. What follows uses only a consequence: its edges can be directed
so that every node has at most one parent.
-/
namespace DenseCNF.WellSpread
open Finset Polytope
variable {α ι κ : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι] [DecidableEq κ]

/-- Weights in the polytope of `r` that add up to `1 + a` in each clause. -/
structure Weights (r : Finset α → ℕ) (clause : α → ι) (a : ℝ) (y : α → ℝ) : Prop extends Feasible r y where
  total : ∀ i, ∑ e with clause e = i, y e = 1 + a

/-- The edges of nonzero weight, directed as in a rooted forest. Those in `children` lead from a clause down to a part,
and the others from a part down to a clause. Each part and each clause has at most one parent. -/
structure Rooted (clause : α → ι) (part : α → κ) (y : α → ℝ) (children : Finset α) : Prop where
  part_unique : ∀ e ∈ children, ∀ e' ∈ children, part e = part e' → e = e'
  clause_unique : ∀ e ∉ children, ∀ e' ∉ children, y e ≠ 0 → y e' ≠ 0 → clause e = clause e' → e = e'

variable {r : Finset α → ℕ} {clause : α → ι} {a : ℝ}

/-- The polytope is not empty. The hypothesis holds for a fraction `p / q ≥ 1 + a`, and we apply Rado's theorem to `p`
copies of each clause and `q` times the rank. -/
theorem exists_weights (hr : IsRank r) (ha : 0 ≤ a)
    (expands : ∀ R : Finset ι, (1 + a) * #R ≤ r {e | clause e ∈ R}) : ∃ y, Weights r clause a y := by
  obtain ⟨p, q, hq, above, expands⟩ :
      ∃ p q : ℕ, 0 < q ∧ (1 + a) * q ≤ p ∧ ∀ R : Finset ι, p * #R ≤ q * r {e | clause e ∈ R} := by
    refine ⟨_, _, (Fintype.card ι).factorial_pos, Nat.le_ceil _, fun R => ?_⟩
    obtain rfl | nonempty := R.eq_empty_or_nonempty
    · simp
    obtain ⟨c, hc⟩ := Nat.dvd_factorial nonempty.card_pos (card_le_univ R)
    rw [hc, mul_comm, mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.ceil_le.2 ?_)
    push_cast
    linarith [mul_le_mul_of_nonneg_left (expands R) c.cast_nonneg]
  have rado : RadoCondition (fun A => q * r A) fun c : ι × Fin p => ({e | clause e = c.1} : Finset α) := fun S =>
    calc #S ≤ #(S.image Prod.fst ×ˢ (univ : Finset (Fin p))) :=
          card_le_card fun c hc => mem_product.2 ⟨mem_image_of_mem _ hc, mem_univ _⟩
      _ = p * #(S.image Prod.fst) := by simp [mul_comm]
      _ ≤ _ := (expands _).trans (Nat.mul_le_mul_left q (hr.mono fun e => by simp))
  obtain ⟨t, mem, independent⟩ := rado.exists_transversal (hr.const_mul q)
  simp only [mem_filter, mem_univ, true_and] at mem
  have p_pos : (0 : ℝ) < p := above.trans_lt' (by positivity)
  have weight (A : Finset α) : ∑ e ∈ A, ((1 + a) * #{c | t c = e} / p : ℝ) = (1 + a) * #{c | t c ∈ A} / p := by
    simp only [← sum_div, ← mul_sum, card_eq_sum_ones, ← Nat.cast_sum, sum_fiberwise_eq_sum_filter]
  refine ⟨fun e => (1 + a) * #{c | t c = e} / p, ⟨fun e => by positivity, fun A => ?_⟩, fun i => ?_⟩
  · have count : (#{c | t c ∈ A} : ℝ) ≤ q * r A :=
      mod_cast (independent _).trans (Nat.mul_le_mul_left q (hr.mono (image_subset_iff.2 (by simp))))
    rw [weight, div_le_iff₀' p_pos]
    calc _ ≤ (1 + a) * (q * r A) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  · rw [weight, show ({c | t c ∈ ({e | clause e = i} : Finset α)} : Finset _) = {i} ×ˢ univ by
      ext c; simp only [mem_filter, mem_univ, mem, mem_product, mem_singleton, true_and, and_true]]
    simp [p_pos.ne']

/-- The two ends of an edge. -/
def ends (clause : α → ι) (part : α → κ) (e : α) : Finset (ι ⊕ κ) := {.inl (clause e), .inr (part e)}

/-- The edges of nonzero weight form a forest: any `j ≥ 1` of them have more than `j` ends. -/
def IsForest (clause : α → ι) (part : α → κ) (y : α → ℝ) : Prop :=
  ∀ S : Finset α, S.Nonempty → (∀ e ∈ S, y e ≠ 0) → #S < #(S.biUnion (ends clause part))

/-- Otherwise some change of the weights preserves the total of every clause and of every part. These are fewer
conditions than nodes, since both kinds of total add up to the same number. -/
theorem isForest_of_rigid [Fintype κ] {part : α → κ} {y : α → ℝ}
    (rigid : ∀ δ : α → ℝ, (∀ e, y e = 0 → δ e = 0) → (∀ i, ∑ e with clause e = i, δ e = 0) →
      (∀ k, ∑ e with part e = k, δ e = 0) → δ = 0) : IsForest clause part y := by
  rintro S ⟨e₀, he₀⟩ support
  by_contra! few
  let nodes := (S.biUnion (ends clause part)).erase (.inl (clause e₀))
  have count : #nodes + 1 = #(S.biUnion (ends clause part)) :=
    card_erase_add_one (mem_biUnion.2 ⟨e₀, he₀, mem_insert_self ..⟩)
  obtain ⟨δ, nonzero, solves⟩ := Matrix.exists_ne_zero_mulVec_eq_zero_of_card_lt (K := ℝ) (n := α)
    (m := nodes ⊕ (Sᶜ : Finset α))
    (.of (Sum.elim (fun x e => if x.1 ∈ ends clause part e then 1 else 0) fun e' => Pi.single e'.1 1))
    (by simp only [Fintype.card_sum, Fintype.card_coe, ← card_add_card_compl S]; omega)
  have outside (e : α) (he : e ∉ S) : δ e = 0 := by
    simpa [Matrix.mulVec] using congrFun solves (.inr ⟨e, mem_compl.2 he⟩)
  have balanced (x : ι ⊕ κ) (ne : x ≠ .inl (clause e₀)) : ∑ e with x ∈ ends clause part e, δ e = 0 := by
    by_cases hx : x ∈ S.biUnion (ends clause part)
    · simpa [Matrix.mulVec, dotProduct, sum_filter] using congrFun solves (.inl ⟨x, mem_erase.2 ⟨ne, hx⟩⟩)
    · exact sum_eq_zero fun e he => outside e fun h => hx (mem_biUnion.2 ⟨e, h, (mem_filter.1 he).2⟩)
  have parts (k) : ∑ e with part e = k, δ e = 0 := by simpa [ends, eq_comm] using balanced (.inr k) Sum.inr_ne_inl
  have others (i) (ne : i ≠ clause e₀) : ∑ e with clause e = i, δ e = 0 := by
    simpa [ends, eq_comm] using balanced (.inl i) (mt Sum.inl.inj ne)
  refine nonzero (rigid δ (fun e he => outside e fun h => support e h he) (fun i => ?_) parts)
  obtain ne | rfl := ne_or_eq i (clause e₀)
  · exact others i ne
  rw [← Fintype.sum_eq_single (clause e₀) others, sum_fiberwise, ← sum_fiberwise univ part]
  exact sum_eq_zero fun k _ => parts k

omit [Fintype ι] in
/-- By Hall's theorem, each edge of a forest can be made the parent edge of one of its ends. -/
theorem IsForest.exists_rooted [Nonempty κ] {part : α → κ} {y : α → ℝ} (forest : IsForest clause part y) :
    ∃ children, Rooted clause part y children := by
  obtain ⟨lower, injective, mem⟩ := Bipartite.exists_injOn (ends clause part) {e | y e ≠ 0} fun S support => by
    obtain rfl | nonempty := S.eq_empty_or_nonempty
    exacts [Nat.zero_le _, (forest S nonempty fun e he => (mem_filter.1 (support he)).2).le]
  simp only [Set.InjOn, mem_coe, mem_filter, mem_univ, true_and, ends, mem_insert, mem_singleton] at injective mem
  refine ⟨({e | y e ≠ 0 ∧ lower e = .inr (part e)} : Finset α), ?_, ?_⟩ <;> simp only [mem_filter_univ] <;> grind

/-- **Lemma 10.2.** At a vertex of the polytope, the edges between the clauses and the parts of a chain of tight sets
form a forest. -/
theorem exists_vertex (hr : IsRank r) (nonempty : ∃ y, Weights r clause a y) :
    ∃ (y : α → ℝ) (n : ℕ) (part : α → Fin (n + 1)),
      Weights r clause a y ∧ (∀ e, Tight r y {e' | part e' < part e}) ∧ IsForest clause part y := by
  obtain ⟨y, hy : Weights r clause a y, vertex⟩ := (measure (loose r ·)).wf.has_min {y | Weights r clause a y} nonempty
  obtain ⟨n, part, chain, unions⟩ := hy.exists_parts hr
  refine ⟨y, n, part, hy, chain, isForest_of_rigid fun δ support clauses parts => ?_⟩
  have free : Free r y δ := ⟨support, fun A hA => by
    rw [show A = ({e | part e ∈ A.image part} : Finset α) by
      ext e; simpa using ⟨fun h => ⟨e, h, rfl⟩, fun ⟨f, hf, same⟩ => unions A hA f hf e same.symm⟩,
      ← sum_fiberwise_eq_sum_filter]
    exact sum_eq_zero fun k _ => parts k⟩
  ext e
  by_contra moves
  obtain ⟨s, -, feasible, fewer⟩ := hy.move free moves
  exact vertex _ ⟨feasible, fun i => by simp [sum_add_distrib, ← mul_sum, hy.total, clauses]⟩ fewer

end DenseCNF.WellSpread
