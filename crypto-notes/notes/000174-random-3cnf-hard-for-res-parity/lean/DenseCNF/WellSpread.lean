import DenseCNF.Lines
import DenseCNF.WellSpread.LeadingTerms
import DenseCNF.WellSpread.Ordinary
import DenseCNF.WellSpread.Pivots
import DenseCNF.WellSpread.Solving
/-!
# Well-spread solutions (Section 10)

Linear clauses with a fraction `a` of their rank to spare have a random solution that is hard to guess. As in the paper,
each clause selects at random the equation that will satisfy it, and everything else is uniform. The selection comes
from a vertex of a polytope, whose clauses and parts form a forest (`Vertex`).

We make the parts independent of each other (`LeadingTerms`). Then we start from one fixed selection and change it along
disjoint paths (`Paths`), which one swap rounding chooses (`Pivots`). This gives Lemma 9.3. The shorter proof for
ordinary clauses, Lemma 9.2, is in `Ordinary`.
-/
noncomputable section
namespace DenseCNF
open Finset ProofSystems

namespace WellSpread
variable {E α ι : Type} [AddCommGroup E] [Module 𝔽₂ E] [Finite E] [DecidableEq α] [Fintype α] [DecidableEq ι]
  [Fintype ι] {clause : α → ι} {v : α → E} {a : ℝ}

/-- **The selection.** With `a` to spare, each clause can select one of its forms so that the selected forms are
independent, and any given space `Z` is likely to add `Ω(a dim Z)` dimensions to them. The random variable is `2⁻ᴳ`,
where `G` is the number of dimensions added. -/
theorem exists_selection (ha : 0 < a) (ha1 : a ≤ 1)
    (expands : ∀ R : Finset ι, (1 + a) * #R ≤ dim (spanOf v {e | clause e ∈ R})) :
    ∃ ν : Law (ι → α), (∀ t ∈ ν.support, (∀ i, clause (t i) = i) ∧ Fintype.card ι ≤ dim (spanOf (v ∘ t) univ)) ∧
      ∀ Z, (ν.ex fun t => 2 ^ Fintype.card ι / 2 ^ dim (Z ⊔ spanOf (v ∘ t) univ)) ≤ (1 - a / 12) ^ dim Z := by
  obtain ⟨y, n, part, weights, tight, forest⟩ :=
    exists_vertex (isRank_dim v) (exists_weights (isRank_dim v) ha.le expands)
  obtain ⟨children, rooted⟩ := forest.exists_rooted
  obtain ⟨exchanges⟩ := (leadingForest weights tight rooted).exists_exchanges ha ha1
  obtain ⟨ν, independent, spread⟩ := exchanges.exists_random_transversal ha ha1
  -- Back from leading terms to the forms themselves.
  have bot : chain v part 0 = ⊥ := by simp [chain]
  have top : chain v part (n + 1) = ⊤ := by simp [chain]
  have mem (e : α) : v e ∈ chain v part (part e + 1) := by
    unfold chain; split_ifs; exacts [mem_spanOf v (by simp [Nat.lt_succ_iff]), trivial]
  have back (Z : Space E) (t : ι → α) := dim_leading_sup_le chain_mono bot top (fun i => mem (t i)) Z univ
  refine ⟨ν, fun t ht => ⟨(independent t ht).1, ?_⟩, fun Z => ?_⟩
  · exact (independent t ht).2.trans <|
      (dim_mono le_sup_right).trans ((back ⊥ t).trans_eq (congrArg dim (bot_sup_eq _)))
  rw [← dim_leading chain_mono bot top Z]
  exact (spread _).trans' <| ν.ex_mono fun t =>
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two (back Z t))

/-- **Lemma 9.3.** The element `e` is the equation `v e = value e` of the clause `clause e`. If any `j` clauses have
rank at least `(1 + a) j`, then some random solution lies in each affine subspace of codimension `d` with probability at
most `exp(-a d / 12)`. -/
theorem exists_spread_solution (value : α → 𝔽₂) (ha : 0 < a) (ha1 : a ≤ 1)
    (expands : ∀ R : Finset ι, (1 + a) * #R ≤ dim (spanOf v {e | clause e ∈ R})) :
    ∃ ν : Law (Point E), (∀ x ∈ ν.support, ∀ i, ∃ e, clause e = i ∧ x (v e) = value e) ∧
      ∀ Z guess, ν.pr (Agree Z guess) ≤ Real.exp (-(a / 12 * dim Z)) := by
  obtain ⟨selection, independent, spread⟩ := exists_selection ha ha1 expands
  have : Nonempty (Law (Point E)) := ⟨.pure 0⟩
  choose! solution solves uniform using fun t ht => exists_uniform_solution (independent t ht).2 (value ∘ t)
  refine ⟨selection.bind solution, fun x hx i => ?_, fun Z guess => ?_⟩
  · obtain ⟨t, ht, hx⟩ := Law.mem_support_bind.1 hx
    exact ⟨t i, (independent t ht).1 i, solves t ht x hx i⟩
  calc _ ≤ (1 - a / 12 : ℝ) ^ dim Z := (selection.ex_mono_support fun t ht => uniform t ht Z guess).trans (spread Z)
    _ ≤ Real.exp (-(a / 12)) ^ dim Z :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(a / 12))]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_neg, mul_comm]

end WellSpread

/-- **Well-spread extensions.** Clauses with rank to spare modulo `U` can be satisfied without changing the answers to
`U`, and so that each further independent answer is hard to guess. -/
theorem exists_spread_extension {V ι : Type} [DecidableEq V] [Finite V] (C : ι → LinearClause V) (R : Finset ι)
    (U : Space (Form V)) (x : Point (Form V)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (expands : ∀ R' ⊆ R, (1 + a) * #R' ≤ dimOver (R'.sup fun i => span (C i)) U) :
    ∃ ν : Law (Point (Form V)), (∀ y ∈ ν.support, Agree U x y ∧ ∀ i ∈ R, TrueAt y (C i)) ∧
      ∀ Q guess, ν.pr (Agree Q guess) ≤ Real.exp (-(a / 12 * dimOver Q U)) := by
  classical
  -- The points that agree with `x` on `U` are `x + z`, for the points `z` of the forms modulo `U`.
  obtain ⟨ν, solves, spread⟩ := WellSpread.exists_spread_solution (α := Σ i : R, (C i).toFinset) (clause := Sigma.fst)
    (v := fun e => U.mkQ (form e.2.1.1)) (fun e => bit e.2.1.2 - x (form e.2.1.1)) ha ha1 fun R' => by
      have := expands (R'.image Subtype.val) (image_subset_iff.2 fun i _ => i.2)
      rw [card_image_of_injective _ Subtype.val_injective, ← U.ker_mkQ, ← dim_map] at this
      refine this.trans (Nat.cast_le.2 (dim_mono (Submodule.map_le_iff_le_comap.2 (Finset.sup_le ?_))))
      refine forall_mem_image.2 fun i hi => span_le_iff.2 fun e he => ?_
      exact Submodule.subset_span ⟨⟨i, e, List.mem_toFinset.2 he⟩, by simpa using hi, rfl⟩
  refine ⟨ν.map fun z => x + z ∘ₗ U.mkQ, fun y hy => ?_, fun Q guess => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Law.mem_support_map.1 hy
    refine ⟨fun f hf => by simp [(Submodule.Quotient.mk_eq_zero U).2 hf], fun i hi => ?_⟩
    obtain ⟨⟨_, e, he⟩, rfl, holds⟩ := solves z hz ⟨i, hi⟩
    exact trueAt_iff.2 ⟨e, List.mem_toFinset.1 he, eq_sub_iff_add_eq'.1 holds⟩
  rw [Law.pr_map]
  by_cases possible : ∃ z : Point (Form V ⧸ U), Agree Q guess (x + z ∘ₗ U.mkQ)
  · obtain ⟨z₀, h₀⟩ := possible
    have := spread (Q.map U.mkQ) z₀
    rw [dim_map, U.ker_mkQ] at this
    refine this.trans' (ν.pr_mono fun z h => ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact add_left_cancel (h₀.symm.trans h hf)
  · exact (ν.pr_eq_zero (not_exists.1 possible)).trans_le (Real.exp_pos _).le

theorem span_toLinear {V : Type} [DecidableEq V] [Finite V] (C : Clause V) : span C.toLinear = formsOn C.vars := by
  refine le_antisymm (span_toLinear_le_iff.2 fun l hl => single_mem_formsOn (Clause.mem_vars.2 ⟨l.2, hl⟩)) ?_
  refine Submodule.span_le.2 (Set.forall_mem_image.2 fun v hv => ?_)
  obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
  simpa using span_toLinear_le_iff.1 le_rfl _ hb

/-- The same for ordinary clauses and sets of variables, by Lemma 9.2. The variables of `S` are deleted from the
clauses. -/
theorem exists_spread_extension_of_clauses {V ι : Type} [DecidableEq V] [Finite V] (C : ι → Clause V) (R : Finset ι)
    (S : Finset V) (x : Point (Form V)) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (expands : ∀ R' ⊆ R, (1 + a) * #R' ≤ dimOver (R'.sup fun i => span (C i).toLinear) (formsOn S)) :
    ∃ ν : Law (Point (Form V)), (∀ y ∈ ν.support, Agree (formsOn S) x y ∧ ∀ i ∈ R, TrueAt y (C i).toLinear) ∧
      ∀ T guess, ν.pr (Agree (formsOn T) guess) ≤ Real.exp (-(a / 3 * dimOver (formsOn T) (formsOn S))) := by
  classical
  have := Fintype.ofFinite V
  let shortened (i : R) : Clause V := (C i).filter (·.1 ∉ S)
  obtain ⟨ν, solves, spread⟩ := WellSpread.exists_spread_assignment shortened ha ha2 fun R' => by
    have := expands (R'.image Subtype.val) (image_subset_iff.2 fun i _ => i.2)
    rw [card_image_of_injective _ Subtype.val_injective] at this
    refine this.trans (Nat.cast_le.2 ((dimOver_mono (Y' := formsOn (R'.biUnion fun i => (C i).vars))
      (Finset.sup_le (forall_mem_image.2 fun i hi => ?_)) le_rfl).trans (dimOver_formsOn.trans_le (card_le_card ?_))))
    · exact span_toLinear (C i) ▸ formsOn_mono (subset_biUnion_of_mem (fun i : R => (C i).vars) hi)
    · intro v; simp only [mem_sdiff, mem_biUnion, Clause.mem_vars, shortened, List.mem_filter]; grind
  let point (z : V → Bool) : Point (Form V) := Fintype.linearCombination 𝔽₂ fun v => bit (S.piecewise (values x) z v)
  have value (z : V → Bool) : values (point z) = S.piecewise (values x) z :=
    funext fun v => bit_injective (by simp [bit_values, point])
  refine ⟨ν.map point, fun y hy => ?_, fun T guess => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Law.mem_support_map.1 hy
    refine ⟨agree_formsOn.2 fun v hv => by simp [value, hv], fun i hi => ?_⟩
    obtain ⟨l, hl, holds⟩ := solves z hz ⟨i, hi⟩
    obtain ⟨hl, outside⟩ := List.mem_filter.1 hl
    exact Clause.holds_toLinear.2 ⟨l, hl, by simpa [value, of_decide_eq_true outside] using holds⟩
  · rw [dimOver_formsOn]
    refine (spread (T \ S) (values guess)).trans' (ν.pr_mono fun z h v hv => ?_)
    simpa [value, (mem_sdiff.1 hv).2, eq_comm] using agree_formsOn.1 h v (mem_sdiff.1 hv).1

end DenseCNF
