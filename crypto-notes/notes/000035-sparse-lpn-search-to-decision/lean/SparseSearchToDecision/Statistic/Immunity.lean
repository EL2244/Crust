import SparseSearchToDecision.Covers.Basic

/-!
# Labels are correlated only through covers (Lemma 7.3)

This is the only place where the reduction uses correlation immunity. Each factor `P(x_a) - p` is a combination of
characters of degree at least `t`. So each term of a product of such factors marks at least `t` entries of every tuple.
If a term marks some position an odd number of times, then flipping the key there changes its sign, and its mean is
zero.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {ι : Type} {n k t : ℕ} {P : Predicate k} {A : ι → Tuple n k} {J : Finset ι} {V : Finset (Fin n)}
  {g : Str n → ℝ}

/-- A product of sums is orthogonal to `g` if every term of its expansion is. -/
private theorem orthogonal_of_terms {κ : Type} [Fintype κ] [Inhabited κ] (f : ι → κ → Str n → ℝ)
    (terms : ∀ choice : ι → κ, ((unif (Str n)).ex fun x => g x * ∏ i ∈ J, f i (choice i) x) = 0) :
    ((unif (Str n)).ex fun x => g x * ∏ i ∈ J, ∑ c, f i c x) = 0 := by
  classical
  simp only [Finset.prod_sum, mul_sum, Law.ex_sum]
  refine sum_eq_zero fun choice _ => ?_
  refine (Law.ex_congr _ fun x => ?_).trans (terms fun i => if hi : i ∈ J then choice i hi else default)
  rw [← prod_attach J]
  exact congrArg _ (prod_congr rfl fun i _ => by rw [dite_eq_left i.2])

private theorem low_coeff_eq_zero (immune : CorrelationImmune (t - 1) P) {I : Finset (Fin k)} (low : #I < t) :
    Cube.coeff (excess P) I = 0 := by
  unfold excess
  rw [Cube.coeff_sub, Cube.coeff_const]
  obtain rfl | nonempty := I.eq_empty_or_nonempty
  · rw [Cube.coeff_empty, ite_eq_left rfl, nullLabel, Law.pr_bind, sub_self]
  · rw [immune I nonempty (by omega), ite_eq_right nonempty.ne_empty, sub_self]

/-- A term that marks `v` an odd number of times is orthogonal to every function that ignores the bit at `v`. -/
private theorem term_orthogonal (few_bits : DependsOn g V) {marked : ι → Finset (Fin k)} {v : Fin n}
    (outside : v ∉ V) (odd : Odd (timesMarked A J marked v)) :
    ((unif (Str n)).ex fun x => g x * ∏ i ∈ J, Cube.chi (marked i) (x ∘ A i)) = 0 := by
  have by_position (x : Str n) :
      ∏ i ∈ J, Cube.chi (marked i) (x ∘ A i) = bitSign (∑ u, (timesMarked A J marked u : F2) * x u) := by
    rw [← sum_marked]
    simp only [bitSign_sum, Cube.chi, comp_apply]
  let flip : Str n := Pi.single v 1
  have unchanged (x : Str n) : g (x + flip) = g x :=
    few_bits fun u hu => by simp [flip, ne_of_mem_of_not_mem hu outside]
  have changed (x : Str n) : ∑ u, (timesMarked A J marked u : F2) * (x + flip) u =
      ∑ u, (timesMarked A J marked u : F2) * x u + 1 := by
    simp [flip, mul_add, sum_add_distrib, Pi.single_apply, ZMod.natCast_eq_one_iff_odd.2 odd]
  have symmetry :=
    ex_unif_comp (law_add_right flip) fun x => g x * bitSign (∑ u, (timesMarked A J marked u : F2) * x u)
  simp only [unchanged, changed, bitSign_add, bitSign_one, mul_neg, mul_one, Law.ex_neg] at symmetry
  simp only [by_position]
  linarith

private theorem product_orthogonal (immune : CorrelationImmune (t - 1) P) (few_bits : DependsOn g V)
    (odd : ∀ marked : ι → Finset (Fin k), (∀ i ∈ J, t ≤ #(marked i)) → ∃ v ∉ V, Odd (timesMarked A J marked v)) :
    ((unif (Str n)).ex fun x => g x * ∏ i ∈ J, excess P (x ∘ A i)) = 0 := by
  have term (marked : ι → Finset (Fin k)) : ((unif (Str n)).ex fun x =>
      g x * ∏ i ∈ J, (Cube.coeff (excess P) (marked i) * Cube.chi (marked i) (x ∘ A i))) = 0 := by
    simp only [prod_mul_distrib, mul_left_comm (g _), Law.ex_const_mul]
    by_cases low : ∃ i ∈ J, #(marked i) < t
    · obtain ⟨i, hi, low⟩ := low
      rw [prod_eq_zero hi (low_coeff_eq_zero immune low), zero_mul]
    · obtain ⟨v, outside, odd⟩ := odd marked (by simpa using low)
      rw [term_orthogonal few_bits outside odd, mul_zero]
  simpa only [Cube.sum_coeff_mul_chi] using
    orthogonal_of_terms (fun i I x => Cube.coeff (excess P) I * Cube.chi I (x ∘ A i)) term

/-- **Lemma 7.3(a).** The labels of a nonempty family of tuples are uncorrelated, unless the family is a cover. -/
theorem CorrelationImmune.ex_prod_eq_zero (immune : CorrelationImmune (t - 1) P) (nonempty : J.Nonempty)
    (no_cover : ¬IsCover t A J) : ((unif (Str n)).ex fun x => ∏ i ∈ J, excess P (x ∘ A i)) = 0 := by
  have odd (marked : ι → Finset (Fin k)) (enough : ∀ i ∈ J, t ≤ #(marked i)) :
      ∃ v ∉ (∅ : Finset (Fin n)), Odd (timesMarked A J marked v) := by
    by_contra all_even
    exact no_cover ⟨nonempty, marked, enough, fun v => Nat.not_odd_iff_even.1 fun h => all_even ⟨v, notMem_empty v, h⟩⟩
  simpa only [one_mul] using product_orthogonal (g := fun _ => 1) immune (fun _ _ _ => rfl) odd

/-- **Lemma 7.3(b).** They are uncorrelated with the bits of the key in `V`, unless the family is `V`-closed. -/
theorem CorrelationImmune.ex_mul_prod_eq_zero (immune : CorrelationImmune (t - 1) P) (few_bits : DependsOn g V)
    (not_closed : ¬ClosedOver t V A J) : ((unif (Str n)).ex fun x => g x * ∏ i ∈ J, excess P (x ∘ A i)) = 0 := by
  refine product_orthogonal immune few_bits fun marked enough => ?_
  by_contra all_even
  exact not_closed ⟨marked, enough, fun v outside once => all_even ⟨v, outside, once ▸ odd_one⟩⟩

end SparseSearchToDecision
