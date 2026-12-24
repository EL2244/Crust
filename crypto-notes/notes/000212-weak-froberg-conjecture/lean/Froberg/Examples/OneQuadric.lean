import Froberg.Background.ModSquares
import Froberg.Examples.Functionals
/-!
# One quadric in twelve variables (Example 7.4)

Let f = x₁x₂ + x₃x₄ + ⋯ + x₁₁x₁₂ in R₁₂, and name a monomial by the variables that it omits. A monomial of degree
10 omits two. Unless these form one of the six pairs in f, the monomial is a multiple of f. The sum of any two
of the remaining six monomials is a multiple of f as well, so at most one dimension is left. In characteristic
two, the sum of their six coefficients vanishes on all multiples of f, so exactly one is left.
-/
noncomputable section
namespace Froberg.Examples
open Finset ModSquares

variable (F : Type*) [Field F]

/-- The variables in the i-th term of f. -/
def pair : Fin 6 → Finset (Fin 12)
  | 0 => {0, 1} | 1 => {2, 3} | 2 => {4, 5} | 3 => {6, 7} | 4 => {8, 9} | 5 => {10, 11}

/-- The quadric f. -/
def sumOfPairs : ModSquares F 12 := ∑ i, mono F (pair i)

/-- The product of all variables outside `U`. -/
def omitting (U : Finset (Fin 12)) : ModSquares F 12 := mono F Uᶜ

theorem card_pair : ∀ i, (pair i).card = 2 := by decide +kernel

open MvPolynomial in
theorem mk_eq_sumOfPairs :
    ModSquares.mk F 12 (X 0 * X 1 + X 2 * X 3 + X 4 * X 5 + X 6 * X 7 + X 8 * X 9 + X 10 * X 11) = sumOfPairs F := by
  simp [sumOfPairs, Fin.sum_univ_six, pair, mono, var]

theorem sumOfPairs_mem : sumOfPairs F ∈ forms F 12 2 := sum_mem fun i _ => card_pair i ▸ mono_mem (pair i)

/-- Multiplication by f fills in an omitted pair, in all possible ways. -/
theorem sumOfPairs_mul (U : Finset (Fin 12)) :
    sumOfPairs F * omitting F U = ∑ i with pair i ⊆ U, omitting F (U \ pair i) := by
  rw [sumOfPairs, sum_mul, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [omitting, mono]
  split_ifs with h
  · rw [← prod_union (disjoint_left.2 fun j hj => by simpa using h hj)]
    exact prod_congr (by ext j; simp; tauto) fun _ _ => rfl
  · obtain ⟨j, inside, outside⟩ := not_subset.1 h
    rw [← mul_prod_erase _ _ inside, ← mul_prod_erase _ _ (mem_compl.2 outside), mul_mul_mul_comm, var_mul_self,
      zero_mul]

/-- There are three kinds of sets {a, b}, as the kernel checks case by case. One is the first pair. If {a, b} is not
a pair, then its union with a suitable pair contains no other pair. If it is a later pair, then its union with the
first pair contains just these two. -/
theorem exists_pair_to_join : ∀ a b : Fin 12, a ≠ b → {a, b} = pair 0 ∨
    (∃ i, ({l | pair l ⊆ {a, b} ∪ pair i} : Finset (Fin 6)) = {i} ∧ ({a, b} ∪ pair i) \ pair i = {a, b}) ∨
    ∃ i ≠ 0, ({l | pair l ⊆ {a, b} ∪ pair 0} : Finset (Fin 6)) = {i, 0} ∧
      ({a, b} ∪ pair 0) \ pair i = pair 0 ∧ ({a, b} ∪ pair 0) \ pair 0 = {a, b} := by
  decide +kernel

/-- Modulo f, the monomial that omits the first pair spans degree 10. -/
theorem one_quadric_le : PowerSeries.coeff 10 (hilbertSeries (forms F 12) ![sumOfPairs F]) ≤ 1 := by
  rw [hilbertSeries, PowerSeries.coeff_mk, ← Nat.cast_one, Nat.cast_le]
  set I := Ideal.span (Set.range ![sumOfPairs F])
  let L := Submodule.span F {omitting F (pair 0)}
  have first : omitting F (pair 0) ∈ L ⊔ I.restrictScalars F :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have multiple (U) : ∑ i with pair i ⊆ U, omitting F (U \ pair i) ∈ L ⊔ I.restrictScalars F := by
    rw [← sumOfPairs_mul]
    exact Submodule.mem_sup_right (I.mul_mem_right _ (Ideal.subset_span ⟨0, rfl⟩))
  refine (dimModulo_le_of_le_sup (U := L) (forms_le fun T hT => ?_)).trans_eq
    (finrank_span_singleton (linearIndependent_mono.ne_zero _))
  obtain ⟨a, b, ne, omitted⟩ := card_eq_two.1 (show Tᶜ.card = 2 by rw [card_compl, hT, Fintype.card_fin])
  rw [show mono F T = omitting F {a, b} by rw [← omitted, omitting, compl_compl]]
  obtain h | ⟨i, only, rest⟩ | ⟨i, ne, only, rest, rest'⟩ := exists_pair_to_join a b ne
  · rwa [h]
  · have := multiple ({a, b} ∪ pair i)
    rwa [only, sum_singleton, rest] at this
  · have := multiple ({a, b} ∪ pair 0)
    rwa [only, sum_pair ne, rest, rest', Submodule.add_mem_iff_right _ first] at this

/-- In characteristic two, that monomial is not a multiple of f. -/
theorem one_quadric_ge [CharP F 2] : 1 ≤ PowerSeries.coeff 10 (hilbertSeries (forms F 12) ![sumOfPairs F]) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ModSquares F 12 →ₗ[F] F, ∀ U, φ (omitting F U) = ∑ l, if U = pair l then 1 else 0 := by
    choose c hc using fun l => exists_coeff (F := F) (pair l)ᶜ
    exact ⟨∑ l, c l, fun U => by simp only [omitting, LinearMap.sum_apply, hc, compl_inj_iff]⟩
  -- On a multiple of f, the functional counts the ways of splitting U into a first and a second pair.
  have kills (U) : φ (sumOfPairs F * omitting F U) = 0 := by
    have swap (i l) (h : pair i ⊆ U ∧ U \ pair i = pair l) : pair l ⊆ U ∧ U \ pair l = pair i :=
      h.2 ▸ ⟨sdiff_subset, Finset.sdiff_sdiff_eq_self h.1⟩
    calc _ = ∑ p : Fin 6 × Fin 6, if pair p.1 ⊆ U ∧ U \ pair p.1 = pair p.2 then (1 : F) else 0 := by
          rw [sumOfPairs_mul, map_sum, sum_filter, Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => ?_
          by_cases h : pair i ⊆ U <;> simp only [h, hφ, true_and, false_and, ite_true, ite_false, sum_const_zero]
      _ = 0 := by
          refine sum_ninvolution Prod.swap (fun (i, l) => ?_) (fun (i, l) h same => h (ite_eq_right fun split => ?_))
            (fun _ => mem_univ _) Prod.swap_swap
          · exact (congrArg _ (if_congr ⟨swap l i, swap i l⟩ rfl rfl)).trans (CharTwo.add_self_eq_zero _)
          · obtain rfl : l = i := congrArg Prod.fst same
            obtain ⟨j, hj⟩ := card_pos.1 (card_pair l ▸ two_pos : 0 < (pair l).card)
            exact (mem_sdiff.1 (split.2.ge hj)).2 hj
  refine one_le_coeff_hilbertSeries (d := 2) (c := 8) (p := omitting F (pair 0))
    (Fin.forall_fin_one.2 (sumOfPairs_mem F)) φ (Fin.forall_fin_one.2 fun a ha => ?_) ?_ ?_
  · exact forms_le (E := LinearMap.ker (φ ∘ₗ .mulLeft F (sumOfPairs F)))
      (fun T _ => by simpa [omitting] using kills Tᶜ) ha
  · simpa [omitting, card_compl, card_pair] using mono_mem (F := F) (pair 0)ᶜ
  · simp [hφ, show ∀ l, pair 0 = pair l ↔ l = 0 by decide +kernel]

end Froberg.Examples
