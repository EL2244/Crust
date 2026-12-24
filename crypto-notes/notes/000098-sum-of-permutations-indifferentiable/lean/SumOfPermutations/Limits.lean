import SumOfPermutations.Statements
import SumOfPermutations.Constructions.Graphs
import Shared.Cryptography.Ideal.Indifferentiability
import Shared.LinearAlgebra.Estimates

/-!
# What no simulator can do

Both distinguishers make only construction queries, so the simulator never comes into play.
-/

noncomputable section
namespace SumOfPermutations
open Cryptography Finset

/-- A test that reads the function only on `S` and always passes in the real world must almost always pass in the ideal
world. -/
theorem Construction.Indifferentiable.one_sub_pr_le {X Y Q R : Type} [Finite X] [Finite Y] [Nonempty Y] {C : Construction X Y Q R}
    {S : Finset X} {qS : ℕ} {ε : ℝ} (h : C.Indifferentiable S.card qS ε) (test : (X → Y) → Prop)
    (reads : ∀ F F', (∀ x ∈ S, F x = F' x) → test F → test F') (passes : ∀ P ∈ C.primitive.support, test (C.function P)) :
    1 - (randomOracle X Y).pr test ≤ ε := by
  classical
  have reader (S : Finset X) : ∃ A : QueryAlg X Y (X → Y), A.AtMost S.card ∧ ∀ F, ∀ x ∈ S, A.run F x = F x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨.ret (Classical.arbitrary _), by simp⟩
    | insert x S new ih =>
      obtain ⟨A, few, agrees⟩ := ih
      rw [card_insert_of_notMem new]
      refine ⟨.ask x fun y => A.bind fun F => .ret (Function.update F x y), fun _ => few.bind (n := 0) (by simp),
        fun F x' hx' => ?_⟩
      obtain rfl | ne := eq_or_ne x' x
      · simp
      · simpa [ne] using agrees F x' ((mem_insert.1 hx').resolve_left ne)
  obtain ⟨A, few, agrees⟩ := reader S
  have same (F : X → Y) : (A.bind fun F => .ret (decide (test F))).run F = true ↔ test F := by
    simpa using ⟨reads _ _ (agrees F), reads _ _ fun x hx => (agrees F x hx).symm⟩
  have := Cryptography.Indifferentiable.queryIndist h (A.bind fun F => .ret (decide (test F))) (few.bind (n := 0) (by simp))
  simp only [QueryAlg.advantage, same, Law.pr_map, Law.pr_eq_one_iff.2 passes] at this
  exact (le_abs_self _).trans this

/-- Each permutation outputs every string once, so the sum of all the values is known in advance. -/
theorem not_all_queries : NotAllQueries := by
  intro n qS ε h
  rw [show 2 ^ n = (univ : Finset (Bits n)).card by simp] at h
  refine le_trans (le_of_eq ?_) (h.one_sub_pr_le (fun F => ∑ x, F x = (∑ y : Bits n, y) + ∑ y : Bits n, y)
    (fun F F' same => (sum_congr rfl same).symm.trans) fun _ real => ?_)
  · let total : (Bits n → Bits n) →+ Bits n := ⟨⟨fun F => ∑ x, F x, by simp⟩, fun _ _ => sum_add_distrib⟩
    have uniform := law_of_surjective total fun y => ⟨fun x => if x = 0 then y else 0, by simp [total]⟩
    exact congrArg _ ((pr_eq_of_unif uniform _).trans (by simp)).symm
  · obtain ⟨P, rfl⟩ := mem_support_law.1 real
    exact sum_add_distrib.trans (congrArg₂ _ (Equiv.sum_comp (P 0) id) (Equiv.sum_comp (P 1) id))

/-- A permutation never repeats an output, whereas one of `q` random values is zero with probability about `q / N`. -/
theorem extra_term_unavoidable : ExtraTermUnavoidable := by
  intro m q qS ε few h
  obtain ⟨S, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Bits m))) (n := q) (by simpa using few)
  refine le_trans ?_ (h.one_sub_pr_le (fun F => ∀ x ∈ S, ¬F x = 0) (fun F F' same test x hx => same x hx ▸ test x hx)
    fun _ real x _ zero => ?_)
  · have pos : (0 : ℝ) < 2 ^ m := by positivity
    have few : (S.card : ℝ) ≤ 2 ^ m := by exact_mod_cast few
    have card : (Fintype.card (ZMod 2 × Bits m) : ℝ) = 2 ^ (m + 1) := by simp [pow_succ']
    have := Real.one_sub_pow_le_one_sub_half (x := 1 / 2 ^ (m + 1)) (n := S.card) (by positivity)
      (by rw [mul_one_div, div_le_one (by positivity), pow_succ]; linarith)
    rw [randomOracle, unif_fun, Law.pr_pi_forall_mem _ S fun _ y => ¬y = 0, Law.pr_not, pr_unif_eq, prod_const, card]
    linarith [show S.card * (1 / 2 ^ (m + 1) : ℝ) / 2 = S.card / (2 * 2 ^ (m + 1)) by ring]
  · obtain ⟨P, rfl⟩ := mem_support_law.1 real
    have equal : P (0, x) = P (1, x) := add_right_cancel (zero.trans (ZModModule.add_self _).symm)
    exact zero_ne_one (congrArg Prod.fst (P.injective equal))

end SumOfPermutations
