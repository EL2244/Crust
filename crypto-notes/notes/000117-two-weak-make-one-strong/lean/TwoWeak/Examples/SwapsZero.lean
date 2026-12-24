import TwoWeak.Examples.Attacks
import TwoWeak.Statements.Adaptive
import Shared.Probability.Birthday
import Shared.Quantum.Queries.Search

/-! # One factor is not enough (Section 5.1)

A uniform permutation that swaps `0` with another point arises from a uniform `π` by exchanging its values at `π 0` and `π⁻¹ 0`.
Each of these inputs is uniform, so queries that are fixed in advance have little weight on them. -/

noncomputable section
namespace TwoWeak.Examples
open Equiv Finset Matrix Shared.Quantum
variable {n : ℕ}

/-! ## Planting the flaw -/

abbrev SwapsZero (π : Perm (Block n)) : Prop := π 0 ≠ 0 ∧ π (π 0) = 0

/-- Exchange the values at `π 0` and `π⁻¹ 0`. -/
def plant (π : Perm (Block n)) : Perm (Block n) := π * swap (π 0) (π.symm 0)

/-- Exchanging the values at `π 0` and at a fixed `z ≠ 0` permutes the permutations that move `0`. -/
theorem ex_exchange {z : Block n} (nonzero : z ≠ 0) (f : Perm (Block n) → ℝ) :
    ((unif _).ex fun π : Perm (Block n) => if π 0 ≠ 0 then f (π * swap (π 0) z) else 0) =
      (unif _).ex fun π : Perm (Block n) => if π 0 ≠ 0 then f π else 0 := by
  let exchange (π : Perm (Block n)) := if π 0 = 0 then π else π * swap (π 0) z
  have keeps {π : Perm (Block n)} (moves : π 0 ≠ 0) : swap (π 0) z 0 = 0 := swap_apply_of_ne_of_ne moves.symm nonzero.symm
  have involution : Function.Involutive exchange := fun π => by
    by_cases fixes : π 0 = 0 <;> simp [exchange, fixes, keeps]
  refine Eq.trans (Law.ex_congr _ fun π => ?_) (ex_unif_comp (law_bijective involution.bijective) _)
  by_cases fixes : π 0 = 0 <;> simp [exchange, fixes, keeps]

/-- Each flawed permutation arises from `N - 1` permutations, one for each nonzero value of `π⁻¹ 0`. -/
theorem ex_plant (f : Perm (Block n) → ℝ) : ((unif _).ex fun π : Perm (Block n) => if π 0 ≠ 0 then f (plant π) else 0) =
    (2 ^ n - 1) * (unif _).ex fun π => if SwapsZero π then f π else 0 := by
  let g (π : Perm (Block n)) := if π (π 0) = 0 then f π else 0
  calc _ = ∑ z ∈ univ.erase 0, (unif _).ex fun π : Perm (Block n) => if π 0 ≠ 0 then g (π * swap (π 0) z) else 0 := by
        rw [← Law.ex_sum]
        refine Law.ex_congr _ fun π => ?_
        by_cases fixes : π 0 = 0
        · simp [fixes]
        have each (z) (hz : z ∈ univ.erase 0) : g (π * swap (π 0) z) = if z = π.symm 0 then f (π * swap (π 0) z) else 0 := by
          simp [g, swap_apply_of_ne_of_ne (Ne.symm fixes) (ne_of_mem_erase hz).symm, eq_symm_apply]
        have moved : π.symm 0 ∈ univ.erase 0 := by simpa [symm_apply_eq] using Ne.symm fixes
        simp only [ite_eq_left fixes, sum_congr rfl each, sum_ite_eq', ite_eq_left moved, plant]
    _ = _ := by
        rw [sum_congr rfl fun z hz => ex_exchange (ne_of_mem_erase hz) g, sum_erase_eq_sub (mem_univ _), sum_const, card_univ,
          nsmul_eq_mul, card_block, ← sub_one_mul]
        simp only [g, ite_and]

theorem pr_apply_eq (x y : Block n) : ((unif (Perm (Block n))).pr fun π => π x = y) = 1 / 2 ^ n := by
  rw [pr_eq_of_unif (law_perm_apply x), card_block]

section
variable (pos : 1 ≤ n)
include pos

theorem pr_swapsZero : (unif (Perm (Block n))).pr SwapsZero = 1 / 2 ^ n := by
  have many : (0 : ℝ) < 2 ^ n - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two (by omega))
  have count := ex_plant (n := n) fun _ => 1
  rw [← Law.pr_eq, ← Law.pr_eq, Law.pr_not, pr_apply_eq] at count
  exact mul_left_cancel₀ many.ne' (count.symm.trans (by field_simp))

/-- Planting fails only if `π` fixes `0`. -/
theorem close_plant : Close (1 / 2 ^ n) (law plant) (swapsZero n) := by
  have many : (0 : ℝ) < 2 ^ n - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two (by omega))
  have moves : ((unif (Perm (Block n))).pr fun π => π 0 ≠ 0) = (2 ^ n - 1) * (unif (Perm (Block n))).pr SwapsZero := by
    simpa only [← Law.pr_eq] using ex_plant (n := n) fun _ => 1
  have possible : 0 < (unif (Perm (Block n))).pr SwapsZero := by rw [pr_swapsZero pos]; positivity
  have planted : ((unif (Perm (Block n))).cond fun π => π 0 ≠ 0).map plant = swapsZero n := Law.ext' fun f => by
    rw [Law.ex_map, Law.ex_cond (moves ▸ mul_pos many possible), ex_plant, moves, mul_div_mul_left _ _ many.ne']
    exact (Law.ex_cond possible f).symm
  simpa only [planted, not_not, pr_apply_eq, unif_map] using (close_cond (unif (Perm (Block n))) fun π => π 0 ≠ 0).map plant

/-! ## Non-adaptive queries miss it, and adaptive ones do not -/

variable {X : Type} [Fintype X] [DecidableEq X] {O : Perm (Block n) → Op X} (unitary : ∀ π, IsUnitary (O π))
include unitary

/-- The bound holds for any kind of query in which a basis state `q` reads the permutation at one point, `input q`. -/
theorem swapsZero_secure (input : X → Block n)
    (reads : ∀ {π σ : Perm (Block n)} {B : Block n → Prop}, (∀ x, ¬B x → π x = σ x) → AgreeOff (O π) (O σ) fun q => B (input q))
    (Q : ℕ) : SecureNonAdaptively O Q (5 * √(Q / 2 ^ n)) (swapsZero n) := fun D once => by
  obtain rfl | queries := Nat.eq_zero_or_pos Q
  · have idle (π) : parallel 0 (O π) = parallel 0 (O 1) := by ext; simp [parallel, tensorPi_apply]
    simp [advantage, idle]
  let p (π : Perm (Block n)) := D.acceptance (parallel Q (O π))
  let hits (π : Perm (Block n)) (q : Fin Q → X) := ∃ j, π 0 = input (q j) ∨ π (input (q j)) = 0
  have agree (π) : AgreeOff (parallel Q (O π)) (parallel Q (O (plant π))) (hits π) :=
    (reads (B := fun x => π 0 = x ∨ π x = 0) fun x elsewhere => by
      rw [plant, Perm.mul_apply, swap_apply_of_ne_of_ne (by tauto) (by rw [Ne, eq_symm_apply]; tauto)]).parallel Q
  have rarely (q) : (unif (Perm (Block n))).pr (hits · q) ≤ Q * (1 / 2 ^ n + 1 / 2 ^ n) := by
    simpa only [Fintype.card_fin] using Law.pr_exists_le_card_mul_const _ fun j =>
      (Law.pr_or_le _ _ _).trans (add_le_add (pr_apply_eq 0 (input (q j))).le (pr_apply_eq (input (q j)) 0).le)
  have inAdvance (π) : D.queryWeight (parallel Q (O π)) (hits π) ≤ outcomeProb D.start fun z => hits π z.1 := by
    obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 once <;> simp [QueryAlgorithm.queryWeight, h, outcomeProb_nonneg]
  have weight := (Law.ex_mono (unif _) inAdvance).trans (D.start_isState.ex_outcomeProb_le _ fun z => rarely z.1)
  have unnoticed : |(law plant).ex p - (unif _).ex p| ≤ 2 * (2 * √(Q / 2 ^ n)) := by
    rw [abs_sub_comm]
    refine (abs_ex_prob_sub_le (unif _) (fun _ => D) (fun _ => once) (fun π => (unitary π).parallel Q)
      (fun π => (unitary _).parallel Q) agree fun _ => (· = true)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have nonneg : (0 : ℝ) ≤ Q / 2 ^ n := by positivity
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt nonneg, Nat.cast_one, one_mul]
    rw [mul_add, mul_one_div] at weight
    exact ⟨by positivity, by linarith⟩
  have planted : |(swapsZero n).ex p - (law plant).ex p| ≤ √(Q / 2 ^ n) :=
    calc _ ≤ 1 / 2 ^ n :=
          (close_plant pos).symm.abs_ex_sub_le (fun _ => D.prob_nonneg _ _) fun π => D.prob_le_one ((unitary π).parallel Q) _
      _ ≤ √(1 / 2 ^ n) := Real.le_sqrt_self_iff.2 (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
      _ ≤ _ := by gcongr; exact_mod_cast queries
  exact (abs_sub_le _ ((law plant).ex p) _).trans (by linarith)

/-- Feeding the answer back in detects the flaw. -/
theorem swapsZero_distinguishable (read : ∀ x, HasQueryAlgorithm O (fun π => .pure (π x)) 1) :
    Distinguishable O 2 (1 - 2 / 2 ^ n) (swapsZero n) := by
  have attack : HasQueryAlgorithm O (fun π => .pure (π 0, π (π 0))) 2 := (read 0).bind unitary fun y => (read y).map (y, ·)
  have possible : 0 < (unif (Perm (Block n))).pr SwapsZero := by rw [pr_swapsZero pos]; positivity
  refine distinguishable_of_attack attack (fun y => y.1 ≠ 0 ∧ y.2 = 0) (fun π member => ?_) ?_
  · rw [Law.pr_pure, ite_eq_left ((Law.mem_support_cond possible).1 member).2]
  · simp only [Law.pr_pure, ← Law.pr_eq]
    exact (pr_swapsZero pos).trans_le (by gcongr; norm_num)

end

/-- A query in place can be used as a classical query. -/
theorem read_inPlace (x : Block n) : HasQueryAlgorithm inPlaceOracle (fun π : Perm (Block n) => .pure (π x)) 1 := by
  classical
  obtain ⟨A, one, prob⟩ := (QueryImplements.oracle inPlaceOracle).exists_algorithm (isState_ket x) id
  exact ⟨A, one.le, fun π E => by rw [prob, inPlaceOracle, basisMap_mulVec_ket, outcomeProb_ket, Law.pr_pure]; rfl⟩

end Examples

open Examples Shared.Quantum in
/-- **Section 5.1,** with the constant `5`. -/
theorem one_factor_is_not_enough : OneFactorIsNotEnough := ⟨5, fun _ Q pos =>
  ⟨swapsZero_secure pos isUnitary_inPlaceOracle id agreeOff_inPlaceOracle Q,
    swapsZero_secure pos (fun _ => isUnitary_standardOracle _) Prod.fst agreeOff_standardOracle Q,
    swapsZero_distinguishable pos isUnitary_inPlaceOracle read_inPlace,
    swapsZero_distinguishable pos (fun _ => isUnitary_standardOracle _) (HasQueryAlgorithm.read _)⟩⟩

end TwoWeak
