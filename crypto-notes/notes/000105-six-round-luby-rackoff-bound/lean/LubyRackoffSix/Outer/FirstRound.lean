import LubyRackoffSix.Middle.Quantities

/-!
# Collisions after the first round (Lemmas 7.1 and 7.2)

A random round takes distinct blocks `(u i, a i)` to the words `l i = u i · f (a i)`. Whatever the blocks are, these words repeat
no more often than independent uniform ones: two queries with the same `a` never collide, and different words `a` use independent
values of `f`. The same holds for a last round that is run backward.
-/

noncomputable section
namespace LubyRackoffSix
open Finset

variable {G H ι V : Type} [Group G] [Fintype G] [Fintype H] {u : ι → G} {a : ι → H} {N : ℝ} {i i' j j' : ι}

/-! ## A few prescribed collisions -/

/-- An equation on a fresh value of the round function holds with probability `1 / |G|`, independently of the other values. -/
private theorem pr_fresh_and (ne : a i ≠ a j) (c : G) {E : (ι → G) → Prop} (fresh : DependsOn E {k | a k ≠ a j}) :
    ((nextWords u a).pr fun l => E l ∧ l j = c * l i) = (nextWords u a).pr E / Fintype.card G := by
  classical
  rw [nextWords, pr_law, pr_law, unif_fun, Law.pr_pi_update _ (a j), ← ex_ind, ← Law.ex_div_const]
  refine Law.ex_congr _ fun f => ?_
  have same x : E (fun k => u k * Function.update f (a j) x (a k)) = E fun k => u k * f (a k) :=
    fresh fun k hk => by rw [Function.update_of_ne hk]
  simp only [same, Function.update_self, Function.update_of_ne ne, ← eq_inv_mul_iff_mul_eq]
  rw [pr_const_and, pr_unif_eq, mul_one_div]

/-- **Lemma 7.2(a).** For different words `a`, the quotient of the two new words is uniform. -/
theorem pr_nextWords_eq_mul (ne : a i ≠ a j) (c : G) :
    ((nextWords u a).pr fun l => l j = c * l i) = 1 / Fintype.card G := by
  simpa using pr_fresh_and (u := u) ne c (E := fun _ => True) fun _ _ _ => rfl

/-- One more collision costs a factor `N`, if it is possible at all. -/
private theorem pr_and_collide_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) (ne : i ≠ j)
    {E : (ι → G) → Prop} (fresh : a i ≠ a j → DependsOn E {k | a k ≠ a j}) :
    ((nextWords u a).pr fun l => E l ∧ l i = l j) ≤ (nextWords u a).pr E / N := by
  by_cases same : a i = a j
  · exact (Law.pr_eq_zero_iff.2 fun l hl e => ne ((h.next hl).eq same e.2)).trans_le (div_nonneg (Law.pr_nonneg _ _) pos.le)
  · refine ((Law.pr_congr _ fun l => ?_).trans (pr_fresh_and same 1 (fresh same))).trans_le
      (div_le_div_of_nonneg_left (Law.pr_nonneg _ _) pos large)
    rw [one_mul, eq_comm]

theorem pr_collide_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) (ne : i ≠ j) :
    ((nextWords u a).pr fun l => l i = l j) ≤ 1 / N := by
  simpa using pr_and_collide_le h pos large ne (E := fun _ => True) fun _ _ _ _ => rfl

/-- **Lemma 7.2(b).** Two collisions on different pairs of words `a` cost a factor `N` each. -/
theorem pr_two_collisions_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) (hi : i ≠ i') (hj : j ≠ j')
    (differ : s(a i, a i') ≠ s(a j, a j')) :
    ((nextWords u a).pr fun l => l i = l i' ∧ l j = l j') ≤ 1 / N ^ 2 := by
  have ignores {x} (new : a i ≠ x ∧ a i' ≠ x) : DependsOn (fun l : ι → G => l i = l i') {k | a k ≠ x} :=
    fun l l' e => by simp only [e i new.1, e i' new.2]
  rw [sq, ← div_div]
  refine le_trans ?_ (div_le_div_of_nonneg_right (pr_collide_le h pos large hi) pos.le)
  by_cases new : a i ≠ a j' ∧ a i' ≠ a j'
  · exact pr_and_collide_le h pos large hj fun _ => ignores new
  · simp only [eq_comm (a := (_ : ι → G) j)]
    exact pr_and_collide_le h pos large hj.symm fun _ => ignores (by grind [Sym2.eq_iff])

/-- The probability that `k` given queries all collide with another one is at most `1 / Nᵏ`. -/
private theorem pr_all_collide_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) {S : Finset ι} (hi : i ∉ S) :
    ((nextWords u a).pr fun l => ∀ j ∈ S, l i = l j) ≤ 1 / N ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [mem_insert, not_or] at hi
    by_cases old : ∃ k ∈ S, a k = a j
    · obtain ⟨k, hk, same⟩ := old
      refine (Law.pr_eq_zero_iff.2 fun l hl e => hj ?_).trans_le (by positivity)
      rwa [← (h.next hl).eq same ((e k (mem_insert_of_mem hk)).symm.trans (e j (mem_insert_self j S)))]
    · rw [card_insert_of_notMem hj, pow_succ, ← div_div]
      refine le_trans ?_ (div_le_div_of_nonneg_right (ih hi.2) pos.le)
      refine (Law.pr_congr _ fun l => by rw [forall_mem_insert, and_comm]).trans_le
        (pr_and_collide_le h pos large hi.1 fun ne l l' e => propext <| forall₂_congr fun k hk => ?_)
      rw [e i ne, e k fun same => old ⟨k, hk, same⟩]

/-! ## Numbers of collisions -/

variable [Fintype ι]

/-- On average at most `1 + ρ` queries stand in a prescribed quotient to a given one: one with the same `a`, and the others by
chance. -/
theorem sum_pr_eq_mul_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) (i : ι) (c : G) :
    (∑ j, (nextWords u a).pr fun l => l j = c * l i) ≤ 1 + Fintype.card ι / N := by
  have each j : ((nextWords u a).pr fun l => l j = c * l i) ≤ 𝟙[a j = a i ∧ u j = c * u i] + 1 / N := by
    by_cases same : a i = a j
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      simp [nextWords, ← ex_ind, same, ← mul_assoc]
    · exact le_add_of_nonneg_of_le (ind_nonneg _) ((pr_nextWords_eq_mul same c).trans_le (one_div_le_one_div_of_le pos large))
  refine (sum_le_sum fun j _ => each j).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one_div]
  exact add_le_add (sum_ind_le_one fun j k hj hk => h.eq (hj.2.trans hk.2.symm) (hj.1.trans hk.1.symm)) le_rfl

/-- Equal blocks stay equal, and on average at most `q² / N` other pairs collide. -/
theorem ex_agreements_le_add (pos : 0 < N) (large : N ≤ Fintype.card G) :
    ((nextWords u a).ex fun l => agreements l) ≤ (agreements fun i => (a i, u i)) + Fintype.card ι ^ 2 / N := by
  have each i j : ((nextWords u a).pr fun l => i ≠ j ∧ l i = l j) ≤ 𝟙[i ≠ j ∧ (a i, u i) = (a j, u j)] + 1 / N := by
    by_cases same : a i = a j
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      simp [nextWords, ← ex_ind, same]
    · exact le_add_of_nonneg_of_le (ind_nonneg _) <| (Law.pr_mono _ fun l e => by rw [one_mul, e.2]).trans
        ((pr_nextWords_eq_mul same 1).trans_le (one_div_le_one_div_of_le pos large))
  simp only [agreements_eq_sum, Law.ex_sum, ex_ind]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => each i j).trans_eq ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **Lemma 7.2(c)** for `S₁`, the number of non-trivial collisions. -/
theorem ex_agreements_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) :
    ((nextWords u a).ex fun l => agreements l) ≤ Fintype.card ι ^ 2 / N := by
  have none i j : 𝟙[i ≠ j ∧ (a i, u i) = (a j, u j)] = 0 :=
    ind_neg fun e => e.1 (h.symm e.2)
  refine (ex_agreements_le_add pos large).trans_eq ?_
  simp only [agreements_eq_sum, none, sum_const_zero, zero_add]

/-- It is rare for two queries that agree in `r` to agree in `l` as well. -/
theorem pr_not_distinct_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) (r : ι → V) :
    ((nextWords u a).pr fun l => ¬Distinct l r) ≤ agreements r / (2 * N) := by
  classical
  let both (l : ι → G) (p : ι × ι) : Prop := (p.1 ≠ p.2 ∧ r p.1 = r p.2) ∧ l p.1 = l p.2
  -- Such a pair is counted in both orders.
  have twice l (bad : ¬Distinct l r) : 2 ≤ ∑ p, 𝟙[both l p] := by
    obtain ⟨i, j, same, ne⟩ := Function.not_injective_iff.1 bad
    obtain ⟨hl, hr⟩ := Prod.mk.inj same
    rw [sum_ind_eq_card]
    have two : 1 < (univ.filter (both l)).card := one_lt_card.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, ⟨ne, hr⟩, hl⟩,
      (j, i), mem_filter.2 ⟨mem_univ _, ⟨Ne.symm ne, hr.symm⟩, hl.symm⟩, fun e => ne (congrArg Prod.fst e)⟩
    exact_mod_cast two
  refine ((Law.pr_mono _ twice).trans (Law.pr_ge_le _ (fun _ => sum_ind_nonneg _) two_pos)).trans ?_
  rw [mul_comm, ← div_div, ← mul_one_div _ N]
  refine div_le_div_of_nonneg_right ?_ two_pos.le
  simp only [both, Law.ex_sum, ex_ind, pr_const_and, agreements_eq_sum, Fintype.sum_prod_type, sum_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => ind_mul_le_ind_mul fun e => pr_collide_le h pos large e.1

/-! ## The sizes of the classes -/

open Classical in
/-- The number of other queries in the class of `i`. -/
private def companions (l : ι → V) (i : ι) : ℕ := ((univ.erase i).filter fun j => l i = l j).card

private theorem classSize_eq_companions (l : ι → V) (i : ι) : classSize l i = 1 + companions l i := by
  classical
  rw [classSize, ← add_sum_erase _ _ (mem_univ i), ind_pos rfl, companions]
  simp only [ind_eq_ite, sum_boole]

/-- **Lemma 7.1.** The factorial moments of the number of companions are at most those of a Poisson variable with mean `ρ`. -/
private theorem ex_companions_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) (i : ι) (k : ℕ) :
    ((nextWords u a).ex fun l => (companions l i).descFactorial k) ≤ (Fintype.card ι / N) ^ k := by
  classical
  have subsets (l : ι → G) :
      (companions l i).choose k = (((univ.erase i).powersetCard k).filter fun S => ∀ j ∈ S, l i = l j).card := by
    rw [companions, ← card_powersetCard]
    congr 1
    ext S
    simp only [mem_filter, mem_powersetCard, subset_iff]
    grind
  simp only [Nat.descFactorial_eq_factorial_mul_choose, subsets, Nat.cast_mul, Law.ex_const_mul, Law.ex_card_filter]
  calc _ ≤ (k.factorial : ℝ) * ∑ _S ∈ (univ.erase i).powersetCard k, 1 / N ^ k := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun S hS => ?_) (Nat.cast_nonneg _)
        obtain ⟨others, rfl⟩ := mem_powersetCard.1 hS
        exact pr_all_collide_le h pos large fun hi => notMem_erase i univ (others hi)
    _ = (univ.erase i).card.descFactorial k / N ^ k := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        ring
    _ ≤ _ := by
        rw [div_pow]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Nat.descFactorial_le_pow _ k).trans (Nat.pow_le_pow_left (card_le_univ _) k)

/-- **Lemma 7.2(c)** for `S`, from `E nᵢ² ≤ 1 + 3ρ + ρ²`. -/
theorem ex_crowding_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) (few : 24 * Fintype.card ι ≤ N) :
    (nextWords u a).ex crowding ≤ 3.05 * (Fintype.card ι ^ 2 / N) := by
  have small : Fintype.card ι / N ≤ 1 / 24 := by rw [div_le_iff₀ pos]; linarith
  have each i : ((nextWords u a).ex fun l => classSize l i ^ 2 - 1) ≤ 3.05 * (Fintype.card ι / N) := by
    have expand (n : ℕ) : (1 + n : ℝ) ^ 2 - 1 = 3 * n.descFactorial 1 + n.descFactorial 2 := by
      simp only [← descPochhammer_eval_eq_descFactorial, descPochhammer_succ_eval, descPochhammer_zero, Polynomial.eval_one]
      push_cast
      ring
    have moment := ex_companions_le h pos large i
    simp only [classSize_eq_companions, expand, Law.ex_add, Law.ex_const_mul]
    have nonneg := div_nonneg (Nat.cast_nonneg (Fintype.card ι)) pos.le
    linarith [moment 1, moment 2, mul_le_mul_of_nonneg_left small nonneg]
  refine ((Law.ex_sum _ _ _).trans_le (sum_le_sum fun i _ => each i)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- `E nᵢ⁴ ≤ 1 + 15ρ + 25ρ² + 10ρ³ + ρ⁴`. -/
private theorem ex_classSize_pow_four_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G)
    (few : 24 * Fintype.card ι ≤ N) (i : ι) : ((nextWords u a).ex fun l => classSize l i ^ 4) ≤ 1.67 := by
  have small : Fintype.card ι / N ≤ 1 / 24 := by rw [div_le_iff₀ pos]; linarith
  have expand (n : ℕ) : (1 + n : ℝ) ^ 4 =
      1 + 15 * n.descFactorial 1 + 25 * n.descFactorial 2 + 10 * n.descFactorial 3 + n.descFactorial 4 := by
    simp only [← descPochhammer_eval_eq_descFactorial, descPochhammer_succ_eval, descPochhammer_zero, Polynomial.eval_one]
    push_cast
    ring
  have moment k := (ex_companions_le h pos large i k).trans (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) pos.le) small k)
  simp only [classSize_eq_companions, expand, Law.ex_add, Law.ex_const_mul, Law.ex_const]
  linarith [moment 1, moment 2, moment 3, moment 4]

/-- **Lemma 7.2(c)** for `W`: every collision at `r` has mean weight `E nᵢ² nⱼ² ≤ 1.67`. -/
theorem ex_relatedness_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card G) (few : 24 * Fintype.card ι ≤ N)
    (r : ι → V) : ((nextWords u a).ex fun l => relatedness l r) ≤ 1.67 * agreements r := by
  simp only [relatedness, Law.ex_sum, Law.ex_const_mul, mul_comm (1.67 : ℝ), agreements_eq_sum, sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ind_mul_le_ind_mul fun _ => ?_
  refine (Law.ex_mono _ (ψ := fun l => (classSize l i ^ 4 + classSize l j ^ 4) / 2) fun l => ?_).trans ?_
  · linarith [sq_nonneg (classSize l i ^ 2 - classSize l j ^ 2)]
  · rw [Law.ex_div_const, Law.ex_add]
    linarith [ex_classSize_pow_four_le h pos large few i, ex_classSize_pow_four_le h pos large few j]

end LubyRackoffSix
