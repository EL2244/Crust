import StatisticalDifference.LowerBound.Comparison
import StatisticalDifference.LowerBound.Tables

/-!
# From one distribution of biases to the other, one index at a time (Lemma 7.7)

Stop the algorithm as soon as it sees an index twice. This is rare, so it hardly changes the entropy of the output. The stopped
algorithm looks at no more than one sign of each index `j`. So by Lemma 7.5, drawing `x j` from `ν` instead of `μ` changes its
expected entropy by at most `ε` times the probability that it sees `j`. These probabilities add up to at most the number of
queries.
-/

noncomputable section
namespace StatisticalDifference.LowerBound
open Complexity Cryptography Finset Real

variable {Q I Y : Type}

open Classical in
/-- The output of the algorithm, if it is made to abort on a collision. -/
def aborting (A : QueryAlg Q (I × F2) Y) (T : Q → I × F2) : Option Y := if Collides A T then none else some (A.run T)

/-- The entropy of that output. -/
def abortingEntropy (X : Law (QueryAlg Q (I × F2) Y)) (T : Q → I × F2) : ℝ := (X.map (aborting · T)).entropy

/-! ## The aborting algorithm looks at one sign of each index -/

section
variable [DecidableEq I] (j : I) (T : Q → I × F2) (A : QueryAlg Q (I × F2) Y)

/-- The table in which the entries of index `j` take their signs from `ξ`. -/
def redraw (ξ : Q → F2) (z : Q) : I × F2 := ((T z).1, if (T z).1 = j then ξ z else (T z).2)

theorem redraw_of_ne {j : I} {T : Q → I × F2} {z : Q} (h : (T z).1 ≠ j) (ξ : Q → F2) : redraw j T ξ z = T z := by
  rw [redraw, ite_eq_right h]

/-- If the signs agree at the queries of index `j`, then the runs are the same. -/
theorem aborting_redraw_congr {ξ ξ' : Q → F2} (h : ∀ z ∈ A.asked (redraw j T ξ), (T z).1 = j → ξ' z = ξ z) :
    aborting A (redraw j T ξ') = aborting A (redraw j T ξ) := by
  have agree (z) (hz : z ∈ A.asked (redraw j T ξ)) : redraw j T ξ' z = redraw j T ξ z := by
    by_cases index : (T z).1 = j
    exacts [by rw [redraw, redraw, h z hz index], by rw [redraw_of_ne index, redraw_of_ne index]]
  have collides : Collides A (redraw j T ξ') ↔ Collides A (redraw j T ξ) := by rw [Collides, A.asked_congr agree]; rfl
  rw [aborting, aborting, propext collides, A.run_congr agree]

/-- The first query of index `j` does not depend on the signs of index `j`. -/
theorem exists_first_query [Nonempty Q] :
    ∃ first, ∀ ξ, Hits j A (redraw j T ξ) → first ∈ A.asked (redraw j T ξ) ∧ (T first).1 = j := by
  induction A with
  | ret _ => exact ⟨Classical.ofNonempty, fun _ ⟨_, h, _⟩ => nomatch h⟩
  | ask z next ih =>
    by_cases index : (T z).1 = j
    · exact ⟨z, fun _ _ => ⟨List.mem_cons_self .., index⟩⟩
    refine (ih (T z)).imp fun first h ξ ⟨z', mem, hit⟩ => ?_
    rw [QueryAlg.asked_ask, redraw_of_ne index] at mem ⊢
    exact (h ξ ⟨z', List.mem_of_ne_of_mem (fun e : z' = z => index (e ▸ hit)) mem, hit⟩).imp_left (List.mem_cons_of_mem _)

/-- The output depends on those signs only through the first, since a second query of index `j` is a collision. -/
theorem exists_one_sign [Nonempty Q] : ∃ first, ∀ ξ, aborting A (redraw j T ξ) = aborting A (redraw j T fun _ => ξ first) := by
  obtain ⟨first, h⟩ := exists_first_query j T A
  have same {ξ ξ' : Q → F2} (eq : ξ' first = ξ first) (free : ¬Collides A (redraw j T ξ)) :=
    aborting_redraw_congr j T A (ξ := ξ) (ξ' := ξ') fun z hz index => by
      obtain ⟨asked, hit⟩ := h ξ ⟨z, hz, index⟩
      obtain rfl : z = first := by_contra fun ne => free ⟨z, hz, first, asked, ne, index.trans hit.symm⟩
      exact eq
  refine ⟨first, fun ξ => ?_⟩
  by_cases both : Collides A (redraw j T ξ) ∧ Collides A (redraw j T fun _ => ξ first)
  · rw [aborting, aborting, ite_eq_left both.1, ite_eq_left both.2]
  · exact (not_and_or.1 both).elim (fun free => (same (ξ' := fun _ => ξ first) rfl free).symm) (same (ξ' := ξ) rfl)

/-- They do not matter at all unless some query has index `j`. -/
theorem hits_of_aborting_ne {ξ ξ' : Q → F2} (ne : aborting A (redraw j T ξ') ≠ aborting A (redraw j T ξ)) : Hits j A T :=
  by_contra fun miss => ne <| aborting_redraw_congr j T A fun z hz index => (miss <|
    (A.exists_asked_congr (bad := fun z => (T z).1 = j) fun _ h => redraw_of_ne h ξ).1 ⟨z, hz, index⟩).elim

end

/-! ## The three steps of the proof -/

variable [Fintype Y] {X : Law (QueryAlg Q (I × F2) Y)} {q : ℕ} {μ ν : Law ℝ} {ε δ : ℝ}

/-- Step 1. If collisions have probability at most `δ`, aborting changes the expected entropy by little. -/
theorem abs_ex_sub_abortingEntropy_le (D : Law (Q → I × F2)) (rare : ∀ A ∈ X.support, D.pr (Collides A) ≤ δ) :
    |D.ex (outputEntropy X) - D.ex (abortingEntropy X)| ≤ 3 * √δ + δ * logb 2 (Fintype.card (Option Y)) := by
  let bad (T : Q → I × F2) := X.pr (Collides · T)
  have fano (T) (f g : QueryAlg Q (I × F2) Y → Option Y) (differ : ∀ A, f A ≠ g A ↔ Collides A T) :
      (X.map f).entropy - (X.map g).entropy ≤ binaryEntropy (bad T) + bad T * logb 2 (Fintype.card (Option Y)) := by
    simpa only [Law.condEntropy_const] using X.condEntropy_sub_le_of_pr_ne (ε := bad T) f (fun _ => ()) g (fun _ => ())
      (X.pr_congr fun A => by simpa using differ A)
  have each (T) :
      |outputEntropy X T - abortingEntropy X T| ≤ binaryEntropy (bad T) + bad T * logb 2 (Fintype.card (Option Y)) := by
    have differ (A : QueryAlg Q (I × F2) Y) : aborting A T ≠ some (A.run T) ↔ Collides A T := by
      by_cases h : Collides A T <;> simp [aborting, h]
    rw [outputEntropy, ← Law.entropy_map_of_injective _ (Option.some_injective Y), Law.map_map]
    exact abs_sub_le_iff.2 ⟨fano T _ _ fun A => ne_comm.trans (differ A), fano T _ _ differ⟩
  have mean : D.ex bad ≤ δ := (D.ex_comm X _).trans_le (X.ex_le_const_support rare)
  refine (D.abs_ex_sub_le each).trans ?_
  rw [Law.ex_add, Law.ex_mul_const]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right mean (logb_two_natCast_nonneg _))
  linarith [D.ex_binaryEntropy_le (P := bad) (fun _ _ => X.pr_nonneg _) fun _ _ => X.pr_le_one _, sqrt_le_sqrt mean,
    binaryEntropy_le_three_mul_sqrt (D.ex_nonneg bad fun _ => X.pr_nonneg _) (D.ex_le_const fun _ => X.pr_le_one _)]

variable [Fintype Q] [Fintype I] [Nonempty I]

/-- To change `x j` is to draw the signs of index `j` again. -/
theorem table_update [DecidableEq I] (x : I → ℝ) (j : I) (t : ℝ) :
    table Q (Function.update x j t) = (table Q x).bind fun T => ((biasedBit t).iid Q).map (redraw j T) := by
  have one : entry (Function.update x j t) =
      (entry x).bind fun e => (biasedBit t).map fun v => (e.1, if e.1 = j then v else e.2) :=
    Law.ext' fun f => (unif I).ex_congr fun i => by by_cases h : i = j <;> simp [h]
  rw [table, one, Law.iid, Law.pi_bind]
  exact Law.bind_congr _ fun T => Law.pi_map ..

/-- The random table whose biases `x j` are drawn independently from the distributions `ρ j`. -/
def hybrid (Q : Type) [Fintype Q] (ρ : I → Law ℝ) : Law (Q → I × F2) := (Law.pi ρ).bind (table Q)

theorem ex_hybrid_update [DecidableEq I] (ρ : I → Law ℝ) (j : I) (μ : Law ℝ) (f : (Q → I × F2) → ℝ) :
    (hybrid Q (Function.update ρ j μ)).ex f = (hybrid Q ρ).ex fun T => (signsOf μ Q).ex fun ξ => f (redraw j T ξ) := by
  simp only [hybrid, Law.pi_update, Law.ex_bind, Law.ex_map, table_update, signsOf]
  exact Law.ex_congr _ fun x => Law.ex_comm ..

variable [Nonempty Q]

/-- Step 2. Consecutive hybrids. -/
theorem MomentsMatch.consecutive_hybrids [DecidableEq I] (h : MomentsMatch μ ν ε) (few : FewQueries X q) (ρ : I → Law ℝ)
    (j : I) :
    |(hybrid Q (Function.update ρ j μ)).ex (abortingEntropy X) - (hybrid Q (Function.update ρ j ν)).ex (abortingEntropy X)| ≤
      q / Fintype.card I * ε := by
  rw [ex_hybrid_update, ex_hybrid_update]
  refine (Law.abs_ex_sub_le _ (e := fun T => X.pr (Hits j · T) * ε) fun T => ?_).trans ?_
  · choose first one using fun A : QueryAlg Q (I × F2) Y => exists_one_sign j T A
    have entropy (ξ) :
        abortingEntropy X (redraw j T ξ) = (X.map fun A => aborting A (redraw j T fun _ => ξ (first A))).entropy :=
      congrArg Law.entropy (X.map_congr (one · ξ))
    simp only [entropy]
    exact (h.entropy_of_one_sign X first fun A v => aborting A (redraw j T fun _ => v)).trans
      (mul_le_mul_of_nonneg_right (X.pr_mono fun A => hits_of_aborting_ne j T A) h.nonneg)
  · rw [Law.ex_mul_const]
    exact mul_le_mul_of_nonneg_right (((hybrid Q ρ).ex_comm X _).trans_le (X.ex_le_const_support fun A hA =>
      (Law.pi ρ).ex_le_const fun x => pr_hits_le x (few A hA) j)) h.nonneg

/-- Step 3. Summing over the indices. -/
theorem MomentsMatch.all_hybrids (h : MomentsMatch μ ν ε) (few : FewQueries X q) :
    |(hybrid Q fun _ => μ).ex (abortingEntropy X) - (hybrid Q fun _ => ν).ex (abortingEntropy X)| ≤ q * ε := by
  classical
  let ρ (S : Finset I) (j : I) := if j ∈ S then ν else μ
  have upTo (S : Finset I) : |(hybrid Q fun _ => μ).ex (abortingEntropy X) - (hybrid Q (ρ S)).ex (abortingEntropy X)| ≤
      #S * (q / Fintype.card I * ε) := by
    induction S using Finset.induction_on with
    | empty => simp [ρ]
    | insert j S new ih =>
      have step := h.consecutive_hybrids few (ρ S) j
      rw [show Function.update (ρ S) j μ = ρ S from funext fun i => by by_cases e : i = j <;> simp [ρ, e, new],
        show Function.update (ρ S) j ν = ρ (insert j S) from funext fun i => by by_cases e : i = j <;> simp [ρ, e]] at step
      rw [card_insert_of_notMem new, Nat.cast_succ, add_one_mul]
      exact (abs_sub_le ..).trans (add_le_add ih step)
  simpa only [ρ, mem_univ, ite_true, card_univ, ← mul_assoc, mul_div_cancel₀ (q : ℝ) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    using upTo univ

/-- **Lemma 7.7.** The expected entropy of the output is the same in the two cases, up to `q ε` and the effect of collisions. -/
theorem MomentsMatch.abs_ex_outputEntropy_sub_le (h : MomentsMatch μ ν ε) (few : FewQueries X q)
    (birthday : (q : ℝ) ^ 2 / Fintype.card I ≤ δ) :
    |(hybrid Q fun _ => μ).ex (outputEntropy X) - (hybrid Q fun _ => ν).ex (outputEntropy X)| ≤
      q * ε + 2 * (3 * √δ + δ * logb 2 (Fintype.card (Option Y))) := by
  have stop (ρ : I → Law ℝ) := abs_le.1 <| abs_ex_sub_abortingEntropy_le (X := X) (δ := δ) (hybrid Q ρ) fun A hA =>
    (Law.pi ρ).ex_le_const fun x => (pr_collides_le x (few A hA)).trans birthday
  have middle := abs_le.1 (h.all_hybrids few)
  exact abs_le.2 ⟨by linarith [(stop fun _ => μ).1, (stop fun _ => ν).2, middle.1],
    by linarith [(stop fun _ => μ).2, (stop fun _ => ν).1, middle.2]⟩

end StatisticalDifference.LowerBound
