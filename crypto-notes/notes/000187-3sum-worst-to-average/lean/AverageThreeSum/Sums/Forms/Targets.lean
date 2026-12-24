import AverageThreeSum.Method.Listing
import AverageThreeSum.Method.Planted
import AverageThreeSum.Sums.Triples

/-!
# A target can be subtracted from the list (Lemma 6.9, first two steps)

Let `σ` be the sum of a uniform list at the triple `I`. If we take a total of `σ` away from the entries at `I`, the
result is a list in which `I` is planted. We do not know `I`, so we treat all entries alike.

The paper subtracts `σ` from each entry with probability 1/3, and succeeds with probability 4/9. We toss fair coins and
settle for 1/8.
-/

noncomputable section
namespace AverageThreeSum

theorem freeSums_tripleSum (Γ : Type) [AddCommGroup Γ] (n : ℕ) : FreeSums (tripleSum Γ n) := by
  have single (I : Triple n) (t : Fin 3) (σ : Γ) : tripleSum Γ n (fun u => if u = I.val t then σ else 0) I = σ := by
    simp [tripleSum, I.injective.eq_iff]
  refine ⟨fun _ _ _ => Finset.sum_add_distrib, fun I σ => ⟨_, single I 0 σ⟩, fun I I' ne σ => ?_⟩
  obtain ⟨t, outside⟩ := Triple.exists_outside ne
  exact ⟨_, single I t σ, by simp [tripleSum, outside]⟩

/-- A list and a target. -/
abbrev WithTarget (Γ : Type) (n : ℕ) : Type := (Fin n → Γ) × Γ

variable {Γ : Type} [AddCommGroup Γ] {n : ℕ}

/-! ## For a search -/

/-- Subtract the target from each entry with probability 1/2, and call `A`. -/
def subtractAtRandom (A : (Fin n → Γ) → Law (Set (Triple n))) (input : WithTarget Γ n) : Law (Set (Triple n)) :=
  (unif (Fin n → Bool)).bind fun chosen => A fun u => if chosen u then input.1 u - input.2 else input.1 u

/-- With probability 1/8, the target is subtracted from the first entry of the triple and from neither of the others. -/
theorem planted_le_listsTarget [Finite Γ] (A : (Fin n → Γ) → Law (Set (Triple n))) (I : Triple n) :
    ((planted (tripleSum Γ n) I).bind A).pr (I ∈ ·) ≤ 8 * listsTarget Subtype.val (subtractAtRandom A) I := by
  let lucky (chosen : Fin n → Bool) : Prop := (fun t => chosen (I.val t)) = fun t => decide (t = 0)
  let finds (chosen : Fin n → Bool) : ℝ :=
    (unif (Fin n → Γ)).ex fun h => (A fun u => if chosen u then h u - tripleSum Γ n h I else h u).pr (I ∈ ·)
  have chance : (unif (Fin n → Bool)).pr lucky = 1 / 8 := by
    rw [pr_eq_of_unif (law_restrict I.injective)]
    norm_num
  have plants (chosen) (first : lucky chosen) : ((planted (tripleSum Γ n) I).bind A).pr (I ∈ ·) = finds chosen := by
    rw [← (freeSums_tripleSum Γ n).law_sub I (fun σ u => if chosen u then σ else 0)
      (by simp [tripleSum, funext_iff.1 first])]
    refine Law.ex_congr (unif (Fin n → Γ)) fun h => congrArg (fun h => (A h).pr (I ∈ ·)) (funext fun u => ?_)
    by_cases yes : chosen u <;> simp [yes]
  have := calc (unif _).pr lucky * ((planted (tripleSum Γ n) I).bind A).pr (I ∈ ·)
    _ ≤ (unif _).ex finds := by
        rw [Law.pr_eq, ← Law.ex_mul_const]
        refine Law.ex_mono _ fun chosen => ?_
        split_ifs with first
        · rw [one_mul, plants chosen first]
        · exact (zero_mul _).trans_le (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)
    _ = listsTarget Subtype.val (subtractAtRandom A) I := Law.ex_comm ..
  rw [chance] at this
  linarith

/-! ## For a decision -/

/-- Multiplying by this number divides by three, unless three divides the order of the group. -/
def third (order : ℕ) : ℕ := (1 + 2 * order ^ 2) / 3

/-- Subtract a third of the target from every entry, and call `A`. -/
def subtractThirds (A : (Fin n → Γ) → Law Bool) (input : WithTarget Γ n) : Law Bool :=
  A fun u => input.1 u - third (Nat.card Γ) • input.2

variable [Finite Γ]

theorem three_smul_third (coprime : ¬ 3 ∣ Nat.card Γ) (σ : Γ) : 3 • third (Nat.card Γ) • σ = σ := by
  have divides : 3 ∣ 1 + 2 * Nat.card Γ ^ 2 := by
    have square := Nat.pow_mod (Nat.card Γ) 2 3
    obtain rest | rest : Nat.card Γ % 3 = 1 ∨ Nat.card Γ % 3 = 2 := by omega
    all_goals rw [rest] at square; omega
  rw [← mul_smul, third, Nat.mul_div_cancel' divides]
  simp [add_smul, sq, mul_smul]

/-- A list with the sum of a triple as its target becomes a planted list, and one with a uniform target stays uniform.
So the advantage does not change. -/
theorem success_subtractThirds [Written Γ] (coprime : ¬ 3 ∣ Nat.card Γ) (A : (Fin n → Γ) → Law Bool) :
    (decisionWithTarget (tripleSum Γ n)).success (subtractThirds A) = (plantedDecision (tripleSum Γ n)).success A := by
  refine congrArg₂ (· - ·) (Finset.expect_congr rfl fun I _ => ?_) ?_
  · rw [← (freeSums_tripleSum Γ n).law_sub I (fun σ _ => third (Nat.card Γ) • σ)
      (by simp [tripleSum, three_smul_third coprime])]
    rfl
  · rw [Law.pr_bind, ex_unif_pair, Law.ex_comm]
    refine (Law.ex_congr _ fun σ => ?_).trans (Law.ex_const ..)
    exact ex_unif_equiv (Equiv.subRight fun _ : Fin n => third (Nat.card Γ) • σ) fun h => (A h).pr (· = true)

end AverageThreeSum
