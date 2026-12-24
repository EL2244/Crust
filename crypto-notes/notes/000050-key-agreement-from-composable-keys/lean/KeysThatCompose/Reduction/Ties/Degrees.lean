import KeysThatCompose.Reduction.Ties.Tournaments

/-!
# Few players of a tournament are alike

In the games among any set of players, there are as many wins as losses. So few players can lose nearly always or win
nearly always, and few can have nearly the same results as one another.
-/

namespace KeysThatCompose
open Finset

variable {n : ℕ} {Γ : Games n} {h : ℝ}

/-- The set holds between a fifth and four fifths of the letters. -/
def Middling (A : Finset (Fin n)) : Prop := n ≤ 5 * #A ∧ 5 * #A ≤ 4 * n

namespace IsTournament

theorem relabel (tournament : IsTournament Γ) (g : Key n) : IsTournament (relabel g Γ) :=
  ⟨fun _ => tournament.irrefl _, fun _ _ ne => tournament.decisive _ _ (g⁻¹.injective.ne ne)⟩

/-- At most `2 h + 1` players can each have the given result in at most `h` of the games among themselves. -/
theorem card_le (tournament : IsTournament Γ) (nonneg : 0 ≤ h) (result : Bool) {S : Finset (Fin n)}
    (seldom : ∀ v ∈ S, #{w ∈ S | Γ v w = result} ≤ h) : #S ≤ 2 * h + 1 := by
  let got (v w : Fin n) : ℝ := if Γ v w = result then 1 else 0
  have game (v w : Fin n) : 1 ≤ got v w + got w v + if v = w then 1 else 0 := by
    by_cases same : v = w
    · simp only [got, ite_eq_left same]
      split_ifs <;> norm_num
    · simp only [got, ite_eq_right same, tournament.decisive v w same]
      cases Γ v w <;> cases result <;> simp
  have total : ∑ v ∈ S, ∑ w ∈ S, got v w ≤ #S * h := by
    simpa only [got, sum_boole, nsmul_eq_mul] using sum_le_card_nsmul S _ h seldom
  have games := sum_le_sum fun v (_ : v ∈ S) => sum_le_sum fun w (_ : w ∈ S) => game v w
  have diagonal : ∑ v ∈ S, ∑ w ∈ S, (if v = w then 1 else 0 : ℝ) = #S := by simp
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, diagonal] at games
  rw [sum_comm (f := fun v w => got w v)] at games
  rcases (Nat.cast_nonneg (α := ℝ) #S).eq_or_lt with empty | pos
  · linarith
  · exact le_of_mul_le_mul_left (by linarith) pos

/-- At most `4 h + 2` players have results within `h` of any given list. -/
theorem card_similar_le (tournament : IsTournament Γ) (nonneg : 0 ≤ h) (results : Fin n → Bool) :
    #{v | #{w | Γ v w ≠ results w} ≤ h} ≤ 4 * h + 2 := by
  set S : Finset (Fin n) := {v | #{w | Γ v w ≠ results w} ≤ h}
  -- Among the players against whom the list has the result `b`, the opposite result is seldom seen.
  have half (b : Bool) : #{v ∈ S | results v = b} ≤ 2 * h + 1 := by
    refine tournament.card_le nonneg (!b) fun v hv => le_trans ?_ (mem_filter.1 (mem_filter.1 hv).1).2
    exact Nat.cast_le.2 (card_le_card fun w => by grind)
  rw [← card_filter_add_card_filter_not (results · = true)]
  simp only [Bool.not_eq_true, Nat.cast_add]
  linarith [half true, half false]

/-- Some player wins a middling share of the games. -/
theorem exists_middling (tournament : IsTournament Γ) (large : 10 < n) : ∃ v, Middling {w | Γ v w} := by
  let extreme (b : Bool) : Finset (Fin n) := {v | 5 * #{w | Γ v w = b} ≤ n}
  have few (b : Bool) : 5 * #(extreme b) ≤ 2 * n + 5 := by
    have : #(extreme b) ≤ 2 * (n / 5 : ℝ) + 1 := tournament.card_le (by positivity) b fun v hv => by
      have := card_le_card (filter_subset_filter (Γ v · = b) (subset_univ (extreme b)))
      have := (mem_filter.1 hv).2
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : #{w ∈ extreme b | Γ v w = b} * 5 ≤ n)
    exact_mod_cast (by linarith : (5 * #(extreme b) : ℝ) ≤ 2 * n + 5)
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card (s := extreme true ∪ extreme false) (t := univ) <| by
    have := card_union_le (extreme true) (extreme false)
    have := few true
    have := few false
    rw [card_univ, Fintype.card_fin]
    omega
  have total := card_filter_add_card_filter_not (s := univ) (Γ v · = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at total
  simp only [extreme, mem_union, mem_filter, mem_univ, true_and] at hv
  exact ⟨v, by omega, by omega⟩

end IsTournament
end KeysThatCompose
