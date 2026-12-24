import Shared.Probability.Basic
/-!
# Entries with a prescribed sum (Lemma 13.1)

Any five of six random words with a prescribed sum are independent and uniform. So a dense set of vectors, even one that
avoids this sum, contains every five coordinates of some vector that has it.
-/
namespace Superquadratic
open Finset
variable {G : Type} [AddCommGroup G]

/-- **Lemma 13.1.** Let S contain 6/7 of all vectors. There is a vector whose six coordinates other than t₀ sum to X, and
which agrees on every five coordinates with some member of S. -/
theorem exists_vector_with_sum [Finite G] {S : Set (Fin 7 → G)} (dense : (unif (Fin 7 → G)).pr (· ∉ S) ≤ 1 / 7)
    (t₀ : Fin 7) (X : G) :
    ∃ v : Fin 7 → G, ∑ t ∈ univ.erase t₀, v t = X ∧ ∀ J : Finset (Fin 7), J.card ≤ 5 → ∃ v' ∈ S, ∀ t ∈ J, v' t = v t := by
  have six : (univ.erase t₀).card = 6 := by simp
  generalize univ.erase t₀ = free at six ⊢
  obtain ⟨t₁, mem₁⟩ : free.Nonempty := card_pos.1 (by omega)
  -- Adding this vector corrects the sum of v in the coordinate t.
  let correction (v : Fin 7 → G) (t : Fin 7) : Fin 7 → G := Pi.single t (X - ∑ t ∈ free, v t)
  have sum_correction (v) (t) (mem : t ∈ free) : ∑ t' ∈ free, correction v t t' = X - ∑ t ∈ free, v t := by
    simp only [correction, sum_pi_single', ite_eq_left mem]
  -- Correcting in t₁ and undoing the correction in t permutes the vectors.
  have likely (t) (mem : t ∈ free) :
      ((unif (Fin 7 → G)).pr fun v => v + correction v t₁ - correction v t ∉ S) ≤ 1 / 7 := by
    refine (pr_unif_comp (law_bijective (Finite.injective_iff_bijective.1 fun v v' same => ?_)) (· ∉ S)).trans_le dense
    have sums : ∑ t ∈ free, v t = ∑ t ∈ free, v' t := by
      simpa only [Pi.sub_apply, Pi.add_apply, sum_sub_distrib, sum_add_distrib, sum_correction _ _ mem,
        sum_correction _ _ mem₁, add_sub_cancel_right] using congrArg (fun v : Fin 7 → G => ∑ t ∈ free, v t) same
    simpa only [correction, sums, sub_left_inj, add_left_inj] using same
  obtain ⟨v, -, good⟩ := Law.exists_not_of_pr_lt_one _
    ((Law.pr_exists_mem_le_card_mul _ free likely).trans_lt (by rw [six]; norm_num))
  refine ⟨v + correction v t₁, ?_, fun J card => ?_⟩
  · simp only [Pi.add_apply, sum_add_distrib, sum_correction _ _ mem₁, add_sub_cancel]
  · obtain ⟨t, mem, omitted⟩ := exists_mem_notMem_of_card_lt_card (s := J) (t := free) (by omega)
    exact ⟨_, not_not.1 fun h => good ⟨t, mem, h⟩, fun t' h => by simp [correction, ne_of_mem_of_not_mem h omitted]⟩

/-- Words around a cycle that sum to zero are the steps of a closed walk, which may start anywhere. -/
theorem exists_closed_walk {n : ℕ} {e : Fin (n + 1) → G} (zero : ∑ z, e z = 0) (z₀ : Fin (n + 1)) (P₀ : G) :
    ∃ P : Fin (n + 1) → G, P z₀ = P₀ ∧ ∀ z, P (z + 1) = P z + e z := by
  have around (z : Fin (n + 1)) : Fin.partialSum e (z + 1).castSucc = Fin.partialSum e z.succ := by
    cases z using Fin.lastCases with
    | cast z => simp
    | last =>
      rw [Fin.last_add_one, Fin.castSucc_zero, Fin.partialSum_zero, Fin.partialSum, List.take_of_length_le (by simp),
        List.sum_ofFn, zero]
  exact ⟨fun z => P₀ - Fin.partialSum e z₀.castSucc + Fin.partialSum e z.castSucc, sub_add_cancel _ _,
    fun z => by simp only [around, Fin.partialSum_succ, add_assoc]⟩

end Superquadratic
