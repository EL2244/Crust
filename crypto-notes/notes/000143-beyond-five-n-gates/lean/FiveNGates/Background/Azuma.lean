import Shared.Probability.Concentration.Azuma

/-!
# The Azuma–Hoeffding inequality, with symmetries in place of a filtration

To show that a term has nonnegative mean given the earlier ones, it is enough to exhibit a random shift of the uniform
input that leaves the earlier terms alone, and over which this term has nonnegative mean.
-/

namespace FiveNGates

open Finset Real

variable {Ω ι : Type} [AddGroup Ω] [Finite Ω]

/-- If `X` has nonnegative mean over a random shift that keeps `Y`, then it has nonnegative mean given `Y`. -/
theorem condEx_nonneg_of_shift {β : Type} {X : Ω → ℝ} {Y : Ω → β} {μ : Law Ω} (mean : ∀ t, 0 ≤ μ.ex fun δ => X (t + δ))
    (keeps : ∀ δ ∈ μ.support, ∀ t, Y (t + δ) = Y t) {ω : Ω} (hω : ω ∈ (unif Ω).support) :
    0 ≤ (unif Ω).condEx X Y ω := by
  classical
  rw [Law.condEx, Law.ex_cond (Law.pr_fiber_pos Y hω)]
  refine div_nonneg ?_ (Law.pr_nonneg ..)
  -- The shifted input is still uniform.
  have shift (φ : Ω → ℝ) : (unif Ω).ex φ = (unif Ω).ex fun t => μ.ex fun δ => φ (t + δ) := by
    rw [Law.ex_comm, μ.ex_congr fun δ => ex_unif_comp (law_add_right δ) φ, Law.ex_const]
  rw [shift]
  refine Law.ex_nonneg _ _ fun t => ?_
  rw [μ.ex_congr_support (ψ := fun δ => if Y t = Y ω then X (t + δ) else 0) fun δ hδ => by rw [keeps δ hδ]]
  split_ifs
  exacts [mean t, by simp]

/-- A sum of at most `m` terms in `[-1, 1]`, each with nonnegative mean given the earlier ones, falls to `-d` with
probability at most `exp (-d² / 2m)`. -/
theorem pr_sum_le_of_shifts {s : Finset ι} {order : ι → ℕ} (injective : order.Injective) {X : ι → Ω → ℝ}
    (bounded : ∀ i ∈ s, ∀ t, |X i t| ≤ 1)
    (shifts : ∀ i ∈ s, ∃ μ : Law Ω, (∀ t, 0 ≤ μ.ex fun δ => X i (t + δ)) ∧
      ∀ δ ∈ μ.support, ∀ j ∈ s, order j < order i → ∀ t, X j (t + δ) = X j t)
    {d m : ℝ} (hd : 0 ≤ d) (few : #s ≤ m) : ((unif Ω).pr fun t => ∑ i ∈ s, X i t ≤ -d) ≤ exp (-(d ^ 2 / (2 * m))) := by
  obtain rfl | nonempty := s.eq_empty_or_nonempty
  · obtain rfl | pos := hd.eq_or_lt
    exacts [by simp, by simp [pos.not_ge, exp_nonneg]]
  obtain ⟨N, hN⟩ := (s.image order).exists_nat_subset_range
  have total := sum_fiberwise_of_maps_to (M := ℝ) (image_subset_iff.1 hN)
  -- Step `k` reveals the term of order `k`, if there is one.
  have one (k) : #{i ∈ s | order i = k} ≤ 1 := card_le_one.2 fun _ _ _ _ => injective (by grind only [mem_filter])
  have squares : ∑ k ∈ range N, (#{i ∈ s | order i = k} : ℝ) ^ 2 = #s := by
    refine (sum_congr rfl fun k _ => ?_).trans ((total fun _ => 1).trans (by simp))
    obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 (one k) <;> simp [h]
  refine (Law.pr_mono _ fun t low => ⟨N, le_rfl, ?_⟩).trans <| (Law.azuma (n := N)
    (F := fun k t (j : {j // j ∈ s ∧ order j < k}) => X j t) (D := fun k t => -∑ i ∈ s with order i = k, X i t)
    (c := fun k => #{i ∈ s | order i = k}) ?_ ?_ ?_ ?_ hd).trans ?_
  · exact fun k t t' same => funext fun j => congrFun same ⟨j, j.2.imp_right Nat.lt_succ_of_lt⟩
  · exact fun k _ t t' same => congrArg _ <| sum_congr rfl fun i hi => congrFun same ⟨i, by grind only [mem_filter]⟩
  · intro k _ ω hω
    rw [Law.condEx, Law.ex_neg, Law.ex_sum, neg_nonpos]
    refine sum_nonneg fun i mem => ?_
    obtain ⟨hi, rfl⟩ := mem_filter.1 mem
    obtain ⟨μ, mean, keeps⟩ := shifts i hi
    exact condEx_nonneg_of_shift (Y := fun t (j : {j // j ∈ s ∧ order j < order i}) => X j t) mean
      (fun δ hδ t => funext fun j => keeps δ hδ j j.2.1 j.2.2 t) hω
  · intro k _ t _
    grw [abs_neg, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ 1 fun i hi => bounded i (mem_filter.1 hi).1 t, nsmul_one]
  · rw [squares]
    gcongr
  · rwa [sum_neg_distrib, total, le_neg]

end FiveNGates
