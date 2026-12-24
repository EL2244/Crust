import CliqueToHypergraph.Learning.Sampling

/-!
# Choosing the best of many candidates

Which candidate is closest to the function `r m` depends on the data `m`. We estimate all the distances on a fixed
sample of points, and store which candidate won.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {M A ι : Type} [Bits M] [Fintype A] [Fintype ι] [Nonempty ι] {s : ℕ}

/-- A circuit can point to the first of the smallest among some easy numbers. -/
theorem exists_easy_argmin {loss : ι → M → ℝ} (h : ∀ i j, Easy s fun m => loss i m ≤ loss j m) :
    ∃ best : M → ι, (∀ m i, loss (best m) m ≤ loss i m) ∧
      ∀ i, Easy ((Fintype.card ι + 1) * (Fintype.card ι * (s + 1) + 2)) fun m => best m = i := by
  classical
  let rank := Fintype.equivFin ι
  have first (m : M) : ∃ i, (∀ j, loss i m ≤ loss j m) ∧ ∀ i', (∀ j, loss i' m ≤ loss j m) → rank i ≤ rank i' := by
    obtain ⟨i₀, least⟩ := Finite.exists_min (loss · m)
    simpa using exists_min_image (univ.filter fun i => ∀ j, loss i m ≤ loss j m) rank ⟨i₀, by simpa using least⟩
  choose best least earliest using first
  refine ⟨best, least, fun i => (((Easy.all (h i)).and
    (.all fun i' => (Easy.all (h i')).imp (.const (rank i ≤ rank i')))).congr fun m => ⟨?_, ?_⟩).mono ?_⟩
  · rintro rfl; exact ⟨least m, earliest m⟩
  · exact fun hi => rank.injective (le_antisymm (earliest m i hi.1) (hi.2 _ (least m)))
  · linarith

/-- On `n²` fixed points we can estimate every candidate's mean square, so the one that looks best is nearly best. -/
theorem exists_test_points (μ : Law M) (error : ι → M → (A → Bool) → ℝ) {B : ℝ} (bounded : ∀ i m y, |error i m y| ≤ B)
    {n : ℕ} (hn : 0 < n) :
    ∃ y : Fin (n ^ 2) → A → Bool, ∀ best other : M → ι,
      (∀ m, ∑ j, error (best m) m (y j) ^ 2 ≤ ∑ j, error (other m) m (y j) ^ 2) →
        (μ.ex fun m => normSq (error (best m) m))
          ≤ (μ.ex fun m => normSq (error (other m) m)) + 2 * Fintype.card ι * (B ^ 2 / n) := by
  obtain ⟨y, -, close⟩ := exists_good_sample (unif (A → Bool)) (μ.prod (unif ι)) (fun y z => error z.2 z.1 y ^ 2)
    (sq_nonneg B) (fun y _ z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bounded _ _ _) 2) hn
  refine ⟨y, fun best other wins => ?_⟩
  let miss (m : M) (i : ι) := |(∑ j, error i m (y j) ^ 2) / n ^ 2 - normSq (error i m)|
  have each (m : M) : normSq (error (best m) m) ≤ normSq (error (other m) m) + 2 * ∑ i, miss m i := by
    have le (i : ι) := abs_le.1 (single_le_sum (f := miss m) (fun _ _ => abs_nonneg _) (mem_univ i))
    linarith [(le (best m)).1, (le (other m)).2, div_le_div_of_nonneg_right (wins m) (sq_nonneg (n : ℝ))]
  refine (μ.ex_mono each).trans ?_
  simp only [Law.ex_add, sum_eq_card_mul_ex_unif (miss _), ← mul_assoc, Law.ex_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left close (mul_nonneg zero_le_two (Nat.cast_nonneg _)))

/-- **Selection.** From candidates `ψ i` we can build one function, which costs no more to run than all of them together
and is nearly as close to `r m` as any choice among them that depends on `m`. -/
theorem exists_selection : ∃ K : ℕ, ∀ (M A ι : Type) [Bits M] [Fintype A] [Fintype ι] [Nonempty ι] (S s n : ℕ),
    2 ≤ S → s ≤ S → Fintype.card ι ≤ S → 0 < n → n ≤ S →
    ∀ (μ : Law M) (r : M → (A → Bool) → ℝ) (ψ : ι → M → (A → Bool) → ℝ) (B : ℝ),
      EasyReal S (Function.uncurry r) → (∀ i, TwoPhase S s (ψ i)) → (∀ i m y, |r m y - ψ i m y| ≤ B) →
    ∃ chosen : M → (A → Bool) → ℝ, TwoPhase (S ^ K) (Fintype.card ι * (3 * (s + 2))) chosen ∧ ∀ other : M → ι,
      (μ.ex fun m => normSq fun y => r m y - chosen m y)
        ≤ (μ.ex fun m => normSq fun y => r m y - ψ (other m) m y) + 2 * Fintype.card ι * (B ^ 2 / n) := by
  classical
  apply Exists.intro
  intro M A ι _ _ _ _ S s n hS hs few hn hnS μ r ψ B hr hψ bounded
  obtain ⟨y, reliable⟩ := exists_test_points μ _ bounded hn
  obtain ⟨best, least, points⟩ := exists_easy_argmin (loss := fun i m => ∑ j, (r m (y j) - ψ i m (y j)) ^ 2)
    (by easy_rules [hr.call₂, (hψ _).easyReal])
  refine ⟨fun m => ψ (best m) m, ?_, fun other => reliable best other fun m => least m _⟩
  refine ((TwoPhase.sum fun i => (hψ i).guard (points i)).congr (by simp)).mono ?_ le_rfl
  · poly_size

end CliqueToHypergraph
