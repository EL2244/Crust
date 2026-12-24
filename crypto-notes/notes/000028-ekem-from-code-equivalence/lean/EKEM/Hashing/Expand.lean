import EKEM.Hashing.Matrix
import EKEM.Hashing.Numbers
import EKEM.Scheme.Laws
import Shared.Probability.Concentration.Hoeffding

/-! # The first code is uniform, and can be planted

Adding to the symbols permutes the hash values. So a uniform hash value stays uniform when a uniform code is planted in
it. This also gives the law of `expand`: unless it aborts, which is very rare, its result is that uniform code. -/

noncomputable section
namespace EKEM
open Finset

def uniformFirst : Law FirstCode := uniformMatrix.prod (unif _)

/-- A value of the random oracle. -/
def randomValue : Law (ℕ → Bool) := (randomString maxQuery).map padded

theorem admissible_zero : Admissible 0 := ⟨by simp, fun _ _ => rfl⟩

theorem admissible_of_mem_uniformFirst {M : FirstCode} (h : M ∈ uniformFirst.support) : Admissible M.1 :=
  ((Law.mem_support_cond (pr_unif_pos ⟨0, admissible_zero⟩)).1 (Law.mem_support_prod.1 h).1).2

theorem ex_uniformFirst_sub {M₀ : FirstCode} (h : Admissible M₀.1) (φ : FirstCode → ℝ) :
    uniformFirst.ex (fun M => φ (M - M₀)) = uniformFirst.ex φ := by
  classical
  simp only [uniformFirst, uniformMatrix, Law.ex_prod, Law.ex_cond (pr_unif_pos ⟨0, admissible_zero⟩)]
  rw [← ex_unif_comp (law_add_right M₀.1)]
  refine congrArg (· / _) (Law.ex_congr _ fun T => if_congr ⟨fun h' => by simpa using h'.add h.neg, (·.add h)⟩ ?_ rfl)
  rw [← ex_unif_comp (law_add_right M₀.2)]
  exact Law.ex_congr _ fun t => congrArg φ (add_sub_cancel_right (T, t) M₀)

theorem ex_addSymbols (y : List F) (φ : (ℕ → Bool) → ℝ) :
    randomValue.ex (fun s => φ (addSymbols y s)) = randomValue.ex φ := by
  obtain ⟨f, hf⟩ : ∃ f : Chunk maxQuery → Chunk maxQuery, ∀ c, f c = .of (addSymbols y (padded c.toList)) :=
    ⟨_, fun _ => rfl⟩
  have same (c) : padded (f c).toList = addSymbols y (padded c.toList) := funext fun k => by
    rw [hf, Chunk.toList_of, padded_first]
    by_cases h : k < maxQuery
    · simp [h]
    · rw [addSymbols_of_le _ _ (by rw [samples_def]; rw [maxQuery_def] at h; omega), padded_of_le (by simpa using h)]
      simp
  have inj : f.Injective := fun c c' h => by
    have eq : padded c.toList = padded c'.toList := addSymbols_injective y (by rw [← same, h, same])
    rw [← c.of_padded_toList, eq, c'.of_padded_toList]
  simp only [randomValue, Law.ex_map, ex_randomString, ← same]
  exact ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 inj)) fun c => φ (padded c.toList)

theorem admissible_getD (s : ℕ → Bool) : Admissible ((readMatrix s).getD 0).1 := by
  cases h : readMatrix s
  exacts [admissible_zero, (readMatrix_eq_some.1 h).1]

theorem ex_plant (φ : (ℕ → Bool) → ℝ) :
    randomValue.ex φ = randomValue.ex fun s => uniformFirst.ex fun M => φ (plant M s) := by
  have shift (s) := ex_uniformFirst_sub (admissible_getD s) fun M => φ (addSymbols (matrixSymbols M) s)
  simp only [plant, shift]
  rw [Law.ex_comm]
  simp only [ex_addSymbols, Law.ex_const]

theorem readMatrix_plant {M : FirstCode} (h : Admissible M.1) (s : ℕ → Bool) :
    readMatrix (plant M s) = (readMatrix s).map fun _ => M := by
  rw [plant, readMatrix_addSymbols (by rw [sub_eq_add_neg]; exact h.add (admissible_getD s).neg)]
  cases readMatrix s <;> simp

/-- By Hoeffding's inequality, enough samples are accepted. -/
theorem pr_readMatrix_aborts : randomValue.pr (readMatrix · = none) ≤ 1 / 2 ^ 500 := by
  have count (s) : accepted s samples = #{i : Fin samples | sample s i < 37 ^ 3} := by
    rw [card_filter, ← sum_range fun i => if sample s i < 37 ^ 3 then 1 else 0]
    induction samples with
    | zero => rfl
    | succ N ih => rw [accepted_succ, sum_range_succ, ih]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ 16 := ⟨_, rfl⟩
  have : NeZero M := ⟨by omega⟩
  have one : (37 ^ 3 / 2 ^ 16 : ℝ) ≤ (unif (Fin M)).pr (·.val < 37 ^ 3) := by
    rw [pr_unif, show ({x | x.val < 37 ^ 3} : Finset (Fin M)) = Iio ⟨37 ^ 3, by omega⟩ by ext; simp [Fin.lt_def],
      Fin.card_Iio, Fintype.card_fin]
    norm_num [hM]
  have law := ex_numbers (L := maxQuery) (a := samples) hM (16 * · + ·) (by rw [samples_def, maxQuery_def]; omega)
    (by omega) fun v => if 3 * #{i | v i < 37 ^ 3} < 43983655 then 1 else 0
  have tail := Law.hoeffding_count_lower (μ := fun _ : Fin samples => unif (Fin M)) (S := univ)
    (E := fun _ x => x.val < 37 ^ 3) (ε := 38 / 10000) (fun _ _ => one) (by norm_num)
  rw [← Law.pr_eq, ← Law.pr_eq, unif_fun (Fin samples)] at law
  simp only [readMatrix_eq_none, length_freeEntries, count]
  have many : (#(univ : Finset (Fin samples)) : ℝ) = 19063681 := by rw [card_univ, Fintype.card_fin, samples_def]; rfl
  rw [many] at tail
  refine law.trans_le (le_trans (Law.pr_mono _ fun v h => ?_) (tail.trans ?_))
  · have few := Nat.lt_of_mul_lt_mul_left (h.trans (show 43983655 < 3 * 14661219 by norm_num))
    exact ((Nat.cast_le (α := ℝ)).2 few.le).trans (by norm_num)
  · rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (2 : ℝ) ^ 500 ≤ Real.exp 1 ^ 500 := pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by norm_num)

end EKEM
