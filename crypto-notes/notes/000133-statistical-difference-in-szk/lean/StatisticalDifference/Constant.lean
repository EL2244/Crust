import StatisticalDifference.Constant.Density
import StatisticalDifference.Statements
import Shared.Cryptography.ZeroKnowledge.Completeness

/-!
# Constant thresholds (Section 3)

The distance is the average of `|θ|`, and `|x|` is a limit of combinations of the functions `φ (λ x)`, whose averages are mutual
informations. An integer combination of mutual informations is an entropy difference, and Entropy Difference is in SZK.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

theorem distance_from_informations : DistanceFromInformations := fun ε pos => by
  obtain ⟨K, w, l, close⟩ := exists_rational_combination abs_mem_informationSpan NoiseLevel.abs_φ_le_one pos
  refine ⟨K, w, fun j => (l j).val, fun j => ⟨_, _, (l j).le, rfl⟩, fun Y P => ?_⟩
  simpa only [statDist_eq_ex_abs, information_eq_ex_φ P (NoiseLevel.abs_val_le _), Law.ex_sub, Law.ex_sum, Law.ex_const_mul,
    Law.ex_const] using ((bias P).abs_ex_le _).trans (ex_bias_le P fun x hx => close x (abs_le.1 hx))

/-- Any two thresholds are separated by some integer combination of mutual informations. -/
theorem exists_separating_combination {α β : ℝ} (gap : β < α) : ∃ c : Combination, c.Separates α β := by
  obtain ⟨N₀, K, N, l, separates⟩ := exists_integer_combination abs_mem_informationSpan NoiseLevel.abs_φ_le_one gap
  refine ⟨⟨N₀, K, N, l⟩, fun Y P => ?_⟩
  simpa only [Combination.value, statDist_eq_ex_abs, information_eq_ex_φ P (NoiseLevel.abs_val_le _)] using
    separates (bias P) fun _ mem => abs_le.1 (abs_le_one_of_mem_bias P mem)

/-- The Karp reduction. The combination depends only on the thresholds, so it is built into the machine. -/
theorem reducesTo_entropyDifference {α β : ℝ} (gap : β < α) : (statisticalDifference α β gap).ReducesTo entropyDifference := by
  obtain ⟨c, separates⟩ := exists_separating_combination gap
  obtain ⟨f, hf, value⟩ := exists_circuits_of_combination
  exact ⟨fun C => f (c, C), by polytime, fun C far => ((separates _ C.output).1 far).trans (value c C).ge,
    fun C near => (value c C).le.trans ((separates _ C.output).2 near)⟩

/-- **Theorem 1.1.** -/
theorem constant_thresholds : ConstantThresholds := fun _ _ gap => (reducesTo_entropyDifference gap).inSZK entropyDifference_inSZK

theorem completeness : Completeness := fun α β gap pos lt _ _ _ =>
  ⟨fun h => h.polarizable.reducesTo pos gap lt, fun h => h.inSZK (constant_thresholds α β gap)⟩

theorem constant_polarization : ConstantPolarization := fun _ _ gap =>
  (reducesTo_entropyDifference gap).polarizable entropyDifference_polarizable

end StatisticalDifference
