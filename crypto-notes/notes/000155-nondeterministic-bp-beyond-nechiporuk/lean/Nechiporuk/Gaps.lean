import Nechiporuk.PathsAndTriangles
import Nechiporuk.Gaps.SmallPrograms

/-!
# Gaps between the models (Corollary 8.3)

Each gap sets a program of linear size against a lower bound of Theorem 8.1. Part (b), on connectivity, is in
`Connectivity.lean`.
-/

namespace Nechiporuk

open Filter Real

/-! ## Theorem 8.1 in terms of the number of variables -/

private theorem numVariables_layers {k : ℕ} (f : BooleanFunction (Fin 3 × Fin k × Fin k)) : numVariables f = 3 * k ^ 2 := by
  simp [numVariables, sq]

/-- With O(k²) variables, both bounds of Theorem 8.1 are Ω(n^(5/4)). -/
private theorem five_quarters {k n : ℕ} (large : 16 ≤ k) (few : n ≤ 3 * k ^ 2) :
    1 / 200 * (n : ℝ) ^ (5 / 4 : ℝ) ≤ k * (0.27 * (k : ℝ) ^ (3 / 2 : ℝ) - 1) ∧
    1 / 200 * (n : ℝ) ^ (5 / 4 : ℝ) ≤ k * (0.27 * ((k : ℝ) ^ 2 - k - 1) / √k - 1) := by
  obtain ⟨s, four, square⟩ : ∃ s : ℝ, 4 ≤ s ∧ k = s ^ 2 :=
    ⟨√k, le_sqrt_of_sq_le (by exact_mod_cast large), (sq_sqrt k.cast_nonneg).symm⟩
  have pos : 0 < s := by linarith
  replace few : (n : ℝ) ≤ 3 * (s ^ 2) ^ 2 := by rw [← square]; exact_mod_cast few
  have left : (n : ℝ) ^ (5 / 4 : ℝ) ≤ (2 * s) ^ 5 :=
    calc _ ≤ ((2 * s) ^ 4) ^ (5 / 4 : ℝ) := rpow_le_rpow n.cast_nonneg (by linarith [pow_pos pos 4]) (by norm_num)
      _ = _ := by rw [← rpow_natCast, ← rpow_mul (by positivity), ← rpow_natCast]; norm_num
  have first : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by rw [← rpow_natCast, ← rpow_mul pos.le, ← rpow_natCast]; norm_num
  have second (a : ℝ) : s ^ 2 * (a / s - 1) = s * a - s ^ 2 := by field_simp
  have grows (i : ℕ) : s ^ i * 4 ≤ s ^ i * s := by gcongr
  rw [square, sqrt_sq pos.le, first, second]
  constructor <;> linarith [grows 1, grows 2, grows 3, grows 4]

/-! ## The upper bounds -/

theorem NBP_somePath_le (k : ℕ) : NBP (somePath k) ≤ numVariables (somePath k) := by
  obtain ⟨G, acyclic, size, count⟩ := exists_program_layeredPaths k
  refine (NBP_le acyclic fun x => ?_).trans (numVariables_layers _ ▸ size)
  rw [G.accepts_iff_pathCount_ne_zero (G.acyclic_subgraph acyclic x), count, somePath, Nat.pos_iff_ne_zero]

theorem ParityBP_oddPaths_le (k : ℕ) : ParityBP (oddPaths k) ≤ numVariables (oddPaths k) := by
  obtain ⟨G, acyclic, size, count⟩ := exists_program_layeredPaths k
  exact (ParityBP_le acyclic fun x => by rw [count, oddPaths]).trans (numVariables_layers _ ▸ size)

theorem SP_feasibleSystem_le (k : ℕ) : SP (ZMod 2) (feasibleSystem k) ≤ 2 * numVariables (feasibleSystem k) :=
  (SP_le _ Systems.spanProgram_accepts).trans_eq (Systems.size_spanProgram k)

/-! ## The gaps -/

/-- **Corollary 8.3(a).** -/
theorem span_programs_help : SpanProgramsHelp := by
  refine ⟨1 / 200, by norm_num, 2, (eventually_ge_atTop 16).mono fun k large K _ => ?_⟩
  have few : numVariables (feasibleSystem k) ≤ 3 * k ^ 2 :=
    calc _ = 2 * k * (k + 1) := by simp [numVariables]
      _ ≤ _ := by linarith [Nat.mul_le_mul_left k large]
  exact ⟨by exact_mod_cast SP_feasibleSystem_le k, (five_quarters large few).1.trans le_AP_feasibleSystem⟩

/-- **Corollary 8.3(c), (d), (e).** -/
theorem gaps_between_models : GapsBetweenModels := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ⟨1 / 200, by norm_num, 1, (eventually_ge_atTop 16).mono fun k large => ?_⟩
  · -- A nondeterministic program is an arithmetic program over ℚ.
    refine ⟨by simpa using NBP_somePath_le k, (five_quarters large (numVariables_layers _).le).1.trans ?_⟩
    exact le_AP_noPath.trans (Nat.cast_le.2 (AP_rat_le_NBP _))
  · -- A parity program is an arithmetic program over F₂, and can be complemented.
    refine ⟨by simpa using NBP_somePath_le k, (five_quarters large (numVariables_layers _).le).1.trans ?_⟩
    exact le_AP_noPath.trans_eq (congrArg _ ((AP_two_eq_ParityBP _).trans (ParityBP_compl _)))
  · exact ⟨by simpa using ParityBP_oddPaths_le k, (five_quarters large (numVariables_layers _).le).2.trans le_NBP_oddPaths⟩

end Nechiporuk
