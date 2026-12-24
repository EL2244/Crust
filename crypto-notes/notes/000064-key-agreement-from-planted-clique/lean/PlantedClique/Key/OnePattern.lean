import PlantedClique.Key.Decoys
import PlantedClique.Protocol
import PlantedClique.Security

/-!
# The key bit of one pattern (Proposition 12.2)

A real run has correlated signs (`run_correlated`), what is small on null runs is small on real ones (`real_runs`), and
a null run on a hard pattern hides Bob's sign (`null_runs`). With the decoys, this gives a key bit on which the parties
agree for every pattern, and which Eve can hardly guess if the pattern is hard.
-/

noncomputable section

namespace PlantedClique.Params

/-- **Construction 12.1,** with `m` blocks of m¹⁴ runs each. -/
def patternBit (L : Params) (H : Pattern L.v) := keyBit (L.run H) L.m (L.m ^ 14 - 1)

/-- **Proposition 12.2(a).** The parties nearly always have the same bit. -/
theorem patternBit_correct (L : Params) (H : Pattern L.v) :
    ((L.patternBit H).pr fun o => o.2.1 ≠ o.2.2) ≤ Real.exp (-(√L.m / 2)) := by
  refine (keyBit_error (by positivity) (L.run_correlated H)).trans_eq ?_
  rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _), mul_one_div, Real.div_sqrt]

/-- **Proposition 12.2(b).** There is an absolute constant `c₀` such that, if the pattern is `(C + c₀)`-hard, then no
test of size `m ^ C` on the transcript has a correlation above `1 / m` with Bob's key bit. -/
theorem patternBit_hidden (assumption : PlantedCliqueAssumption) : ∃ c₀ : ℕ, ∀ v C, ∀ᶠ L in large, L.v = v →
    ∀ H : Pattern L.v, H.IsHard (C + c₀) L.m → SignIsHidden (L.m ^ C) (1 / L.m) (withBobsSign (L.patternBit H)) := by
  obtain ⟨c₀, null⟩ := null_runs assumption
  refine ⟨c₀, fun v C => ?_⟩
  filter_upwards [real_runs assumption v (C + 1), null v C] with L real null nodes H hard
  have size : 4 * L.m ^ C + 2 ≤ L.m ^ (C + 1) := le_trans (by omega) (L.size_le C)
  refine (keyBit_hidden ((real nodes H).mono size le_rfl le_rfl) (sq_nonneg _) (null nodes H hard)).mono le_rfl ?_
  -- In each of the `m` blocks, the real run gives away about m² / √(m¹⁴), and each of the m¹⁴ signs gives away m⁻²⁰.
  have runs : ((L.m ^ 14 - 1 : ℕ) : ℝ) + 1 = L.m ^ 14 := by exact_mod_cast Nat.sub_add_cancel (Nat.pow_pos L.m_pos)
  have root : √((L.m : ℝ) ^ 14) = L.m ^ 7 := by rw [show 14 = 7 * 2 from rfl, pow_mul, Real.sqrt_sq (by positivity)]
  calc _ = (L.m * (2 * (L.m ^ 2 / L.m ^ 7 + 1 / L.m ^ 10) + L.m ^ 14 * (1 / L.m ^ 20)) : ℝ) := by rw [runs, root]
    _ ≤ 1 / (L.m : ℝ) ^ 1 := by crude
    _ = _ := by rw [pow_one]

end PlantedClique.Params
