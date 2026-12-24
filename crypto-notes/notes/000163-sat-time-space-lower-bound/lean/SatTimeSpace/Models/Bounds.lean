import SatTimeSpace.Definitions.OtherModels
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.Limits
/-!
# Polylogarithmic factors cost arbitrarily little in the exponents
-/
namespace SatTimeSpace
open Filter Shared

variable {M : Model} {A B : Problem} {c c' ε ε' δ : ℝ}

theorem eventually_pow_le_two_rpow (K : ℕ) (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, (((l + 2) ^ K : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) ^ δ := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt (2 * K)
    (Real.one_lt_rpow one_lt_two hδ)).eventually (gt_mem_nhds one_pos), eventually_ge_atTop 2]
    with l small large
  rw [div_lt_one (by positivity)] at small
  have square : (l + 2) ^ K ≤ l ^ (2 * K) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) K
  calc (((l + 2) ^ K : ℕ) : ℝ) ≤ l ^ (2 * K) := by exact_mod_cast square
    _ ≤ (2 ^ δ) ^ l := small.le
    _ = _ := by simp [Real.rpow_pow_comm]

theorem eventually_polylog_le {f : ℕ → ℕ} (hf : PolylogBounded f) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (f n : ℝ) ≤ (n : ℝ) ^ δ := by
  obtain ⟨K, bound⟩ := polylogBounded_iff_le_pow.1 hf
  filter_upwards [(Nat.tendsto_log_atTop one_lt_two).eventually (eventually_pow_le_two_rpow K hδ),
    eventually_ge_atTop 1] with n small positive
  exact (Nat.cast_le.2 (bound n)).trans <| small.trans <|
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.pow_log_le_self 2 (by omega))) hδ.le

theorem Model.Solves.mono {T T' s s' : ℕ → ℝ} (h : M.Solves A T s) (time : ∀ᶠ n in atTop, T n ≤ T' n)
    (space : ∀ᶠ n in atTop, s n ≤ s' n) : M.Solves A T' s' := by
  obtain ⟨P, n₀, solves⟩ := h
  obtain ⟨n₁, more⟩ := eventually_atTop.1 (time.and space)
  refine ⟨P, n₀ + n₁, fun x b asked long => ?_⟩
  obtain ⟨t, u, ht, hu, answers⟩ := solves x b asked (by omega)
  obtain ⟨time, space⟩ := more x.length (by omega)
  exact ⟨t, u, ht.trans time, hu.trans space, answers⟩

theorem Model.SolvesIn.mono (h : M.SolvesIn A c ε) (hc : c ≤ c') (hε : ε ≤ ε') :
    M.SolvesIn A c' ε' := by
  refine Model.Solves.mono h ?_ ?_ <;> filter_upwards [eventually_ge_atTop 1] with n hn <;>
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ‹_›

theorem Model.SolvesIn.restrict (h : M.SolvesIn B c ε) (fewer : ∀ x b, A x b → B x b) :
    M.SolvesIn A c ε :=
  let ⟨P, n₀, solves⟩ := h
  ⟨P, n₀, fun x b asked => solves x b (fewer x b asked)⟩

end SatTimeSpace
