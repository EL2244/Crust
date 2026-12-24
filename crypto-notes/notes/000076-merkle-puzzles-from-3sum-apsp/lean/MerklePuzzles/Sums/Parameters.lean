import MerklePuzzles.Cost.Parameters

/-!
# Two parameters of the reduction for sums

The reduction has to compute the number of segments in an array, and the length of the strings in an instance of 3XOR.
-/

namespace MerklePuzzles.Sums
open Filter

variable [Scale] [Model]

/-- Arrays of length at least `6 N` can be made of `q ^ ν₀ ≈ N ^ (1 - σ)` segments of length `q ^ ν ≈ N ^ σ`. -/
theorem exists_segments {q ν : ℕ → ℕ} {σ : ℝ} [Param q] [Small q] [Param ν] [length : Grows (fun N => q N ^ ν N) σ]
    (base : ∀ N, 2 ≤ q N) (le : σ ≤ 1) (long : ∀ᶠ N in atTop, (scale N : ℝ) ^ σ ≤ (q N ^ ν N : ℕ)) :
    ∃ ν₀, Param ν₀ ∧ Small ν₀ ∧ Grows (fun N => q N ^ ν₀ N) (1 - σ) ∧ ∀ N, 6 * N ≤ q N ^ ν₀ N * q N ^ ν N := by
  have pos (N : ℕ) : 0 < q N ^ ν N := Nat.pow_pos (Nat.lt_of_lt_of_le two_pos (base N))
  have : Param fun N => q N ^ ν N := Param.pow length.poly
  have : Grows (fun N => N / q N ^ ν N) (1 - σ) := Grows.length.div_of_rpow_le le long
  have segments : Grows (fun N => 6 * (N / q N ^ ν N + 1)) (1 - σ) := .infer
  -- Round the number of segments up to a power of `q`.
  refine ⟨_, param_digitCount q (fun N => 6 * (N / q N ^ ν N + 1)) base, inferInstance, segments.round_up q,
    fun N => ?_⟩
  calc 6 * N ≤ 6 * (q N ^ ν N * (N / q N ^ ν N + 1)) := Nat.mul_le_mul_left 6 (Nat.lt_mul_div_succ N (pos N)).le
    _ = 6 * (N / q N ^ ν N + 1) * q N ^ ν N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (lt_pow_digitCount (base N) _).le

omit [Model] in
theorem clog_le_logScale (N : ℕ) : Nat.clog 2 N ≤ logScale N :=
  (Nat.clog_le_iff_le_pow one_lt_two).2 ((le_scale N).trans (scale_lt_two_pow N).le)

instance : Small fun N => Nat.clog 2 N := .of_le _ clog_le_logScale

/-- `⌈log N⌉` is the least number of bits that must be dropped from `N - 1` to leave zero. -/
instance : Param fun N => Nat.clog 2 N := by
  have test (N k : ℕ) : (N - 1) / 2 ^ k = 0 ↔ Nat.clog 2 N ≤ k := by
    have := Nat.two_pow_pos k
    rw [Nat.clog_le_iff_le_pow one_lt_two, Nat.div_eq_zero_iff]
    omega
  have drop : Local fun N (i : Fin (logScale N)) => (N - 1) / 2 ^ i.val :=
    Local.div_pow logScale Grows.length.poly (fun N _ => Nat.sub_le N 1) fun _ i => i.2.le
  exact .least logScale (fun N i => (N - 1) / 2 ^ i.val = 0) clog_le_logScale
    (fun N i => ⟨fun h => ⟨i, le_rfl, (test ..).2 h⟩, fun ⟨_, le, h⟩ => ((test ..).1 h).trans le⟩)
    (drop.eq (.param fun _ => 0))

end MerklePuzzles.Sums
