import LogDepthKeys.Security.Iteration
import Shared.LinearAlgebra.GrowthTactic

/-!
# The hierarchy collapses upwards (Section 2.1, Lemma 9.3)

Suppose that depth `log^(1+c) n` can be flattened to `O(log n)`. Then `log^c n` rounds of a map of logarithmic depth
have logarithmic depth again. After a constant number of such passes, so do as many rounds as any circuit in `NC` needs.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter

/-- Every function with a circuit of size `2 ^ v` and depth `v ^ e` has depth `D`. -/
def Flattens (e : ℝ) (v D : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : (ι → F2) → F2), HasCircuit g (2 ^ v) ((v : ℝ) ^ e) → HasDepth (coords ι) D g

/-- `NCᵉ ⊆ NC¹`, with one constant for all functions. -/
def Collapses (e : ℝ) : Prop := ∃ K : ℕ, ∀ᶠ v in atTop, Flattens e v (K * v)

/-- On about `2 ^ v` bits, `t v` rounds of any map of depth 1 have depth `O(v)`. -/
def ShallowRounds (t : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, ∀ᶠ v in atTop, ∀ round : Str (2 ^ (v + 2)) → Str (2 ^ (v + 2)),
    (∀ w, HasDepth (coords _) 1 (round · w)) → ∀ w, HasDepth (coords _) (K * v) (round^[t v] · w)

variable {c : ℝ}

/-- One pass of flattening. -/
theorem ShallowRounds.mul {t : ℕ → ℕ} (h : ShallowRounds t) (hc : 0 < c) (collapse : Collapses (1 + c)) :
    ShallowRounds fun v => t v * ⌈(v : ℝ) ^ c⌉₊ := by
  obtain ⟨a, slice⟩ := h
  obtain ⟨K, flat⟩ := collapse
  have few : ∀ᶠ v : ℕ in atTop, 4 * (⌈(v : ℝ) ^ c⌉₊ + 1) ≤ 2 ^ v := by growth
  have larger (v : ℕ) : v ≤ (2 * a + 2) * v := Nat.le_mul_of_pos_left v (by omega)
  refine ⟨K * (2 * a + 2), ?_⟩
  filter_upwards [slice, few, (tendsto_atTop_mono larger tendsto_id).eventually flat, eventually_ge_atTop 1]
    with v slice few flat hv round hround w
  rw [mul_assoc, Function.iterate_mul]
  refine flat _ _ ((HasDepth.hasCircuit_iterate (slice round hround) _ w).mono ?_ ?_)
  · rw [Fintype.card_fin]
    calc _ ≤ 2 ^ (v + 2) * 2 ^ (a * v) + _ := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) _
      _ = 4 * (⌈(v : ℝ) ^ c⌉₊ + 1) * 2 ^ ((a + 1) * v) := by ring
      _ ≤ 2 ^ v * 2 ^ ((2 * a + 1) * v) := by gcongr <;> omega
      _ = _ := by ring
  · have slices : (⌈(v : ℝ) ^ c⌉₊ : ℝ) ≤ 2 * (v : ℝ) ^ c :=
      Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_rpow (Nat.one_le_cast.2 hv) hc.le))
    rw [Real.rpow_one_add' (Nat.cast_nonneg _) (by positivity), Nat.cast_mul]
    calc _ ≤ 2 * (v : ℝ) ^ c * (a * v : ℕ) := by gcongr
      _ = (2 * a * v : ℕ) * (v : ℝ) ^ c := by push_cast; ring
      _ ≤ _ := mul_le_mul (Nat.cast_le.2 (Nat.mul_le_mul_right v (by omega)))
        (Real.rpow_le_rpow v.cast_nonneg (Nat.cast_le.2 (larger v)) hc.le) (by positivity) (by positivity)

/-- **Lemma 9.3.** -/
theorem Collapses.all {e : ℝ} (collapse : Collapses e) (he : 1 < e) (e' : ℝ) : Collapses e' := by
  obtain ⟨c, hc, rfl⟩ : ∃ c > 0, e = 1 + c := ⟨e - 1, by linarith, by ring⟩
  have passes (j : ℕ) : ShallowRounds fun v => ⌈(v : ℝ) ^ c⌉₊ ^ j := by
    induction j with
    | zero => exact ⟨1, (eventually_ge_atTop 1).mono fun v hv _ h w => (h w).mono (by omega)⟩
    | succ j ih => exact ih.mul hc collapse
  obtain ⟨j, hj⟩ := exists_nat_ge (e' / c)
  refine (passes j).imp fun K shallow => ?_
  filter_upwards [shallow, eventually_ge_atTop 1] with v shallow hv ι _ g hg
  let out : Fin (2 ^ (v + 2)) := ⟨0, Nat.two_pow_pos _⟩
  obtain ⟨round, start, hround, computes⟩ :=
    hg.exists_iterate (by have := Nat.two_pow_pos v; rw [Fintype.card_fin, pow_add]; omega) out
  have enough : (v : ℝ) ^ e' ≤ (⌈(v : ℝ) ^ c⌉₊ ^ j : ℕ) :=
    calc _ ≤ (v : ℝ) ^ (c * j) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hv) ((div_le_iff₀' hc).1 hj)
      _ = ((v : ℝ) ^ c) ^ j := by rw [Real.rpow_mul v.cast_nonneg, Real.rpow_natCast]
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) j
  refine (((shallow round hround out).apply (e := 0) fun w => ?_).congr (computes _ enough)).mono (by omega)
  cases start w
  exacts [.coord _, .const _]

end LogDepthKeys
