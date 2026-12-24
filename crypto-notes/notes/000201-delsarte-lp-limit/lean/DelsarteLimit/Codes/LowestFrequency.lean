import DelsarteLimit.Codes.Centres

/-! # The lowest frequency (Theorem 13.1, Step 4)

Let `ω = e^(2 π i / p)`, and let `M` be the operator with kernel `ω^(u v)` on the functions of one bit of mean `ρ`. The
absolute value of the kernel of `√(M M*)` majorizes `ω^(u v)`. It has mean less than `1`, and its diagonal entries
hardly exceed `1` when `ω` is close to `1`.

The paper reasons with singular values. Since `M` is a `2 × 2` matrix, we can write everything down:
`|det M| = ρ (1 - ρ) |ω - 1|` and `√(M M*) = (M M* + |det M|) / c`, where `c² = 1 + 2 |det M|`. -/

open Finset ComplexConjugate

namespace DelsarteLimit

variable {ρ c : ℝ} {ω : ℂ}

/-- The kernel `ω^(u v)` of `M`. -/
def powerKernel (ω : ℂ) (u v : Bool) : ℂ := if u && v then ω else 1

/-- The absolute value of the kernel of `M M* + |det M|`. -/
noncomputable def rootKernel (ρ : ℝ) (ω : ℂ) : Bool → Bool → ℝ
  | false, false => 1 + ρ * ‖ω - 1‖
  | true, true => 1 + (1 - ρ) * ‖ω - 1‖
  | _, _ => ‖1 - ρ + ρ * ω‖

/-- The kernel of `√(M M*)` majorizes that of `M`. The vectors come from a Cholesky factorization of `√(M M*)`. -/
theorem majorizes_rootKernel (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (hω : ‖ω‖ = 1) (ne : ω ≠ 1) (c_pos : 0 < c)
    (hc : c ^ 2 = 1 + 2 * ρ * (1 - ρ) * ‖ω - 1‖) :
    Majorizes (fun u v => rootKernel ρ ω u v / c) (powerKernel ω) := by
  obtain ⟨ρ_pos, half⟩ := hρ
  have ρ_lt : 0 < 1 - ρ := by linarith
  obtain ⟨s, hs⟩ : ∃ s, ‖ω - 1‖ = s := ⟨_, rfl⟩
  have s_pos : 0 < s := hs ▸ norm_pos_iff.2 (sub_ne_zero.2 ne)
  obtain ⟨ω', hω'⟩ : ∃ ω', conj ω = ω' := ⟨_, rfl⟩
  -- Everything below is algebra with these three relations.
  have unit : ω * ω' = 1 := by simp [← hω', Complex.mul_conj', hω]
  have chord : (ω - 1) * (ω' - 1) = s ^ 2 := by rw [← hs, ← Complex.mul_conj', map_sub, map_one, hω']
  have root : (c : ℂ) ^ 2 = 1 + 2 * ρ * (1 - ρ) * s := by rw [← hs]; exact_mod_cast hc
  let scale := (c * ((1 + ρ * s) * s))⁻¹
  -- `H` is the kernel of `M M* + |det M|`.
  let H : Bool → Bool → ℂ := fun u v => bif u then (bif v then (1 + (1 - ρ) * s : ℝ) else 1 - ρ + ρ * ω)
    else bif v then conj (1 - ρ + ρ * ω) else (1 + ρ * s : ℝ)
  have norm_H (u v : Bool) : ‖H u v‖ = rootKernel ρ ω u v := by
    cases u <;> cases v <;>
      simp only [H, rootKernel, Bool.cond_true, Bool.cond_false, Complex.norm_conj, Complex.norm_real, hs] <;>
      exact Real.norm_of_nonneg (by positivity)
  let w (k : Bool) : ℝ := bif k then scale else scale * s
  -- It is enough that the inner products within each family are `H / c`.
  have gram (a : Bool → Bool → ℂ)
      (h : ∀ u v, a true u * conj (a true v) + s * (a false u * conj (a false v)) = (1 + ρ * s) * s * H u v)
      (u v : Bool) : ‖∑ k, w k * a k u * conj (a k v)‖ ≤ rootKernel ρ ω u v / c := by
    have e : ∑ k, w k * a k u * conj (a k v) = (scale * ((1 + ρ * s) * s) : ℝ) * H u v := by
      simp only [Fintype.sum_bool, w, Bool.cond_true, Bool.cond_false]
      generalize scale = t
      push_cast
      linear_combination t * h u v
    have inv : scale * ((1 + ρ * s) * s) = c⁻¹ := by simp only [scale]; field_simp
    rw [e, inv, norm_mul, norm_H, Complex.norm_of_nonneg (by positivity), inv_mul_eq_div]
  -- These are the two families of vectors. We check that they pair to `ω^(u v)`, and then their inner products.
  refine ⟨Bool, inferInstance, w,
    fun k u => bif k then (bif u then c * s else 0) else bif u then 1 - ρ + ρ * ω else 1 + ρ * s,
    fun k v => bif k then (1 + ρ * s) * (bif v then ω else 1) - (1 - ρ + ρ * ω) else c,
    ?_, ?_, gram _ ?_, gram _ ?_⟩
  · intro k
    cases k <;> simp only [w, scale, Bool.cond_true, Bool.cond_false] <;> positivity
  · have inv : (scale : ℂ) * (c * ((1 + ρ * s) * s)) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (by positivity : c * ((1 + ρ * s) * s) ≠ 0)
    intro u v
    simp only [powerKernel, Fintype.sum_bool, w, Bool.cond_true, Bool.cond_false]
    generalize scale = t at inv
    cases u <;> cases v <;> simp
    iterate 3 linear_combination -inv
    linear_combination -ω * inv
  all_goals
    intro u v
    cases u <;> cases v <;>
      simp only [H, Bool.cond_true, Bool.cond_false, map_add, map_sub, map_mul, map_one, map_zero, Complex.conj_ofReal, hω'] <;>
      push_cast <;> clear * - unit chord root <;> grind

/-- The mean of `ω^u` lies strictly inside the unit circle. -/
theorem norm_mean_power_le (hω : ‖ω‖ = 1) (ρ : ℝ) : ‖1 - ρ + ρ * ω‖ ≤ 1 - ρ * (1 - ρ) * ‖ω - 1‖ ^ 2 / 2 := by
  have square : ‖1 - ρ + ρ * ω‖ ^ 2 = 1 - ρ * (1 - ρ) * ‖ω - 1‖ ^ 2 := by
    have unit : ω * conj ω = 1 := by simp [Complex.mul_conj', hω]
    apply Complex.ofReal_injective
    push_cast
    simp only [← Complex.mul_conj', map_add, map_sub, map_mul, map_one, Complex.conj_ofReal]
    linear_combination ρ * unit
  linarith [sq_nonneg (‖1 - ρ + ρ * ω‖ - 1)]

/-- The kernel has mean less than `1` because `M` has rank `2`. -/
theorem contracting_rootKernel (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (hω : ‖ω‖ = 1) (ne : ω ≠ 1) (one_le : 1 ≤ c)
    (hc : c ^ 2 = 1 + 2 * ρ * (1 - ρ) * ‖ω - 1‖) : Contracting ρ fun u v => rootKernel ρ ω u v / c := by
  have c_pos : 0 < c := by linarith
  have variance : 0 < ρ * (1 - ρ) := mul_pos hρ.1 (by linarith [hρ.2])
  obtain ⟨D, hD⟩ : ∃ D, D = ρ * (1 - ρ) * ‖ω - 1‖ := ⟨_, rfl⟩
  have rank : 0 < D := hD ▸ mul_pos variance (norm_pos_iff.2 (sub_ne_zero.2 ne))
  have unequal : unequalPart (weighted ρ fun u v => rootKernel ρ ω u v / c) =
      2 * (ρ * (1 - ρ) * ‖1 - ρ + ρ * ω‖) / c := by
    simp [unequalPart, weighted, bitMass, rootKernel]; ring
  have equal : equalPart (weighted ρ fun u v => rootKernel ρ ω u v / c) = (1 - 2 * ρ * (1 - ρ) + D) / c := by
    simp [equalPart, weighted, bitMass, rootKernel, hD]; ring
  -- With `D = |det M|`, the mean is at most `(1 + D - D²) / c`, while `c ≥ 1 + D - D² / 2`.
  have off : ρ * (1 - ρ) * ‖1 - ρ + ρ * ω‖ ≤ ρ * (1 - ρ) - D ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left (norm_mean_power_le hω ρ) variance.le).trans_eq (by rw [hD]; ring)
  have near : (c - 1) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [sq_nonneg (c - 1)]) 2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [unequal]
    exact div_nonneg (mul_nonneg zero_le_two (mul_nonneg variance.le (norm_nonneg _))) c_pos.le
  · rw [unequal, equal]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (1 - 2 * ρ), sq_nonneg D]) c_pos.le
  · rw [kernelMean, unequal, equal, ← add_div, div_lt_one c_pos]
    linarith [pow_pos rank 2]

/-- The paper's kernel `G`, which bounds the bias at the lowest frequency by a sum of positive terms. -/
theorem exists_lowest_kernel (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (hω : ‖ω‖ = 1) (ne : ω ≠ 1) :
    ∃ G, Majorizes G (powerKernel ω) ∧ Contracting ρ G ∧ ∀ u, G u u ≤ 1 + ‖ω - 1‖ := by
  have ρ_pos := hρ.1
  have ρ_lt : 0 < 1 - ρ := by linarith [hρ.2]
  have chord := norm_nonneg (ω - 1)
  have det : 0 ≤ ρ * (1 - ρ) * ‖ω - 1‖ := by positivity
  obtain ⟨c, c_pos, hc⟩ : ∃ c > 0, c ^ 2 = 1 + 2 * ρ * (1 - ρ) * ‖ω - 1‖ :=
    ⟨_, Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  have one_le : 1 ≤ c := le_of_pow_le_pow_left₀ two_ne_zero c_pos.le (by linarith)
  refine ⟨_, majorizes_rootKernel hρ hω ne c_pos hc, contracting_rootKernel hρ hω ne one_le hc, fun u => ?_⟩
  refine (div_le_self ?_ one_le).trans ?_ <;> cases u <;> simp only [rootKernel] <;>
    linarith [mul_nonneg ρ_pos.le chord, mul_nonneg ρ_lt.le chord]

end DelsarteLimit
