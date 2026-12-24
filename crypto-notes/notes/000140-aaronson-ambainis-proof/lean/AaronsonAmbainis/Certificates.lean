import AaronsonAmbainis.Certificates.Switches
import AaronsonAmbainis.Statements.ProductSpaces
import Shared.Probability.Duality.Farkas

/-!
# Fractional certificates from low degree

Section 4.2 of the paper. By duality, only a fractional packing of changes with a large total gain could force the weights at
`x` to be large. A long list of changes imitates such a packing, and `Certificates/Switches.lean` bounds the gain of a list. We get
the list by rounding, where the paper takes a rational optimum.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset Certificates
open scoped Real

variable {Ω : ProductSpace} {f : Ω → ℝ} {d : ℕ}

/-- Take each change `z` of `x` with the multiplicity `m z`, so that no coordinate is touched more than once in total.
Then the total gain is at most `π² d² / 4`. -/
theorem fractional_gain_le (degree : DegreeAtMost d f) (bounded : ∀ x, f x ∈ Set.Icc 0 1) (x : Ω) (m : Ω → ℝ)
    (nonneg : ∀ z, 0 ≤ m z) (packing : ∀ i, ∑ z : Ω, (if x i = z i then 0 else 1) * m z ≤ 1) :
    ∑ z, (f z - f x) * m z ≤ π ^ 2 * d ^ 2 / 4 := by
  -- Scale the multiplicities by `M` and round them down. This loses at most `1` for each point.
  have rounded (D : ℕ) (pos : 1 ≤ D) (M : ℝ) (hM : M = (2 * D / π) ^ 2) :
      M * ∑ z, (f z - f x) * m z ≤ (d * D) ^ 2 + Fintype.card Ω := by
    have M_nonneg : 0 ≤ M := hM ▸ sq_nonneg _
    have floor_le (z) : ⌊M * m z⌋₊ ≤ M * m z := Nat.floor_le (mul_nonneg M_nonneg (nonneg z))
    have sum_list (φ : Ω → ℝ) : ∑ j : Σ z, Fin ⌊M * m z⌋₊, φ j.1 = ∑ z, ⌊M * m z⌋₊ * φ z := by
      simp [Fintype.sum_sigma]
    have list := sum_overlapping_gains_le degree bounded pos x (fun j : Σ z, Fin ⌊M * m z⌋₊ => j.1) fun i => by
      rw [sum_list fun z => if x i = z i then 0 else 1, ← hM]
      refine le_trans ?_ (mul_le_of_le_one_right M_nonneg (packing i))
      rw [mul_sum]
      exact sum_le_sum fun z _ => by split_ifs <;> simp [floor_le]
    rw [sum_list fun z => f z - f x] at list
    calc M * ∑ z, (f z - f x) * m z ≤ ∑ z, (⌊M * m z⌋₊ * (f z - f x) + 1) := by
          rw [mul_sum]
          exact sum_le_sum fun z _ => by
            nlinarith [floor_le z, Nat.lt_floor_add_one (M * m z), (bounded z).2, (bounded x).1]
      _ ≤ _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_one]; linarith
  -- For large `D` the loss is negligible.
  by_contra! large
  set gain := ∑ z, (f z - f x) * m z
  have excess : 0 < 4 / π ^ 2 * (gain - π ^ 2 * d ^ 2 / 4) := mul_pos (by positivity) (sub_pos.2 large)
  obtain ⟨D, hD⟩ := exists_nat_gt (Fintype.card Ω / (4 / π ^ 2 * (gain - π ^ 2 * d ^ 2 / 4)))
  refine ((div_lt_iff₀ excess).1 hD).not_ge ?_
  calc D * (4 / π ^ 2 * (gain - π ^ 2 * d ^ 2 / 4))
      ≤ (D + 1 : ℕ) ^ 2 * (4 / π ^ 2 * (gain - π ^ 2 * d ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right (by push_cast; nlinarith [D.cast_nonneg (α := ℝ)]) excess.le
    _ = (2 * (D + 1 : ℕ) / π) ^ 2 * gain - (d * (D + 1 : ℕ)) ^ 2 := by field_simp; ring
    _ ≤ Fintype.card Ω := sub_le_iff_le_add'.2 (rounded (D + 1) D.succ_pos _ rfl)

/-- Every input has weights of sum at most `π² d² / 4` that bound how far a change can raise `f`. -/
theorem exists_rise_weights (degree : DegreeAtMost d f) (bounded : ∀ x, f x ∈ Set.Icc 0 1) (x : Ω) :
    ∃ w : Ω.Coord → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ π ^ 2 * d ^ 2 / 4 ∧ ∀ z, f z - f x ≤ changedWeight w x z := by
  -- The weights are a solution of the linear program that is dual to the packing.
  obtain ⟨w, nonneg, covers, total⟩ := farkas_implied_nonneg (.of fun i (z : Ω) => if x i = z i then 0 else 1) 1
    (fun z => f z - f x) (π ^ 2 * d ^ 2 / 4) ⟨0, le_rfl, fun i => by simp⟩ (fractional_gain_le degree bounded x)
  exact ⟨w, nonneg, by simpa [dotProduct] using total,
    fun z => by simpa [Matrix.vecMul, dotProduct, changedWeight] using covers z⟩

/-- **Lemma 4.2.** Add the weights for rises of `f` to those for rises of `1 - f`. -/
theorem certificate_from_degree : CertificateFromDegree := by
  intro Ω f d degree bounded
  choose up up_nonneg up_total rise using exists_rise_weights degree bounded
  choose down down_nonneg down_total fall using exists_rise_weights (degree.const_sub 1)
    fun x => ⟨sub_nonneg.2 (bounded x).2, sub_le_self 1 (bounded x).1⟩
  refine ⟨fun x i => up x i + down x i, ⟨fun x i => add_nonneg (up_nonneg x i) (down_nonneg x i), fun x => ?_⟩,
    fun x z => abs_sub_le_iff.2 ⟨(rise x z).trans ?_, (le_of_eq (by ring)).trans ((fall x z).trans ?_)⟩⟩
  · rw [sum_add_distrib]
    linarith [up_total x, down_total x]
  · exact sum_le_sum fun i _ => by split_ifs <;> simp [down_nonneg]
  · exact sum_le_sum fun i _ => by split_ifs <;> simp [up_nonneg]

end AaronsonAmbainis
