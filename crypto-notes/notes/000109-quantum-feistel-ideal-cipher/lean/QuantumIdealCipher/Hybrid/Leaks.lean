import QuantumIdealCipher.Hybrid.Families

/-! # Errors that leak out and back

A unitary `Ψ` turns the state of the real world into that of the ideal world. One query keeps this true up to `ε`, but
only on the good part of the real state, and it lets an amplitude `η` leak out of the good part. The bad part may leak
back in, and nothing is known about the piece that does. But a piece that returns is no longer bad, so it is paid for
only once. After `q` queries the error is therefore `O(q ε + q^(3/2) η)`, and not `O(q ε + q² η)`.

This is the last step of Section 14 of the paper. Here it serves the main theorem as well. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {ε η : ℝ}

/-- How one query may change the length `bad` of the bad part of the real state, and the `distance` from the ideal state
to the image of the good part. Of the bad part, a piece of length `back` becomes good and one of length `stays` stays
bad. -/
inductive Leaks (ε η bad distance bad' distance' : ℝ) : Prop
  | intro (back stays : ℝ) (nonneg : 0 ≤ stays) (split : back ^ 2 + stays ^ 2 = bad ^ 2) (bad_le : bad' ≤ stays + η)
      (distance_le : distance' ≤ distance + ε + η + back)

/-- **One query**, from the real state `ψ` and the ideal state `χ`. -/
theorem leaks_of_square {ψ : J → Ket ι} (χ : J → Ket ι) {good good' real ideal : J → Op ι} {Ψ : Op ι}
    (hΨ : IsUnitary Ψ) (hgood : ∀ j, IsStarProjection (good' j)) (hreal : ∀ j, IsUnitary (real j))
    (hideal : ∀ j, IsUnitary (ideal j))
    (square : familyNorm (fun j => ideal j *ᵥ Ψ *ᵥ good j *ᵥ ψ j - Ψ *ᵥ real j *ᵥ good j *ᵥ ψ j) ≤ ε)
    (leak : familyNorm (fun j => real j *ᵥ good j *ᵥ ψ j - good' j *ᵥ real j *ᵥ good j *ᵥ ψ j) ≤ η) :
    Leaks ε η (familyNorm fun j => ψ j - good j *ᵥ ψ j) (familyNorm fun j => χ j - Ψ *ᵥ good j *ᵥ ψ j)
      (familyNorm fun j => real j *ᵥ ψ j - good' j *ᵥ real j *ᵥ ψ j)
      (familyNorm fun j => ideal j *ᵥ χ j - Ψ *ᵥ good' j *ᵥ real j *ᵥ ψ j) := by
  let bad (j : J) := real j *ᵥ (ψ j - good j *ᵥ ψ j)
  let back (j : J) := good' j *ᵥ bad j
  let stays (j : J) := bad j - good' j *ᵥ bad j
  refine ⟨familyNorm back, familyNorm stays, familyNorm_nonneg _, ?_, ?_, ?_⟩
  · simp only [familyNorm_sq, back, stays, ← Finset.sum_add_distrib, normSq_projection_add (hgood _), bad,
      (hreal _).normSq_mulVec]
  · refine le_of_eq_of_le (congrArg familyNorm (funext fun j => ?_)) (familyNorm_add_le (f := stays) le_rfl leak)
    simp only [stays, bad, mulVec_sub]
    abel
  · -- The new difference consists of the old one, the error of the square, the leak and the piece that came back.
    have old := (familyNorm_mulVec hideal fun j => χ j - Ψ *ᵥ good j *ᵥ ψ j).le
    have returned := (familyNorm_mulVec (fun _ => hΨ) back).le
    rw [← familyNorm_mulVec fun _ => hΨ] at leak
    refine le_of_eq_of_le (congrArg familyNorm (funext fun j => ?_))
      (familyNorm_sub_le (familyNorm_add_le (familyNorm_add_le old square) leak) returned)
    simp only [back, bad, mulVec_sub]
    abel

namespace Leaks
variable {bad distance bad' distance' : ℝ}

theorem bad_le (h : Leaks ε η bad distance bad' distance') (hbad : 0 ≤ bad) : bad' ≤ bad + η := by
  obtain ⟨back, stays, nonneg, split, bad_le, -⟩ := h
  have : stays ≤ bad := (sq_le_sq₀ nonneg hbad).1 (by linarith [sq_nonneg back])
  linarith

/-- For any `t`, the potential `2 t distance + bad²` grows slowly. A piece that leaks back adds `2 t back - back²` to
it, which is at most `t²`. -/
theorem potential_le (h : Leaks ε η bad distance bad' distance') (hbad : 0 ≤ bad) (hbad' : 0 ≤ bad') (hη : 0 ≤ η)
    {t : ℝ} (ht : 0 ≤ t) :
    2 * t * distance' + bad' ^ 2 ≤ 2 * t * (distance + ε + η) + t ^ 2 + (bad + η) ^ 2 := by
  obtain ⟨back, stays, nonneg, split, bad_le, distance_le⟩ := h
  have smaller : stays ≤ bad := (sq_le_sq₀ nonneg hbad).1 (by linarith [sq_nonneg back])
  have bad_sq : bad' ^ 2 ≤ (stays + η) ^ 2 := pow_le_pow_left₀ hbad' bad_le 2
  linarith [mul_le_mul_of_nonneg_left distance_le ht, sq_nonneg (back - t), mul_le_mul_of_nonneg_left smaller hη]

end Leaks

/-- **All the queries.** -/
theorem le_of_leaks {bad distance : ℕ → ℝ} {q : ℕ} (hη : 0 < η) (nonneg : ∀ i, 0 ≤ bad i) (start : bad 0 = 0)
    (leaks : ∀ i < q, Leaks ε η (bad i) (distance i) (bad (i + 1)) (distance (i + 1))) :
    distance q + bad q ≤ distance 0 + q * ε + 2 * (q + 1) * (√(q + 1) * η) := by
  obtain ⟨t, ht⟩ : ∃ t, t = √(q + 1) * η := ⟨_, rfl⟩
  have large : η ≤ t := ht ▸ le_mul_of_one_le_left hη.le (Real.one_le_sqrt.2 (by simp))
  have pos : 0 < t := hη.trans_le large
  have invariant (i : ℕ) (hi : i ≤ q) : bad i ≤ i * η ∧
      2 * t * distance i + bad i ^ 2 ≤ 2 * t * (distance 0 + i * (ε + η)) + i * t ^ 2 + (i * η) ^ 2 := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      obtain ⟨small, potential⟩ := ih (by omega)
      have small' := (leaks i hi).bad_le (nonneg i)
      have potential' := (leaks i hi).potential_le (nonneg i) (nonneg _) hη.le pos.le
      push_cast
      exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left small hη.le]⟩
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have balanced : (q * η) ^ 2 ≤ q * t ^ 2 := by
    rw [ht, mul_pow _ η, mul_pow _ η, Real.sq_sqrt (by positivity)]
    linarith [mul_nonneg hq (sq_nonneg η)]
  rw [← ht]
  refine le_of_mul_le_mul_left ?_ pos
  linarith [(invariant q le_rfl).2, sq_nonneg (bad q - t), sq_nonneg t,
    mul_le_mul_of_nonneg_left large (mul_nonneg hq pos.le)]

end QuantumIdealCipher
