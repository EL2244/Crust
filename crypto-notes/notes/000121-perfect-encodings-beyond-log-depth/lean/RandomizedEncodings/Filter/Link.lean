import RandomizedEncodings.Sums.Functionals
import RandomizedEncodings.Calls.Rules
import RandomizedEncodings.Stacking.LongSums
import RandomizedEncodings.Filter.Parameters
import RandomizedEncodings.Filter.Symbols

/-!
# A link from the middle coefficient to sums along lines (Corollary 10.6)

A bit of the middle coefficient is a long sum of bits of values. The filter gives a family that represents these with a
loss polynomial in `m`, so Proposition 8.3 replaces a key for the long sum by labels of symbols at a polynomial rate.
There are too many symbols to go on with, so we split each into its sums along lines, which come from a short list. Most
of the rate is due to this split.
-/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset MvPolynomial PowerFilter

section
variable {F K Y : Type} [Field F] [Fintype F] [Field K] [Algebra F K] {m : ℕ}

theorem PowerFilter.isPointSum_lineSum (Φ : PowerFilter F) {L : ℕ} (hL : Fintype.card F ≤ L) (e : ℕ) (γ : F)
    (y : Φ.Line) (a b : Option (Fin m) → F) : IsPointSum (K := K) L fun H => γ • Φ.lineSum (padded e H) y a b :=
  ⟨F, univ, fun t => algebraMap F K (γ * Φ.weight y t * (a + t • b) none ^ e),
    fun t i => algebraMap F K ((a + t • b) (some i)), hL, fun H => by
      simp only [lineSum, padded, Algebra.smul_def (A := K), mul_sum, map_mul, map_pow, mul_assoc]⟩

theorem PowerFilter.middle_mem_span {b : ℕ} (hb : b - 1 < Fintype.card F) (e : ℕ) (χ : K →+ F2)
    {H : Y → MvPolynomial (Fin m) K} (hH : ∀ y, (H y).totalDegree < Fintype.card F) :
    (fun y => χ (middle b (H y))) ∈
      Submodule.span F2 (Set.range fun (i : F × (Option (Fin m) → F)) y => χ (i.1 • padded e (H y) i.2)) := by
  obtain ⟨w, hw⟩ := exists_coeff_eq_sum_padded (F := F) (K := K)
    (Finsupp.equivFunOnFinite.symm fun _ : Fin m => b - 1) fun _ => hb
  have sum : (fun y => χ (middle b (H y))) = ∑ x, fun y => χ (w x • padded e (H y) fun i => i.elim 1 x) :=
    funext fun y => by rw [middle, hw e _ (hH y), map_sum, Finset.sum_apply]
  rw [sum]
  exact Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨(w x, _), rfl⟩

end

theorem PowerFilter.mul_pow_le_pow {c m : ℕ} (hm : c ≤ m) (i j : ℕ) (hc : 0 < c := by omega) (h : i < j := by omega) :
    c * m ^ i ≤ m ^ j :=
  (Nat.mul_le_mul_right _ hm).trans (pow_succ' m i ▸ Nat.pow_le_pow_right (hc.trans_le hm) h)

/-- The family of the filter, then Proposition 8.3, then the split into sums along lines. -/
theorem PowerFilter.link_to_line_sums : ∃ C ≥ 155, ∀ m ≥ C, ∀ (F K Y : Type) [Field F] [Fintype F] [CharP F 2] [Field K]
    [Algebra F K] (Φ : PowerFilter F) (χ : K →+ F2) (P : Y → (Option (Fin m) → F) → K),
    Fintype.card F = 2 ^ m ^ 2 → Φ.Selects (Fintype.card F - 1) →
    Φ.Within (m ^ 6) (m ^ 6) (m ^ 10) (2 ^ (25 * m * Nat.log 2 m ^ 2)) → (∀ y, IsForm F (Fintype.card F - 1) (P y)) →
    ∀ ψ ∈ Submodule.span F2 (Set.range fun (i : F × (Option (Fin m) → F)) y => χ (i.1 • P y i.2)),
      Link (m ^ C) (2 ^ (C * m * Nat.log 2 m ^ 2)) ψ
        (Set.range fun (i : F × Φ.Line × (Option (Fin m) → F) × (Option (Fin m) → F)) y =>
          χ (i.1 • Φ.lineSum (P y) i.2.1 i.2.2.1 i.2.2.2)) := by
  obtain ⟨C, longSums⟩ := link_of_mem_span
  refine ⟨C + 155, by omega, fun m hm F K Y _ _ _ _ _ Φ χ P hF selects size hP ψ hψ => ?_⟩
  have large : 155 ≤ m := by omega
  have hm₀ : 0 < m := by omega
  have hM : Fintype.card (Option (Fin m) → F) = 2 ^ (m ^ 2 * (m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, hF, ← pow_mul]
  obtain ⟨Ω, _, q, family, sums⟩ := selects.exists_family size hF hM.le hP χ
  have terms : Fintype.card (F × (Option (Fin m) → F)) ≤ 2 ^ m ^ 4 := by
    rw [Fintype.card_prod, hM, hF, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by
      linarith [mul_pow_le_pow large 2 4, mul_pow_le_pow large 3 4, Nat.zero_le (m ^ 4)])
  have rate : C * (m ^ 10 * (m ^ 2 * m ^ 2)) ^ 4 * (m ^ 4) ^ 2 ≤ m ^ 65 := by
    linarith [mul_pow_le_pow hm 64 65, Nat.zero_le (m ^ 64)]
  have length : m ^ 6 + m ^ 2 * (m + 1) * m ^ 6 + (m ^ 2 + m ^ 2) ≤ m ^ 10 := by
    linarith [mul_pow_le_pow large 2 10, mul_pow_le_pow large 6 10, mul_pow_le_pow large 8 10,
      mul_pow_le_pow large 9 10, Nat.zero_le (m ^ 10)]
  have toSymbols := longSums Y Ω _ _ _ (m ^ 4) q _ (Nat.succ_le_of_lt (by positivity))
    (Nat.succ_le_of_lt (by positivity)) (Nat.pow_pos hm₀) family terms ψ hψ
  obtain ⟨B, hB, batch, encoded⟩ := toSymbols.mono (Nat.mul_le_mul length rate) rate sums
  have depth : m ^ 10 * m ^ 65 + 3 * (25 * m * Nat.log 2 m ^ 2) ≤ m ^ (C + 155) := by
    refine le_trans ?_ (Nat.pow_le_pow_right hm₀ (show 76 ≤ C + 155 by omega))
    linarith [Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.log_lt_self 2 hm₀.ne').le 2),
      mul_pow_le_pow large 3 76, mul_pow_le_pow large 75 76, Nat.zero_le (m ^ 76)]
  have : Nonempty Φ.Line := selects.passes.nonempty_line size
  refine ⟨B, hB, batch.trans (Nat.pow_le_pow_right two_pos (by omega)),
    (encoded.split (Set.range_nonempty _)).mono ?_ depth (by omega)⟩
  have hL := Nat.log_pos one_lt_two (show 2 ≤ m by omega)
  rw [mul_right_comm]
  refine Nat.mul_le_mul_right B ((Nat.mul_le_mul_right _ (pow_le_two_pow_log (by omega) 65)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (by
    linarith [Nat.le_mul_of_pos_left (Nat.log 2 m) (Nat.mul_pos hm₀ hL), Nat.zero_le (C * m * Nat.log 2 m ^ 2)])

/-- **Corollary 10.6.** For homogeneous polynomials of degree up to `2 ^ m ^ 2` in `m` variables, there is a link of
rate `2 ^ O(m log² m)` from any bit of the middle coefficient to the same bit of the short sums in a fixed list `Λ`. -/
theorem link_of_middle : ∃ C : ℕ, ∀ m ≥ C, ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Finite K] [Algebra F K]
    [CharP K 2], Fintype.card F = 2 ^ m ^ 2 → ∀ b ≥ 1, m * b ≤ 2 ^ m ^ 2 →
    ∃ Λ : Finset (MvPolynomial (Fin m) K → K), #Λ ≤ 2 ^ (C * m ^ 3) ∧ (∀ φ ∈ Λ, IsPointSum (2 ^ (C * m ^ 2)) φ) ∧
      ∀ (Y : Type) (χ : K →+ F2) (H : Y → MvPolynomial (Fin m) K), (∀ y, (H y).IsHomogeneous (m * (b - 1))) →
        Link (m ^ C) (2 ^ (C * m * Nat.log 2 m ^ 2)) (fun y => χ (middle b (H y)))
          ((fun φ y => χ (φ (H y))) '' (Λ : Set (MvPolynomial (Fin m) K → K))) := by
  classical
  obtain ⟨C, hC, toLines⟩ := link_to_line_sums
  refine ⟨C, fun m hm F K _ _ _ _ _ _ hF b hb hmb => ?_⟩
  have hm₀ : 0 < m := by omega
  have : CharP F 2 := (algebraMap F K).charP (algebraMap F K).injective 2
  obtain ⟨Φ, selects, size⟩ := exists_selecting_filter (by omega) hF
  -- A power of a new variable raises the degree to `|F| - 1`.
  have low : m * (b - 1) < Fintype.card F := hF ▸ (Nat.mul_lt_mul_of_pos_left (by omega) hm₀).trans_le hmb
  obtain ⟨e, he⟩ : ∃ e, e + m * (b - 1) = Fintype.card F - 1 := ⟨Fintype.card F - 1 - m * (b - 1), by omega⟩
  refine ⟨univ.image fun (i : F × Φ.Line × (Option (Fin m) → F) × (Option (Fin m) → F)) H =>
    i.1 • Φ.lineSum (padded e H) i.2.1 i.2.2.1 i.2.2.2, card_image_le.trans ?_, fun φ hφ => ?_, fun Y χ H hH => ?_⟩
  · rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_fin, hF, ← pow_mul]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size.card_line)).trans ?_
    simp only [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by
      linarith [Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.log_lt_self 2 hm₀.ne').le 2),
        mul_pow_le_pow (le_trans hC hm) 2 3, Nat.mul_le_mul_right (m ^ 3) hC, Nat.zero_le (m ^ 3)])
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hφ
    exact Φ.isPointSum_lineSum (hF.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (by omega)))) ..
  · refine (toLines m hm F K Y Φ χ (fun y => padded e (H y)) hF selects size (fun y => he ▸ isForm_padded (hH y) e) _
      (middle_mem_span (b := b) ((Nat.le_mul_of_pos_left _ hm₀).trans_lt low) e χ
        fun y => (hH y).totalDegree_le.trans_lt low)).mono le_rfl le_rfl ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, mem_coe.2 (mem_image_of_mem _ (mem_univ i)), rfl⟩

end RandomizedEncodings
