import OilAndVinegar.SearchToDecision.Identities

/-!
# The row where the distinguisher tells correct from random (Section 6.2)

The hybrid ℋ_j is 𝒟(s, t, k) with all but the first `j` rows of every output replaced by uniform rows. The first hybrid
is uniform and the last is 𝒟(s, t, k), so a distinguisher tells some two adjacent hybrids apart. Rows are numbered from
0.
-/

noncomputable section
namespace OilAndVinegar.Search
open Complexity Matrix

variable {F : Type} [Field F] {s t k : ℕ}

/-- One matrix `R` for each sample. -/
abbrev Masks (F : Type) (t k : ℕ) : Type := Fin k → Matrix (Fin t) (Fin t) F

/-- Add `D R` to each output, where `D` is the diagonal matrix of the weights. -/
def mask (weights : Fin t → F) (R : Masks F t k) (samples : Samples F s t k) : Samples F s t k :=
  fun u => ((samples u).1, (samples u).2 + diagonal weights * R u)

variable [Fintype F] (σ : F)

/-- 𝒟(s, t, k) with uniform masks added. -/
def masked (s t k : ℕ) (weights : Fin t → F) : Law (Samples F s t k) :=
  (unif (Masks F t k)).bind fun R => (decisionProblem σ s t k).map (mask weights R)

/-- The hybrid ℋ_j. -/
def hybrid (s t k j : ℕ) : Law (Samples F s t k) := masked σ s t k fun row => if row.val < j then 0 else 1

/-- Any weight other than zero makes its row uniform. -/
theorem masked_congr {weights weights' : Fin t → F} (same_zeros : ∀ row, weights row = 0 ↔ weights' row = 0) :
    masked σ s t k weights = masked σ s t k weights' := by
  have ratio (row : Fin t) : ∃ c ≠ 0, weights' row * c = weights row := by
    by_cases zero : weights' row = 0
    · exact ⟨1, one_ne_zero, by simp [zero, (same_zeros row).2 zero]⟩
    · exact ⟨weights row / weights' row, div_ne_zero (mt (same_zeros row).1 zero) zero, by field_simp⟩
  choose c nonzero ratio using ratio
  have scaled : (law fun (R : Masks F t k) u => diagonal c * R u) = unif _ :=
    law_eq_unif_of_additive (fun R R' => by simp [Matrix.mul_add, Pi.add_def]) fun R =>
      ⟨fun u => diagonal c⁻¹ * R u, by ext; simp [nonzero]⟩
  conv_rhs => rw [masked, ← scaled, law_bind]
  refine Law.bind_congr _ fun R => Law.map_congr _ fun samples => funext fun u => ?_
  simp only [mask, ← Matrix.mul_assoc, diagonal_mul_diagonal, ratio]

/-- In ℋ₀ the masks hide the outputs completely. -/
theorem hybrid_zero : hybrid σ s t k 0 = unif _ := by
  have zipped : (law fun (p : Inputs F s t k × Masks F t k) u => (p.1 u, p.2 u)) = unif (Samples F s t k) :=
    law_eq_unif_of_inverse (fun samples => (fun u => (samples u).1, fun u => (samples u).2)) (fun _ => rfl) fun _ => rfl
  ext ψ
  have hidden (κ : Key F (Fin s) (Fin t)) (d : Inputs F s t k) :
      ((unif (Masks F t k)).ex fun R => ψ (mask (fun _ => 1) R (labeled σ κ d))) =
        (unif (Masks F t k)).ex fun R => ψ fun u => (d u, R u) := by
    unfold mask labeled
    simpa using ex_unif_comp (law_add_left fun u => Φ σ κ (d u)) fun R => ψ fun u => (d u, R u)
  simp only [hybrid, masked, Nat.not_lt_zero, ite_false, decisionProblem_eq_law, Law.ex_bind, Law.ex_map, ex_law]
  rw [Law.ex_comm, ← zipped]
  simp only [hidden, ex_law, ex_unif_pair, Law.ex_const]

/-- In ℋ_t no row is masked. -/
theorem hybrid_last : hybrid σ s t k t = decisionProblem σ s t k := by
  unfold hybrid masked mask
  simp

/-- A sequence that rises by `ε` in `t` steps rises by `ε / t` in one of them. -/
theorem exists_large_step (p : ℕ → ℝ) {ε : ℝ} (positive : 0 < ε) (rise : ε ≤ p t - p 0) :
    ∃ i : Fin t, ε / t ≤ p (i + 1) - p i := by
  have nonzero : t ≠ 0 := by
    rintro rfl
    linarith
  obtain ⟨i, below, large⟩ := Finset.exists_le_of_sum_le (f := fun _ => ε / t) (g := fun i => p (i + 1) - p i)
    (Finset.nonempty_range_iff.2 nonzero) <| by
      rwa [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by simpa)]
  exact ⟨⟨i, Finset.mem_range.1 below⟩, large⟩

/-- **The hybrid argument.** The distinguisher, or its negation, accepts more often when row `i` is correct than when it
is random. -/
theorem exists_adjacent_hybrids (D : Samples F s t k → F2) {ε : ℝ} (positive : 0 < ε)
    (advantage : ε ≤ |(decisionProblem σ s t k).pr (D · = 1) - (unif _).pr (D · = 1)|) :
    ∃ (flip : F2) (i : Fin t),
      ε / t ≤ (hybrid σ s t k (i + 1)).pr (D · + flip = 1) - (hybrid σ s t k i).pr (D · + flip = 1) := by
  have negation : ∀ b : F2, b + 1 = 1 ↔ ¬b = 1 := by decide
  obtain ⟨flip, rise⟩ :
      ∃ flip : F2, ε ≤ (decisionProblem σ s t k).pr (D · + flip = 1) - (unif _).pr (D · + flip = 1) := by
    rcases le_abs.1 advantage with up | down
    · exact ⟨0, by simpa only [add_zero] using up⟩
    · exact ⟨1, by simp only [negation, Law.pr_not]; linarith⟩
  rw [← hybrid_last, ← hybrid_zero σ] at rise
  exact ⟨flip, exists_large_step (fun j => (hybrid σ s t k j).pr (D · + flip = 1)) positive rise⟩

end OilAndVinegar.Search
