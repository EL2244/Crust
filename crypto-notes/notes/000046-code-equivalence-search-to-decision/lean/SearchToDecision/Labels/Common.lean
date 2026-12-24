import SearchToDecision.Labels.Comparing
import SearchToDecision.Labels.Separation

/-!
# Step 2: a common invariant gives a weak solver (Lemma 8.1(b))

Label a column by the value of the invariant after subtracting that column. If the invariant is common, the labels of two
columns differ with constant probability (`Labels/Separation`). Inside a constant number of subcodes, they then tell nearly all
pairs apart (`Labels/Labeling`), and linear algebra does the rest (`Labels/Comparing`).
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Matrix hiding one_div_pow
open Fintype (card)

/-- The variance of `y` is at least `v`, and is not due to rare codes: the fourth moment is within the factor `κ` of its
square. -/
def IsCommon {Ω : Type} [Finite Ω] [Nonempty Ω] (v κ : ℝ) (y : Ω → ℝ) : Prop := v ≤ Var y ∧ 𝔼 x, y x ^ 4 ≤ κ * Var y ^ 2

section
variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] {y : Matrix ρ ι F → ℝ}

/-- The label of `c` times the column `i` is the value of `y` after subtracting it from the column `a`. -/
def subtractionLabel (y : Matrix ρ ι F → ℝ) (i : (Unit ⊕ Unit) ⊕ ι) (c : Fˣ) (W : Matrix (Unit ⊕ ρ) ((Unit ⊕ Unit) ⊕ ι) F) : ℝ :=
  subtracted Unit y (W * (MonomialMap.place (.inl (.inr ())) i c).matrix)

/-- The labels from a common invariant separate any two columns with constant probability. -/
theorem IsCommon.separates {κ : ℝ} (common : IsCommon (8 * card F / (card F : ℝ) ^ card ρ) κ y) (rows : RowInvariant y)
    (bound : ∀ Y, |y Y| ≤ 1) (B : Finset ι) :
    Separates (subtractionLabel y) (withExtra (Unit ⊕ Unit) B) (Var y / 8) (1 / (1024 * κ)) := by
  rintro (e | i) hi
  · exact (hi (inl_mem_withExtra B e)).elim
  rintro (e | i') hi' ne c c'
  · exact (hi' (inl_mem_withExtra B e)).elim
  let g : MonomialMap F ((Unit ⊕ Unit) ⊕ ι) := .place (.inl (.inr ())) (.inr i) c
  let g' : MonomialMap F ((Unit ⊕ Unit) ⊕ ι) := .place (.inl (.inr ())) (.inr i') c'
  have changes : (g⁻¹ * g').ChangesSubtraction :=
    ⟨fun _ => by simp [g, g', MonomialMap.place, Equiv.swap_apply_of_ne_of_ne],
      fun _ => ⟨i', by simp [g, g', MonomialMap.place, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl ne.symm]⟩⟩
  refine (subtractions_differ rows bound changes common.1 common.2).trans_eq ((mean_mul_unit g.isUnit_matrix _).symm.trans ?_)
  simp only [MonomialMap.mul_matrix_mul, mul_inv_cancel_left]
  rfl

end

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- A constant number of subcodes are unlikely all to miss a set of constant measure. -/
theorem exists_missProbability_le {p ε : ℝ} (p_pos : 0 < p) (ε_pos : 0 < ε) :
    ∃ e : ℕ, ∀ᶠ X in large F A, missProbability F X.Row e p ≤ ε := by
  obtain ⟨e, small⟩ := exists_pow_lt_of_lt_one (x := ε * p ^ 2) (y := 1 / card F) (by positivity)
    (by grw [← two_le_card_field]; norm_num)
  rw [one_div_pow] at small
  refine ⟨e, ?_⟩
  filter_upwards [large_negligible F A (card F ^ e) 1, large_le_length F A (2 / ε)] with X negligible long
  grw [missProbability, negligible.1, small, ← long]
  exact le_of_eq (by field)

/-- Unless there is a weak solver, no labeling separates any two columns with constant probability. -/
theorem no_separating_labeling (h a : ℕ) {p : ℝ} (pos : 0 < p) : ∀ᶠ X in hard F A,
    ∀ (ℓ : X.Col → Fˣ → X.Mat → ℝ) (B : Finset X.Col), X.Labeling ℓ B X.s → B.card ≤ h → ¬Separates ℓ B (1 / X.N ^ a) p := by
  obtain ⟨δ, δ_pos, close⟩ := labels_often_close F A
  have units : (0 : ℝ) < Nat.card Fˣ ^ 2 := pow_pos (Nat.cast_pos.2 Nat.card_pos) 2
  obtain ⟨e, miss⟩ := exists_missProbability_le F A pos (div_pos (half_pos δ_pos) units)
  filter_upwards [hard_extend (close (Matrix (Fin e) (Fin e) F) (e + e + h) a) e 1, of_large miss,
    of_large (large_le_length F A 13), of_large (large_le_length F A ((2 * (e + e + h : ℕ) + 1) / (δ / 2))),
    of_large (large_fits F A (e + e)), of_large (large_one_le_s F A)] with X close miss thirteen long fits hs ℓ B hℓ few separates
  have rows : card (Fin e ⊕ X.Row) = X.k + e := by simp [add_comm]
  have columns : card ((Fin e ⊕ Fin e) ⊕ X.Col) = X.N + 2 * e := by simp only [Fintype.card_sum, Fintype.card_fin]; ring
  have := fits (Fin e) (by rw [Fintype.card_fin]; omega)
  have := fits (Fin e ⊕ X.Row) (by omega)
  have := fits ((Fin e ⊕ Fin e) ⊕ X.Col) (by omega)
  have longer : (X.N : ℝ) ≤ card ((Fin e ⊕ Fin e) ⊕ X.Col) := Nat.cast_le.2 (by omega)
  have marked : (withExtra (Fin e ⊕ Fin e) B).card ≤ e + e + h := (card_withExtra B).trans_le (by simpa using few)
  -- The labels from all the subcodes of a longer code would leave too few pairs close.
  refine (close _ _ rows columns (labelOnSubcode ℓ) _ (fun Δ => (hℓ.onSubcode (by linarith) Δ).mono ?_) marked).not_ge ?_
  · change X.s + 12 ≤ X.N ^ 1 * X.s
    nlinarith only [thirteen, hs]
  refine ((separates.mono ?_).pr_close_le hℓ.rows pos).trans ((add_le_add ?_ ?_).trans_eq (add_halves δ))
  · grw [← longer]
  · rwa [Fintype.card_fin, ← le_div_iff₀' units]
  · grw [marked, ← longer]
    exact (div_le_comm₀ (by positivity) (by positivity)).1 long

/-- **Lemma 8.1(b).** Unless there is a weak solver, no invariant is common. -/
theorem no_common_invariant (h a : ℕ) (κ : ℝ) : ∀ᶠ X in hard F A,
    ∀ (y : X.Mat → ℝ) (B : Finset X.Col), X.Invariant y B X.s → B.card ≤ h → ¬IsCommon (1 / X.N ^ a) κ y := by
  have pos : (0 : ℝ) < 1 / (1024 * max κ 1) := by positivity
  filter_upwards [hard_extend (no_separating_labeling F A (2 + h) (a + 1) pos) 1 1, of_large (large_fits F A 2),
    of_large (large_negligible F A (8 * card F) a), of_large (large_le_length F A 14), of_large (large_one_le_s F A)]
    with X none fits negligible long hs y B hy few common
  have rows : card (Unit ⊕ X.Row) = X.k + 1 := by simp [add_comm]
  have columns : card ((Unit ⊕ Unit) ⊕ X.Col) = X.N + 2 * 1 := by simp [add_comm]
  have := fits Unit (by rw [Fintype.card_unit]; omega)
  have := fits (Unit ⊕ X.Row) (by omega)
  have := fits ((Unit ⊕ Unit) ⊕ X.Col) (by omega)
  have separates := IsCommon.separates (κ := max κ 1)
    ⟨negligible.1.trans common.1, by grw [common.2, ← le_max_left]⟩ hy.rows hy.abs_le B
  have labeling : X.Labeling (subtractionLabel y) (withExtra (Unit ⊕ Unit) B) (X.N ^ 1 * X.s) :=
    ((hy.onSubcode 1).labeling (b := .inl (.inr ())) (inl_mem_withExtra B _)).mono (by nlinarith only [long, hs])
  refine none _ _ rows columns _ _ labeling ((card_withExtra B).trans_le (by simpa using few)) (separates.mono ?_)
  calc 1 / (card ((Unit ⊕ Unit) ⊕ X.Col) : ℝ) ^ (a + 1)
      ≤ 1 / X.N ^ (a + 1) := by gcongr; omega
    _ = 1 / X.N ^ a / X.N := by rw [pow_succ, div_div]
    _ ≤ Var y / 8 := by grw [← common.1]; gcongr; linarith only [long]

end SearchToDecision
