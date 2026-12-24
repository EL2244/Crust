import LargeCoefficients.Background.Agreement
/-!
# Dense columns (Lemma 4.3)

Nearly every column has many replacements that do not raise `b`, even after the entries of any `w` copies are fixed. Here a
column is any function from copies `ι` to entries `B`.
-/
noncomputable section
namespace LargeCoefficients
open Finset
variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [Nonempty B]

/-- Among the columns that agree with `y` on `D`, the fraction that lie in `Y`. -/
def density (Y : Set (ι → B)) (D : Finset ι) (y : ι → B) : ℝ := (unif (ι → B)).pr fun z => D.piecewise y z ∈ Y

/-- A set is small if it has low density around each of its members. -/
theorem pr_le_of_density_le {Y : Set (ι → B)} {D : Finset ι} {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ y ∈ Y, density Y D y ≤ θ) :
    (unif (ι → B)).pr (· ∈ Y) ≤ θ := by
  rw [← pr_unif_comp (law_piecewise (K := fun _ => B) (· ∉ D)), pr_unif_prod]
  simp only [ite_not]
  refine Law.ex_le_const _ fun y => ?_
  by_cases some : ∃ z, D.piecewise y z ∈ Y
  · obtain ⟨z, hz⟩ := some
    refine le_of_eq_of_le (Law.pr_congr _ fun z' => ?_) (h _ hz)
    rw [piecewise_idem_left]; rfl
  · exact (Law.pr_eq_zero _ (not_exists.1 some)).trans_le hθ

/-- The exceptions at one set `D` of copies have measure at most `θ`. -/
theorem pr_sparse_le (Y : Set (ι → B)) (b : (ι → B) → ℝ) (D : Finset ι) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((unif (ι → B)).pr fun y => y ∈ Y ∧ density {y' | y' ∈ Y ∧ b y' ≤ b y} D y ≤ θ) ≤ θ := by
  let Z := {y | y ∈ Y ∧ density {y' | y' ∈ Y ∧ b y' ≤ b y} D y ≤ θ}
  refine pr_le_of_density_le (Y := Z) (D := D) hθ fun y hy => ?_
  -- Among the exceptions that agree with `y` on `D`, the highest has all the others in its set.
  obtain ⟨z, hz, highest⟩ := Set.exists_max_image {z | D.piecewise y z ∈ Z} (fun z => b (D.piecewise y z))
    (Set.toFinite _) ⟨y, by simpa [piecewise_same] using hy⟩
  refine le_trans (Law.pr_mono _ fun z' hz' => ?_) hz.2
  rw [piecewise_idem_left]
  exact ⟨hz'.1, highest z' hz'⟩

/-- The columns of `Y` that are no higher than `y` have density more than `θ` over every part of `y` on at most `w`
copies. -/
def DenseBelow (Y : Set (ι → B)) (b : (ι → B) → ℝ) (w : ℕ) (θ : ℝ) (y : ι → B) : Prop :=
  ∀ D, #D ≤ w → θ < density {y' | y' ∈ Y ∧ b y' ≤ b y} D y

/-- **Lemma 4.3.** -/
theorem dense_columns (Y : Set (ι → B)) (b : (ι → B) → ℝ) (w : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((unif (ι → B)).pr fun y => y ∈ Y ∧ ¬DenseBelow Y b w θ y) ≤ (Fintype.card ι + 1) ^ w * θ := calc
  _ ≤ (unif (ι → B)).pr fun y => ∃ D ∈ smallSets ι w, y ∈ Y ∧ density {y' | y' ∈ Y ∧ b y' ≤ b y} D y ≤ θ :=
    Law.pr_mono _ fun y ⟨hy, h⟩ => by simpa [DenseBelow, hy] using h
  _ ≤ #(smallSets ι w) * θ := Law.pr_exists_mem_le_card_mul _ _ fun D _ => pr_sparse_le Y b D hθ
  _ ≤ _ := by
    have : #(smallSets ι w) ≤ (Fintype.card ι + 1) ^ w := by simpa using sum_smallSets_le (V := ι) 1 w
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hθ

end LargeCoefficients
