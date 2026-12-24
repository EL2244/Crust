import WorstCaseEquivalence.Sensitivity.Stripes

/-!
# From estimates to strings (Section 9.3)

Two estimates of the same number need not be equal. So we record only on which side of a threshold an estimate lies, where the
threshold is in a gap between the estimates for `H(D, D)`. The paper picks one gap, and we use all of them.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity

section Table
variable {ι : Type} [Fintype ι] (reference : ι → ℤ) (δ : ℕ)

/-- No entry of the table lies in the interval of length `4 δ` above the entry at `i`. -/
def GapAbove (i : ι) : Prop := ∀ j, reference j ≤ reference i ∨ reference i + 4 * δ < reference j

open Classical in
/-- The gaps whose threshold is not exceeded by `x`. -/
def gapsOver (x : ℤ) : Finset ι := Finset.univ.filter fun i => GapAbove reference δ i ∧ x ≤ reference i + 2 * δ

variable {reference δ}

theorem mem_gapsOver {x : ℤ} {i : ι} : i ∈ gapsOver reference δ x ↔ GapAbove reference δ i ∧ x ≤ reference i + 2 * δ := by
  simp [gapsOver]

/-- A number near an entry lies on the same side of every threshold. -/
theorem gapsOver_eq {x : ℤ} {j : ι} (near : |x - reference j| ≤ 2 * δ) :
    gapsOver reference δ x = gapsOver reference δ (reference j) := by
  ext i
  rw [mem_gapsOver, mem_gapsOver]
  refine and_congr_right fun gap => ?_
  have := gap j
  have := abs_le.1 near
  omega

/-- There is a gap between any two entries that are far apart. -/
theorem sub_le_of_gapsOver_eq {i j : ι} (same : gapsOver reference δ (reference i) = gapsOver reference δ (reference j)) :
    reference j - reference i ≤ 4 * δ * Fintype.card ι := by
  suffices ∀ (N : ℕ) (l : ι), (Finset.univ.filter fun l' => reference l < reference l').card ≤ N → reference i ≤ reference l →
      reference j - reference l ≤ 4 * δ * N from this _ i (Finset.card_le_univ _) le_rfl
  intro N
  induction N with
  | zero =>
    intro l few _
    have : ¬reference l < reference j := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 few))
      (Finset.mem_univ j)
    simpa using this
  | succ N ih =>
    intro l few above
    rw [Nat.cast_succ, mul_add_one]
    have nonneg : (0 : ℤ) ≤ 4 * δ * N := by positivity
    by_cases gap : GapAbove reference δ l
    · have := (mem_gapsOver.1 (same.subset (mem_gapsOver.2 ⟨gap, by omega⟩))).2
      omega
    · obtain ⟨next, near⟩ := not_forall.1 gap
      have := ih next (Nat.le_of_lt_succ ((Finset.card_lt_card ⟨fun x => ?_, fun h => ?_⟩).trans_le few)) (by omega)
      · omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · simpa using h (Finset.mem_filter.2 ⟨Finset.mem_univ next, by omega⟩)

end Table

/-- An estimate of a form. -/
abbrev Table (n : ℕ) : Type := Position n × Position n → ℤ

/-- Two tables, rounded with the gaps of `reference`, as one feature. A permutation acts on the first table as `G × 1` does,
and on the second as `1 × G` does. -/
def roundedFeature {n : ℕ} (reference : Table n) (δ : ℕ) (first second : Table n) : Feature n :=
  .of fun i i' (j j' : Fin n) =>
    (gapsOver reference δ (first ((i, j), (i', j'))), gapsOver reference δ (second ((j, i), (j', i'))))

theorem smul_roundedFeature_eq_iff {n δ : ℕ} {reference x₁ x₂ y₁ y₂ : Table n} {g : Equiv.Perm (Fin n)} :
    g • roundedFeature reference δ x₁ x₂ = roundedFeature reference δ y₁ y₂ ↔ ∀ c p : Position n,
      gapsOver reference δ (y₁ ((g c.1, c.2), (g p.1, p.2))) = gapsOver reference δ (x₁ (c, p)) ∧
      gapsOver reference δ (y₂ ((c.1, g c.2), (p.1, g p.2))) = gapsOver reference δ (x₂ (c, p)) := by
  refine Feature.smul_of_eq_iff.trans ⟨fun h c p => ?_, fun h i i' => ?_⟩
  · exact ⟨congrArg (fun f => (f c.2 p.2).1) (h c.1 p.1), congrArg (fun f => (f c.1 p.1).2) (h c.2 p.2)⟩
  · exact funext₂ fun j j' => Prod.ext (h (i, j) (i', j')).1 (h (j, i) (j', i')).2

variable {α : Type} {e : α → Tree} {n δ : α → ℕ} {reference first second : ∀ a, Table (n a)}

@[ptime] theorem ptime_gapsOver {x : α → ℤ} (hr : PTime e reference) (hδ : PTime e δ) (hx : PTime e x) :
    PTime e fun a => gapsOver (reference a) (δ a) (x a) := by
  have := hr.listed
  unfold gapsOver
  polytime

@[ptime] theorem ptime_roundedFeature (hn : PTime e n) (hr : PTime e reference) (hδ : PTime e δ) (h₁ : PTime e first)
    (h₂ : PTime e second) : PTime e fun a => roundedFeature (reference a) (δ a) (first a) (second a) := by
  have of {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, Fin (n a) → Fin (n a) → β a} (hf : PTime e f) :
      PTime e fun a => Feature.of (f a) :=
    PTime.lam (f := fun a i j => enc (f a i j)) (.fin hn) (.lam (.fin hn.weaken) hf.unlam.unlam)
  exact of (by ptime)

end WorstCaseEquivalence
