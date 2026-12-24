import Shared.Complexity.LinearSize.FewEdges
import Shared.Complexity.Definitions.Bits
import Shared.Algebra.Hamming

/-!
# Checks on an expander notice every light string

The bits of a string sit on the edges of a bipartite graph, and each vertex applies a fixed matrix to the bits at its edges.
The matrix doubles the weight of every light vector. If the string has few ones, few vertices see many of them, and those
vertices span few edges. So half of the ones are at a vertex that doubles them.
-/

noncomputable section
namespace Complexity.Tanner
open Finset Matrix
variable {ι κ V : Type} [Fintype ι] [Fintype κ] [Fintype V] [DecidableEq V]

/-- The bits at the vertex `v`, on a side of the graph where the edge `(i, u)` ends in `σ i u`. -/
def view (σ : ι → Equiv.Perm V) (x : ι × V → F2) (v : V) : ι → F2 := fun i => x (i, (σ i).symm v)

/-- The vertices that see more than `s` ones. -/
def heavy (σ : ι → Equiv.Perm V) (x : ι × V → F2) (s : ℕ) : Finset V := {v | s < hammingNorm (view σ x v)}

variable (σ : ι → Equiv.Perm V) (x : ι × V → F2) {s : ℕ} {M : Matrix κ ι F2}

theorem sum_hammingNorm_view (U : Finset V) :
    ∑ v ∈ U, hammingNorm (view σ x v) = #{e : ι × V | x e ≠ 0 ∧ σ e.1 e.2 ∈ U} := by
  simp only [hammingNorm_eq_sum]
  rw [sum_comm, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← (σ i).symm.sum_comp, ← sum_subset (subset_univ U) fun v _ outside => by simp [outside]]
  exact sum_congr rfl fun v inside => by by_cases zero : x (i, (σ i).symm v) = 0 <;> simp [view, inside, zero]

theorem card_heavy_le (s : ℕ) : #(heavy σ x s) * s ≤ hammingNorm x :=
  calc #(heavy σ x s) * s = ∑ _v ∈ heavy σ x s, s := by simp
    _ ≤ ∑ v ∈ heavy σ x s, hammingNorm (view σ x v) := sum_le_sum fun _ mem => (mem_filter.1 mem).2.le
    _ ≤ hammingNorm x := (sum_hammingNorm_view σ x _).trans_le <|
      card_le_card fun e mem => mem_filter.2 ⟨mem_univ e, (mem_filter.1 mem).2.1⟩

/-- A one whose vertex is not heavy is counted twice in the checks. -/
theorem two_mul_card_light_le (doubles : ∀ z, hammingNorm z ≤ s → 2 * hammingNorm z ≤ hammingNorm (M *ᵥ z)) :
    2 * #{e : ι × V | x e ≠ 0 ∧ σ e.1 e.2 ∈ (heavy σ x s)ᶜ} ≤ ∑ v, hammingNorm (M *ᵥ view σ x v) := by
  rw [← sum_hammingNorm_view, Finset.mul_sum]
  exact (sum_le_sum fun v light => doubles _ (by simpa [heavy] using light)).trans (sum_le_sum_of_subset (subset_univ _))

/-- The checks on the two sides of an expander have at least the weight of a light string. -/
theorem hammingNorm_le_checks {π : ι → Equiv.Perm V} (expander : SpansFewEdges π 512) (degree : Fintype.card ι = 128 * s)
    (large : 2048 ≤ s) (doubles : ∀ z, hammingNorm z ≤ s → 2 * hammingNorm z ≤ hammingNorm (M *ᵥ z))
    (light : hammingNorm x ≤ 2 * Fintype.card V) :
    hammingNorm x ≤ ∑ v, hammingNorm (M *ᵥ view (fun _ => 1) x v) + ∑ v, hammingNorm (M *ᵥ view π x v) := by
  have fewLeft := card_heavy_le (fun _ => 1) x s
  have fewRight := card_heavy_le π x s
  have left := two_mul_card_light_le (fun _ => 1) x doubles
  have right := two_mul_card_light_le π x doubles
  generalize heavy (fun _ => 1) x s = S at *
  generalize heavy π x s = T at *
  have between : 512 * #{e : ι × V | e.2 ∈ S ∧ π e.1 e.2 ∈ T} ≤ 128 * (#S * s + #T * s) :=
    (expander S T (by have := Nat.mul_le_mul_left #S large; omega)).trans_eq (by rw [degree]; ring)
  have cover : hammingNorm x ≤ #{e : ι × V | e.2 ∈ S ∧ π e.1 e.2 ∈ T} +
      #{e : ι × V | x e ≠ 0 ∧ (1 : Equiv.Perm V) e.2 ∈ Sᶜ} + #{e : ι × V | x e ≠ 0 ∧ π e.1 e.2 ∈ Tᶜ} := by
    simp only [hammingNorm_eq_sum, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    by_cases zero : x e = 0 <;> by_cases inS : e.2 ∈ S <;> by_cases inT : π e.1 e.2 ∈ T <;> simp [zero, inS, inT]
  omega

end Complexity.Tanner
