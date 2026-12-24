import RigidMatrices.AlmostLinear.Products
import RigidMatrices.AlmostLinear.Small

/-!
# Linear combinations with known coefficients

To expand a norm into traces, the verifier has to know the coefficient of each term. The rules of this file collect the
coefficients from a formula, so that they never have to be written out.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset

variable {Γ : Type} [Context Γ] {J : Γ → Type} [∀ γ, Data (J γ)] [∀ γ, Fintype (J γ)] {a : Γ → ℕ}

/-- For each member of a batch, `X` is a combination of the matrices `B`, with coefficients that the verifier knows. -/
def Combination (B : ∀ γ, Batch (logOrder γ) → J γ → IntMatrix (logOrder γ))
    (X : ∀ γ : Γ, Batch (logOrder γ) → IntMatrix (logOrder γ)) : Prop :=
  Guessable .polylog J ∧ ∃ c : ∀ γ, Batch (logOrder γ) → J γ → ℤ, Accessible c ∧ ∀ γ x, X γ x = ∑ j, c γ x j • B γ x j

namespace Combination

variable {B : ∀ γ, Batch (logOrder γ) → J γ → IntMatrix (logOrder γ)}
  {X Y : ∀ γ : Γ, Batch (logOrder γ) → IntMatrix (logOrder γ)}

theorem congr (h : Combination B X) (same : ∀ γ x, Y γ x = X γ x) : Combination B Y :=
  (funext fun γ => funext (same γ) : Y = X) ▸ h

variable [∀ γ, Word (J γ)]

theorem sum (c : ∀ γ, Fin (a γ) → ℤ) (j : ∀ γ, Batch (logOrder γ) → Fin (a γ) → J γ)
    (hc : Accessible c := by checkable) (hj : Accessible j := by checkable) (ha : Accessible a := by checkable)
    (few : Polylog a := by checkable) (hJ : Guessable .polylog J := by checkable) :
    Combination B fun γ x => ∑ i, c γ i • B γ x (j γ x i) := by
  classical
  refine ⟨hJ, fun γ x k => ∑ i, if j γ x i = k then c γ i else 0, by checkable, fun γ x => ?_⟩
  simp only [Finset.sum_smul]
  rw [sum_comm]
  simp only [ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]

theorem member (j : ∀ γ, Batch (logOrder γ) → J γ) (hj : Accessible j := by checkable)
    (hJ : Guessable .polylog J := by checkable) : Combination B fun γ x => B γ x (j γ x) :=
  (sum (B := B) (a := fun _ => 1) (fun _ _ => 1) fun γ x _ => j γ x).congr (by simp)

theorem add : Combination B X → Combination B Y → Combination B fun γ x => X γ x + Y γ x
  | ⟨hJ, c, _, left⟩, ⟨_, d, _, right⟩ => ⟨hJ, fun γ x j => c γ x j + d γ x j, by checkable,
    by simp only [left, right, add_smul, sum_add_distrib, implies_true]⟩

theorem smul {k : ∀ γ : Γ, Batch (logOrder γ) → ℤ} (h : Combination B X) (hk : Accessible k := by checkable) :
    Combination B fun γ x => k γ x • X γ x :=
  let ⟨hJ, c, _, same⟩ := h
  ⟨hJ, fun γ x j => k γ x * c γ x j, by checkable, by simp only [same, Finset.smul_sum, mul_smul, implies_true]⟩

theorem sub (h : Combination B X) (h' : Combination B Y) : Combination B fun γ x => X γ x - Y γ x :=
  (h.add (h'.smul (k := fun _ _ => -1))).congr fun _ _ => by rw [neg_one_smul, sub_eq_add_neg]

/-- A product of two combinations is a combination of products. -/
theorem mul : Combination B X → Combination B Y →
    Combination (J := fun γ => J γ × J γ) (fun γ x j => B γ x j.1 * B γ x j.2) fun γ x => X γ x * Y γ x
  | ⟨hJ, c, _, left⟩, ⟨_, d, _, right⟩ => ⟨hJ.prod hJ, fun γ x j => c γ x j.1 * d γ x j.2, by checkable,
    by simp only [left, right, sum_mul_sum, Fintype.sum_prod_type, smul_mul_smul_comm, implies_true]⟩

/-- If the identity is a combination, then linear terms count as quadratic. -/
theorem of_linear (one : Combination B fun _ _ => 1) (h : Combination B X) :
    Combination (J := fun γ => J γ × J γ) (fun γ x j => B γ x j.1 * B γ x j.2) X :=
  (h.mul one).congr fun _ _ => (Matrix.mul_one _).symm

end Combination

end RigidMatrices.AlmostLinear
