import Shared.Quantum.Operators

/-! # Parts of a vector

Indicators, the part of a vector on which a condition holds, and the triangle inequality for sums of squared
lengths. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {ι Y : Type}

/-! ## Indicators -/

open Classical in
/-- One if `P` holds, and zero if not. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_eq (P : Prop) [Decidable P] : ind P = if P then 1 else 0 := by
  unfold ind
  congr

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by by_cases h : P <;> simp [ind, h]

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · simp [ind, hP, h hP]
  · exact (ite_eq_right hP).trans_le (ind_nonneg Q)

/-- The union bound. -/
theorem ind_le_sum [Fintype ι] {P : Prop} {Q : ι → Prop} (h : P → ∃ i, Q i) : ind P ≤ ∑ i, ind (Q i) := by
  by_cases hP : P
  · obtain ⟨i, hi⟩ := h hP
    exact (ind_mono fun _ => hi).trans
      (Finset.single_le_sum (f := fun i => ind (Q i)) (fun _ _ => ind_nonneg _) (Finset.mem_univ i))
  · exact (ite_eq_right hP).trans_le (Finset.sum_nonneg fun _ _ => ind_nonneg _)

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

/-! ## Keeping a part -/

/-- The part of a vector on which a condition holds. -/
def keep (E : ι → Prop) (φ : Ket ι) : Ket ι := {i | E i}.indicator φ

open Classical in
theorem keep_apply (E : ι → Prop) (φ : Ket ι) (i : ι) : keep E φ i = if E i then φ i else 0 := rfl

theorem keep_of {E : ι → Prop} {i : ι} (h : E i) (φ : Ket ι) : keep E φ i = φ i := ite_eq_left h

theorem keep_of_not {E : ι → Prop} {i : ι} (h : ¬E i) (φ : Ket ι) : keep E φ i = 0 := ite_eq_right h

theorem keep_congr {κ : Type} {E : ι → Prop} {F : κ → Prop} {φ : Ket ι} {χ : Ket κ} {i : ι} {j : κ} (h : E i ↔ F j)
    (same : φ i = χ j) : keep E φ i = keep F χ j := by
  by_cases hj : F j <;> simp [keep_apply, h, hj, same]

theorem keep_eq_self {E : ι → Prop} {φ : Ket ι} (h : ∀ i, φ i ≠ 0 → E i) : keep E φ = φ := Set.indicator_eq_self.2 h

theorem keep_all {E : ι → Prop} (h : ∀ i, E i) (φ : Ket ι) : keep E φ = φ := funext fun i => ite_eq_left (h i)

theorem keep_none {E : ι → Prop} (h : ∀ i, ¬E i) (φ : Ket ι) : keep E φ = 0 := funext fun i => ite_eq_right (h i)

theorem keep_sub (E : ι → Prop) (φ ψ : Ket ι) : keep E (φ - ψ) = keep E φ - keep E ψ := Set.indicator_sub' ..

variable [Fintype ι] [Fintype Y]

theorem proj_mulVec_eq_keep [DecidableEq ι] (E : ι → Prop) (φ : Ket ι) : proj E *ᵥ φ = keep E φ := by
  classical
  exact funext fun i => proj_mulVec E φ i

/-- A condition on the first register commutes with an operator on the second. -/
theorem keep_one_kronecker {κ : Type} [DecidableEq Y] (E : Y → Prop) (U : Matrix κ ι ℂ) (φ : Ket (Y × ι)) :
    keep (fun z => E z.1) ((1 : Op Y) ⊗ₖ U *ᵥ φ) = (1 : Op Y) ⊗ₖ U *ᵥ keep (fun z => E z.1) φ := by
  funext z
  by_cases kept : E z.1 <;> simp [keep_apply, one_kronecker_mulVec, kept, ← Pi.zero_def]

theorem normSq_keep (E : ι → Prop) (φ : Ket ι) : normSq (keep E φ) = ∑ i, ‖φ i‖ ^ 2 * ind (E i) :=
  Finset.sum_congr rfl fun i _ => by by_cases h : E i <;> simp [keep_apply, ind, h]

theorem normSq_keep_mono {E F : ι → Prop} (h : ∀ i, E i → F i) (φ : Ket ι) : normSq (keep E φ) ≤ normSq (keep F φ) := by
  rw [normSq_keep, normSq_keep]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ind_mono (h i)) (sq_nonneg _)

/-- Sorting a vector into parts loses no weight. -/
theorem sum_normSq_keep (f : ι → Y) (φ : Ket ι) : ∑ y, normSq (keep (f · = y) φ) = normSq φ := by
  classical
  simp only [normSq_keep]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => by simp [ind_eq])

/-- Two ways of sorting a vector differ by twice the weight that they sort differently. -/
theorem sum_normSq_keep_sub (f g : ι → Y) (φ : Ket ι) :
    ∑ y, normSq (keep (f · = y) φ - keep (g · = y) φ) = 2 * normSq (keep (fun i => f i ≠ g i) φ) := by
  classical
  rw [normSq, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  by_cases same : f i = g i
  · simp [keep_apply, same]
  have each (y : Y) : ‖(keep (f · = y) φ - keep (g · = y) φ) i‖ ^ 2 =
      (if f i = y then ‖φ i‖ ^ 2 else 0) + if g i = y then ‖φ i‖ ^ 2 else 0 := by
    by_cases hf : f i = y <;> by_cases hg : g i = y
    · exact absurd (hf.trans hg.symm) same
    all_goals simp [keep_apply, hf, hg]
  simp only [each]
  simp [Finset.sum_add_distrib, keep_apply, same, two_mul]

/-! ## Squared lengths -/

theorem normSq_sub_le (φ ψ : Ket ι) : normSq (φ - ψ) ≤ 2 * normSq φ + 2 * normSq ψ := by
  linarith [normSq_add φ ψ, normSq_sub φ ψ, normSq_nonneg (φ + ψ)]

theorem normSq_add_le_sq {φ ψ : Ket ι} {α β Z : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hZ : 0 ≤ Z) (hφ : normSq φ ≤ α ^ 2 * Z)
    (hψ : normSq ψ ≤ β ^ 2 * Z) : normSq (φ + ψ) ≤ (α + β) ^ 2 * Z := by
  have root {χ : Ket ι} {γ : ℝ} (hγ : 0 ≤ γ) : normSq χ ≤ γ ^ 2 * Z ↔ ‖χ‖₂ ≤ γ * √Z := by
    rw [← sq_le_sq₀ (norm₂_nonneg χ) (by positivity), norm₂_sq, mul_pow, Real.sq_sqrt hZ]
  rw [root (add_nonneg hα hβ), add_mul]
  exact (norm₂_add_le φ ψ).trans (add_le_add ((root hα).1 hφ) ((root hβ).1 hψ))

/-- The triangle inequality for families of vectors. -/
theorem sum_normSq_add_le {φ ψ : Y → Ket ι} {α β Z : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hZ : 0 ≤ Z)
    (hφ : ∑ y, normSq (φ y) ≤ α ^ 2 * Z) (hψ : ∑ y, normSq (ψ y) ≤ β ^ 2 * Z) :
    ∑ y, normSq (φ y + ψ y) ≤ (α + β) ^ 2 * Z := by
  have joint (χ : Y → Ket ι) : ∑ y, normSq (χ y) = normSq fun p : Y × ι => χ p.1 p.2 := by rw [normSq_eq_sum_fst]
  rw [joint] at hφ hψ ⊢
  exact normSq_add_le_sq hα hβ hZ hφ hψ

/-- The mean is at most the root mean square. -/
theorem sum_sqrt_le {a : Y → ℝ} {b : ℝ} (ha : ∀ y, 0 ≤ a y) (hb : 0 ≤ b) (h : ∑ y, a y ≤ Fintype.card Y * b ^ 2) :
    ∑ y, √(a y) ≤ Fintype.card Y * b := by
  have schwarz := sq_sum_le_card_mul_sum_sq (s := .univ) (f := fun y => √(a y))
  simp only [Real.sq_sqrt (ha _), Finset.card_univ] at schwarz
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).1 (schwarz.trans ?_)
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

end QuantumIdealCipher
