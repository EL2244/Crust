import QuantumIdealCipher.Background.Parts

/-! # Uniform superpositions over sets

Every memory in this project starts in the uniform superposition of some set of basis states. To split such a state into
a tensor product, it is enough to split the set. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {E : ι → Prop}

/-- The uniform superposition of the basis states that satisfy `E`. -/
def evenOver (E : ι → Prop) : Ket ι := keep E fun _ => ((√(∑ i, ind (E i)))⁻¹ : ℝ)

theorem isState_evenOver (h : ∃ i, E i) : IsState (evenOver E) := by
  have pos : 0 < ∑ i, ind (E i) := lt_of_lt_of_le (by simp [ind]) (ind_le_sum (P := True) fun _ => h)
  rw [IsState, evenOver, normSq_keep, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']

theorem of_evenOver_ne_zero {i : ι} (h : evenOver E i ≠ 0) : E i := by_contra fun no => h (keep_of_not no _)

theorem evenOver_congr {i j : ι} (h : E i ↔ E j) : evenOver E i = evenOver E j := keep_congr h rfl

/-- The uniform superposition over a product of sets is a tensor product. -/
theorem evenOver_mul (e : μ ≃ ι × κ) {E : ι → Prop} {F : κ → Prop} {G : μ → Prop}
    (h : ∀ z, G z ↔ E (e z).1 ∧ F (e z).2) (z : μ) : evenOver E (e z).1 * evenOver F (e z).2 = evenOver G z := by
  have count : ∑ z, ind (G z) = (∑ i, ind (E i)) * ∑ k, ind (F k) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [h, Equiv.apply_symm_apply, ind_and]
  have nonneg : 0 ≤ ∑ i, ind (E i) := Finset.sum_nonneg fun i _ => ind_nonneg (E i)
  simp only [evenOver, count, Real.sqrt_mul nonneg, mul_inv, Complex.ofReal_mul]
  by_cases both : G z
  · rw [keep_of both, keep_of ((h z).1 both).1, keep_of ((h z).1 both).2]
  · rw [keep_of_not both, mul_eq_zero]
    exact (not_and_or.1 (mt (h z).2 both)).imp (keep_of_not · _) (keep_of_not · _)

theorem evenOver_eq [DecidableEq ι] (a : ι) : evenOver (· = a) = ket a := by
  funext i
  by_cases h : i = a <;> simp [evenOver, keep_apply, ind_eq, ket_def, h]

open Matrix Finset

theorem normSq_keep_const (E : ι → Prop) (c : ℝ) : normSq (keep E fun _ => c) = c ^ 2 * ∑ i, ind (E i) := by
  rw [normSq_keep, ← mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- A state with one nonnegative amplitude on `E`, and none elsewhere, is the uniform superposition over `E`. -/
theorem eq_evenOver {ψ : Ket ι} (state : IsState ψ) {c : ℝ} (nonneg : 0 ≤ c) (h : ψ = keep E fun _ => c) :
    ψ = evenOver E := by
  have amplitude : c = (√(∑ i, ind (E i)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Real.sqrt_sq nonneg, ← Real.sqrt_mul (sq_nonneg c), ← normSq_keep_const, ← h, state, Real.sqrt_one]
  rw [h, amplitude, evenOver]

theorem evenOver_true : evenOver (fun _ : ι => True) = uniformKet ι := by
  funext i
  simp [evenOver, keep_apply, ind, uniformKet]

theorem evenOver_range [Nonempty κ] [DecidableEq ι] {f : κ → ι} (h : f.Injective) :
    evenOver (fun i => ∃ k, f k = i) = basisMap f *ᵥ uniformKet κ := by
  classical
  refine (eq_evenOver ((isIsometry_basisMap h).isState_mulVec isState_uniformKet)
    (inv_nonneg.2 (Real.sqrt_nonneg (Fintype.card κ))) (funext fun i => ?_)).symm
  by_cases hi : ∃ k, f k = i
  · rw [keep_of (E := fun i => ∃ k, f k = i) hi, ← hi.choose_spec, basisMap_mulVec_image h]
    rfl
  · rw [keep_of_not (E := fun i => ∃ k, f k = i) hi]
    exact sum_eq_zero fun k _ => mul_eq_zero_of_left (ite_eq_right fun e => hi ⟨k, e.symm⟩) _

/-- The uniform superposition over a set is close to the one over a large subset. -/
theorem normSq_evenOver_sub {A B : Finset ι} (sub : B ⊆ A) (h : B.Nonempty) :
    normSq (evenOver (· ∈ A) - evenOver (· ∈ B)) ≤ 2 * (1 - #B / #A) := by
  classical
  have count (A : Finset ι) : ∑ i, ind (i ∈ A) = #A := by simp [ind_eq]
  have smaller : (√(#A))⁻¹ ≤ (√(#B))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 h.card_pos)) (Real.sqrt_le_sqrt (Nat.cast_le.2 (card_le_card sub)))
  -- On `B` the amplitudes are `a ≤ b`, and then `(a - b)² + 2 a² ≤ a² + b²`.
  have termwise : normSq (evenOver (· ∈ A) - evenOver (· ∈ B)) + 2 * normSq (keep (· ∈ B) fun _ => ((√(#A))⁻¹ : ℝ)) ≤
      normSq (evenOver (· ∈ A)) + normSq (evenOver (· ∈ B)) := by
    simp only [normSq, mul_sum, ← sum_add_distrib, evenOver, count]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ B
    · simp only [Pi.sub_apply, keep_apply, hi, sub hi, ite_true, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_left smaller (inv_nonneg.2 (Real.sqrt_nonneg #A))]
    · simp [keep_apply, hi]
  rw [isState_evenOver (E := (· ∈ B)) h, isState_evenOver (E := (· ∈ A)) (h.mono sub), normSq_keep_const, count,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← div_eq_inv_mul] at termwise
  linarith

end QuantumIdealCipher
