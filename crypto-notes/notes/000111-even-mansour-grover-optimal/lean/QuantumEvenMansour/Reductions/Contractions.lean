import Shared.Quantum.Mixed.Density
import QuantumEvenMansour.Basic.Lengths

/-! # Complex contractions as real ones

An attacker's unitaries, its measurements and all our regrouping of its registers are linear contractions. Each is a real
contraction of the real and imaginary parts. -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Matrix Finset Shared.Quantum
open scoped ComplexOrder
variable {ι κ μ γ : Type}

/-- The real part (`false`) or the imaginary part (`true`). -/
def part (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

@[simp] theorem part_zero (b : Bool) : part b 0 = 0 := by simp [part]

theorem part_add (b : Bool) (z w : ℂ) : part b (z + w) = part b z + part b w := by cases b <;> simp [part]

theorem part_ofReal_mul (b : Bool) (c : ℝ) (z : ℂ) : part b (c * z) = c * part b z := by cases b <;> simp [part]

/-- A complex vector as a real vector of twice the dimension. -/
def toReal (v : Ket ι) : ι × Bool → ℝ := fun p => part p.2 (v p.1)

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype γ]

theorem sqLen_toReal (v : Ket ι) : sqLen (toReal v) = normSq v := by
  rw [sqLen, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [toReal, part, sq, add_comm]

/-- `L` is linear and lengthens no vector. -/
structure Contracts (L : Ket ι → Ket κ) : Prop extends IsLinearMap ℂ L where
  normSq_le : ∀ v, normSq (L v) ≤ normSq v

theorem Contracts.exists_matrix {L : Ket ι → Ket κ} (h : Contracts L) :
    ∃ M : Matrix (κ × Bool) (ι × Bool) ℝ, IsContraction M ∧ ∀ v, toReal (L v) = M *ᵥ toReal v := by
  classical
  let lift (u : ι × Bool → ℝ) : Ket ι := fun i => ⟨u (i, false), u (i, true)⟩
  have toReal_lift (u) : toReal (lift u) = u := by funext ⟨i, b⟩; cases b <;> rfl
  have lift_add (u v) : lift (u + v) = lift u + lift v := funext fun i => Complex.ext (by simp [lift]) (by simp [lift])
  have lift_smul (c : ℝ) (u) : lift (c • u) = (c : ℂ) • lift u :=
    funext fun i => Complex.ext (by simp [lift]) (by simp [lift])
  let f : (ι × Bool → ℝ) →ₗ[ℝ] κ × Bool → ℝ :=
    { toFun := fun u => toReal (L (lift u))
      map_add' := fun u v => by rw [lift_add, h.map_add]; exact funext fun p => part_add _ _ _
      map_smul' := fun c u => by rw [lift_smul, h.map_smul]; exact funext fun p => part_ofReal_mul _ _ _ }
  have acts (u) : LinearMap.toMatrix' f *ᵥ u = toReal (L (lift u)) := LinearMap.toMatrix'_mulVec f u
  refine ⟨LinearMap.toMatrix' f, fun u => ?_, fun v => (acts (toReal v)).symm⟩
  rw [acts, sqLen_toReal]
  exact (h.normSq_le _).trans_eq (by rw [← sqLen_toReal, toReal_lift])

theorem contracts_mulVec {V : Matrix κ ι ℂ} (h : ∀ v, normSq (V *ᵥ v) ≤ normSq v) : Contracts (V *ᵥ ·) :=
  ⟨V.mulVecLin.isLinear, h⟩

theorem contracts_unitary [DecidableEq ι] {U : Op ι} (h : IsUnitary U) : Contracts (U *ᵥ ·) :=
  contracts_mulVec fun v => (IsIsometry.normSq_mulVec h v).le

theorem sum_select_le (p : κ → Prop) [DecidablePred p] (f : κ → ι) (once : ∀ k k', p k → p k' → f k = f k' → k = k')
    {a : ι → ℝ} (nonneg : ∀ i, 0 ≤ a i) : ∑ k, (if p k then a (f k) else 0) ≤ ∑ i, a i := by
  classical
  rw [← sum_filter, ← sum_image (f := a) (g := f) fun k hk k' hk' => once k k' (by simpa using hk) (by simpa using hk')]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => nonneg i

/-- Moving amplitudes around, and using none of them twice. -/
theorem contracts_select (p : κ → Prop) [DecidablePred p] (f : κ → ι) (once : ∀ k k', p k → p k' → f k = f k' → k = k') :
    Contracts fun (v : Ket ι) k => if p k then v (f k) else 0 where
  map_add u v := funext fun k => by by_cases h : p k <;> simp [h]
  map_smul c v := funext fun k => by by_cases h : p k <;> simp [h]
  normSq_le v := (sum_select_le p f once fun i => sq_nonneg ‖v i‖).trans'
    (sum_le_sum fun k _ => by by_cases h : p k <;> simp [h])

/-- A contraction controlled by another register. -/
theorem contracts_blocks {L : γ → Ket ι → Ket κ} (h : ∀ g, Contracts (L g)) :
    Contracts fun (v : Ket (γ × ι)) (p : γ × κ) => L p.1 (fun i => v (p.1, i)) p.2 where
  map_add u v := funext fun p => congrFun ((h p.1).map_add (fun i => u (p.1, i)) fun i => v (p.1, i)) p.2
  map_smul c v := funext fun p => congrFun ((h p.1).map_smul c fun i => v (p.1, i)) p.2
  normSq_le v := by
    rw [normSq_eq_sum_fst, normSq_eq_sum_fst v]
    exact sum_le_sum fun g _ => (h g).normSq_le fun i => v (g, i)

/-- The probability of an outcome is the squared length after a contraction. -/
theorem exists_contracts_of_isEffect [DecidableEq ι] {M : Op ι} (h : IsEffect M) :
    ∃ L : Ket ι → Ket ι, Contracts L ∧ ∀ v, expectation M (ketbra v v) = normSq (L v) := by
  obtain ⟨B, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 h.posSemidef
  have born (v : Ket ι) : expectation (Bᴴ * B) (ketbra v v) = normSq (B *ᵥ v) := by
    rw [expectation_ketbra, ← mulVec_mulVec, ← braket_mulVec_left, normSq_eq_re]
  refine ⟨_, contracts_mulVec fun v => ?_, born⟩
  rw [← born, normSq_eq_re, ← trace_ketbra]
  exact h.expectation_le_trace (posSemidef_ketbra v)

end QuantumEvenMansour.Reduction
