import QuantumMerkle.Quantum.JointState

/-!
# The multiplicative adversary method

The hidden value `ω` is held in superposition beside the algorithm, and we follow `‖M ψ‖²` for the joint state `ψ` and a matrix
`M` that acts on `ω`. This weight is small at the start, grows by a bounded factor in a query, and at the end is at least the
algorithm's correlation with the bit that it has to guess. These are the three steps in the proofs of Lemmas 5.7 and 6.2. For
the XOR of several independent problems, the matrices are tensored.
-/

noncomputable section
namespace QuantumMerkle.Adversary
open Matrix Complexity Cryptography Shared.Quantum
open scoped Kronecker
variable {Ω X : Type} [Fintype Ω] [DecidableEq Ω] {b : ℕ}

/-- The problem is to guess `secret ω` from the oracle `H ω`. The weight starts at `a` or less, a query multiplies it by at most
`κ²`, and `M` leaves the correlation with the secret unchanged. -/
structure IsMultiplicative (μ : Law Ω) (H : Ω → X → Str b) (secret : Ω → F2) (a κ : ℝ) (M : Op Ω) : Prop where
  start : normSq (M *ᵥ lawKet μ) ≤ a
  query : ∀ x y, ∃ V : Op Ω, V.opNorm ≤ κ ∧ M * signs (fun ω => y ⬝ᵥ H ω x) = V * M
  final : Mᴴ * signs secret * M = signs secret

namespace IsMultiplicative
variable {μ : Law Ω} {H : Ω → X → Str b} {secret : Ω → F2} {a κ : ℝ} {M : Op Ω}

/-- The final step, for one outcome of the algorithm's measurement. -/
theorem abs_sum_le (h : IsMultiplicative μ H secret a κ M) (v : Ket Ω) :
    |∑ ω, bitSign (secret ω) * ‖v ω‖ ^ 2| ≤ normSq (M *ᵥ v) := by
  have mean (v : Ket Ω) : ∑ ω, bitSign (secret ω) * ‖v ω‖ ^ 2 = (braket v (signs secret *ᵥ v)).re := by
    rw [braket_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [signs, mulVec_diagonal, mul_left_comm, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [mean, ← h.final, ← mulVec_mulVec, ← mulVec_mulVec, ← braket_mulVec_left, ← mean]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [normSq, abs_mul, abs_bitSign])

variable [Fintype X] [DecidableEq X]

/-- An algorithm with `T` queries has correlation at most `a κ ^ (2 T)` with the secret. -/
theorem correlation_le (h : IsMultiplicative μ H secret a κ M) (A : QueryAlgorithm (X × Str b) Bool) :
    |μ.ex fun ω => bitSign (secret ω) * (1 - 2 * A.acceptance (standardOracle (H ω)))| ≤ a * (κ ^ 2) ^ A.queries := by
  have weight (v : Ket Ω) : meanIn v (Mᴴ * M) = normSq (M *ᵥ v) := by
    rw [meanIn, normSq_eq_re, braket_mulVec_left, mulVec_mulVec]
  have query (x y v) : normSq (M *ᵥ signs (y ⬝ᵥ H · x) *ᵥ v) ≤ κ ^ 2 * normSq (M *ᵥ v) := by
    obtain ⟨V, norm, comm⟩ := h.query x y
    rw [mulVec_mulVec, comm, ← mulVec_mulVec, ← norm₂_sq, ← norm₂_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm₂_nonneg _) (l2Norm_mulVec_le_of_opNorm_le norm _) 2
  have grows (t : ℕ) : jointMean (Mᴴ * M) (jointState μ H A t) ≤ a * (κ ^ 2) ^ t := by
    induction t with
    | zero => simpa [jointMean_start, weight] using h.start
    | succ t ih =>
      grw [jointMean_succ_le μ H A (κ := κ ^ 2) (η := 0) (by simpa only [weight, zero_mul, add_zero] using query), ih]
      exact le_of_eq (by ring)
  have measured (ω : Ω) : μ.mass ω * (bitSign (secret ω) * (1 - 2 * A.acceptance (standardOracle (H ω)))) =
      ∑ r, bitSign (A.output r) * (bitSign (secret ω) * ‖jointState μ H A A.queries ω r‖ ^ 2) := by
    have state := A.state_isState (isUnitary_standardOracle (H ω)) A.queries
    rw [QueryAlgorithm.acceptance, QueryAlgorithm.prob, ← state.pr_law, ← Law.ex_bitSign_bool, state.ex_law,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [jointState, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_lawKet_sq]
    ring
  simp only [Law.ex_eq_sum_mass, measured]
  rw [Finset.sum_comm]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)).trans (grows A.queries)
  rw [← Finset.mul_sum, abs_mul, abs_bitSign, one_mul, weight]
  exact h.abs_sum_le _

end IsMultiplicative

/-! ## The XOR of independent problems -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tensorPi_signs (f : ι → Ω → F2) : tensorPi (fun j => signs (f j)) = signs fun ω : ι → Ω => ∑ j, f j (ω j) := by
  ext ω ω'
  by_cases eq : ω = ω'
  · simp [tensorPi_apply, signs, eq, bitSign_sum]
  · obtain ⟨j, ne⟩ := Function.ne_iff.1 eq
    rw [signs, diagonal_apply_ne _ eq]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (diagonal_apply_ne _ ne)

theorem opNorm_on_one_factor_le (i : ι) (V : Op Ω) : (tensorPi fun j => if j = i then V else 1).opNorm ≤ V.opNorm := by
  let e := Equiv.funSplitAt i Ω
  have split : (tensorPi fun j => if j = i then V else 1) = (V ⊗ₖ (1 : Op ({j // j ≠ i} → Ω))).submatrix e e := by
    ext ω ω'
    rw [← tensorPi_one, tensorPi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i, ite_eq_left rfl]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [ite_eq_right j.2]; rfl)
  rw [split, opNorm_submatrix_equiv]
  exact opNorm_kronecker_one_le V

/-- The initial weights multiply, while a query still affects only one factor. -/
theorem IsMultiplicative.pi {μ : ι → Law Ω} {H : ι → Ω → X → Str b} {secret : Ω → F2} {a : ι → ℝ} {κ : ℝ} {M : ι → Op Ω}
    (h : ∀ j, IsMultiplicative (μ j) (H j) secret (a j) κ (M j)) :
    IsMultiplicative (Law.pi μ) (fun ω (x : ι × X) => H x.1 (ω x.1) x.2) (fun ω => ∑ j, secret (ω j)) (∏ j, a j) κ
      (tensorPi M) where
  start := by
    rw [lawKet_pi, tensorPi_mulVec_prod, normSq_prod fun j => M j *ᵥ lawKet (μ j)]
    exact Finset.prod_le_prod₀ (fun _ _ => normSq_nonneg _) fun j _ => (h j).start
  query := fun ⟨i, x⟩ y => by
    obtain ⟨V, norm, comm⟩ := (h i).query x y
    have one := tensorPi_signs fun j ω => if j = i then y ⬝ᵥ H i ω x else 0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at one
    refine ⟨_, (opNorm_on_one_factor_le i V).trans norm, ?_⟩
    rw [← one, tensorPi_mul, tensorPi_mul]
    refine congrArg tensorPi (funext fun j => ?_)
    by_cases eq : j = i
    · simpa [eq] using comm
    · simp [eq, signs]
  final := by
    rw [← tensorPi_signs fun _ => secret, conjTranspose_tensorPi, tensorPi_mul, tensorPi_mul]
    exact congrArg tensorPi (funext fun j => (h j).final)

end QuantumMerkle.Adversary
