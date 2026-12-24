import MatchingSDP.Lifting.Alternation
import MatchingSDP.Lifting.Rescaling

/-!
# A small factorization gives a sum of squares with small coefficients (Section 5.6, Step 3)

We rescale the factorization, merge the averages of its row matrices into `W`, and take the trace against the column
matrix. -/

namespace MatchingSDP

open Finset Matrix

/-- The matrix `H` of the traces of the blocks of `W` against `B`. -/
theorem exists_blockTraces {T m : Type} [Fintype T] [Fintype m] {W : Matrix (T × m) (T × m) ℝ} {B : Matrix m m ℝ}
    (hW : W.PosSemidef) (hB : B.PosSemidef) :
    ∃ H : Matrix T T ℝ, H.PosSemidef ∧ (∀ t t', |H t t'| ≤ ‖W‖_F * ‖B‖_F) ∧
      ∀ p, (compress p W * B).trace = ∑ t, ∑ t', p t * H t t' * p t' := by
  classical
  let block (t t' : T) := W.submatrix (Prod.mk t) (Prod.mk t')
  have form (p) : (compress p W * B).trace = ∑ t, ∑ t', p t * (block t t' * B).trace * p t' := by
    have : compress p W = ∑ t, ∑ t', (p t * p t') • block t t' := by ext; simp [compress, block, Matrix.sum_apply]
    simp only [this, sum_mul, trace_sum, smul_mul_assoc, trace_smul, smul_eq_mul, mul_right_comm]
  have psd (p) : (compress p W).PosSemidef := by
    convert hW.conjTranspose_mul_mul_same (.of fun (a : T × m) i => if a.2 = i then p a.1 else 0) using 1
    ext i j
    simp [compress, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite, sum_mul]
    exact sum_comm.trans (by simp only [mul_right_comm])
  refine ⟨.of fun t t' => (block t t' * B).trace, posSemidef_iff_sum_nonneg.2 ⟨fun t t' => ?_, fun p => ?_⟩,
    fun t t' => ?_, form⟩
  · have : block t' t * B = (B * block t t')ᴴ := by rw [conjTranspose_mul, conjTranspose_submatrix, hW.1, hB.1]
    rw [of_apply, of_apply, this, trace_conjTranspose, star_trivial, trace_mul_comm]
  · exact ((psd p).trace_mul_nonneg hB).trans_eq (form p)
  · exact (norm_trace_mul_le_frobeniusNorm (block t t') B).trans (mul_le_mul_of_nonneg_right
      (frobeniusNorm_submatrix_le W (Prod.mk_right_injective t) (Prod.mk_right_injective t')) B.frobeniusNorm_nonneg)

variable {V Key Table : Type} [Fintype V] [DecidableEq V] [Finite Key] [Nonempty Key] [Finite Table] {d r : ℕ}
  {α γ Λ ρ μ : ℝ}

/-- **Equation (5.3).** Let `S` have a row for each tuple of tables, a column for each tuple of keys, and a psd
factorization of size `r`. In some column, the average over the tables that hide `s` is a psd quadratic form in the
weights of `s`, with coefficients at most `ρ^v r μ`. -/
theorem exists_sum_of_squares (hΛ : Λ ≠ 0) (hρ : roundCost d α γ Λ ≤ ρ) (g : V → Gadget Key Table d)
    (hides : ∀ u, (g u).Hides α γ) {S : Matrix (V → Table) (V → Key) ℝ} (factors : HasPsdFactorization S r)
    (hμ : 0 < μ) (entries : ∀ x φ, S x φ ≤ μ) :
    ∃ (φ : V → Key) (H : Matrix (V → Bits d) (V → Bits d) ℝ), H.PosSemidef ∧
      (∀ σ σ', |H σ σ'| ≤ ρ ^ Fintype.card V * r * μ) ∧
      ∀ s, (Law.pi fun u => (g u).encode (φ u) (s u)).ex (S · φ) =
        ∑ σ, ∑ σ', weights Λ s σ * H σ σ' * weights Λ s σ' := by
  have ρ₀ : 0 ≤ ρ := roundCost_nonneg.trans hρ
  obtain ⟨A, B, hA, hB, entry⟩ := factors.rescale hμ entries
  obtain ⟨W, merged⟩ := exists_merged hΛ hρ g hides A fun x => (hA x).1
  -- For some keys, `W` is no larger than on average.
  obtain ⟨φ, typical⟩ := ((unif Key).iid V).exists_le_ex (‖W ·‖_F ^ 2)
  have normW : ‖W φ‖_F ≤ ρ ^ Fintype.card V * r := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (typical.trans (merged.norm_le.trans ?_))
    rw [mul_pow, pow_right_comm]
    gcongr
    exact Law.ex_le_const _ fun x =>
      pow_le_pow_left₀ (frobeniusNorm_nonneg _) ((norm_le_trace (hA x).1).trans (hA x).2) 2
  obtain ⟨H, psd, small, form⟩ := exists_blockTraces (merged.psd φ) (hB φ).1
  refine ⟨φ, H, psd, fun σ σ' => (small σ σ').trans ?_, fun s => ?_⟩
  · exact mul_le_mul normW ((norm_le_trace (hB φ).1).trans (hB φ).2) (frobeniusNorm_nonneg _) (by positivity)
  · simp only [entry, ← form, ← merged.average_eq, trace_average_mul]

end MatchingSDP
