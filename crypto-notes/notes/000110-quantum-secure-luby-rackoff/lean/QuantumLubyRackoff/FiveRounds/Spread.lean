import QuantumLubyRackoff.Method.Rms

/-! # Uniform superpositions over disjoint sets

The map Ψ sends an ideal database `I` to the uniform superposition over a set `S I` of real databases. If a real database can
be read back in only one way, these sets are disjoint, and so Ψ is a contraction. This is the step that fails with one round
fewer. Adding an entry with a uniform answer to an ideal database is a map of the same kind. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Matrix Finset Shared.Quantum
open scoped Function
variable {ι κ : Type} [DecidableEq κ] {S : ι → Finset κ} {D : κ} {I : ι}

/-- Maps |I⟩ to the uniform superposition over `S I`, or to 0 if that set is empty. -/
def spread (S : ι → Finset κ) : Matrix κ ι ℂ := of fun D I => if D ∈ S I then ((√(#(S I)) : ℝ) : ℂ)⁻¹ else 0

theorem mem_of_spread_ne_zero (h : spread S D I ≠ 0) : D ∈ S I := (ite_ne_right_iff.1 h).1

variable [Fintype ι]

theorem spread_mulVec_of_mem (hS : Pairwise (Disjoint on S)) (h : D ∈ S I) (ψ : Ket ι) :
    (spread S *ᵥ ψ) D = ψ I / (√(#(S I)) : ℝ) := by
  refine (Fintype.sum_eq_single I fun I' ne => ?_).trans ?_
  · simp [spread, disjoint_right.1 (hS ne) h]
  · simp [spread, h, div_eq_inv_mul]

theorem spread_mulVec_of_notMem (h : ∀ I, D ∉ S I) (ψ : Ket ι) : (spread S *ᵥ ψ) D = 0 :=
  sum_eq_zero fun I _ => by simp [spread, h I]

theorem exists_of_spread_mulVec_ne_zero {ψ : Ket ι} (h : (spread S *ᵥ ψ) D ≠ 0) : ∃ I, D ∈ S I ∧ ψ I ≠ 0 := by
  obtain ⟨I, -, hI⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨I, mem_of_spread_ne_zero (left_ne_zero_of_mul hI), right_ne_zero_of_mul hI⟩

theorem spread_mulVec_ket [DecidableEq ι] (h : S I = {D}) : spread S *ᵥ ket I = ket D := by
  ext D'
  simp [spread, h, ket_apply]

variable [Fintype κ]

/-- The probability of an event after spreading. -/
theorem normSq_proj_spread (hS : Pairwise (Disjoint on S)) (P : κ → Prop) [DecidablePred P] (ψ : Ket ι) :
    normSq (proj P *ᵥ spread S *ᵥ ψ) = ∑ I, (#{D ∈ S I | P D} / #(S I) : ℝ) * ‖ψ I‖ ^ 2 := by
  have entry (D : κ) : ‖(proj P *ᵥ spread S *ᵥ ψ) D‖ ^ 2 = ∑ I, if D ∈ {D ∈ S I | P D} then ‖ψ I‖ ^ 2 / #(S I) else 0 := by
    rw [proj_mulVec]
    by_cases! h : ∃ I, D ∈ S I
    · obtain ⟨I, h⟩ := h
      rw [Fintype.sum_eq_single I fun I' ne => by simp [disjoint_right.1 (hS ne) h], spread_mulVec_of_mem hS h]
      by_cases hP : P D <;> simp [h, hP, div_pow]
    · simp [spread_mulVec_of_notMem h, h]
  rw [normSq, sum_congr rfl fun D _ => entry D, sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

/-- Spreading loses only the part of the state whose sets are empty. -/
theorem normSq_spread (hS : Pairwise (Disjoint on S)) (ψ : Ket ι) :
    normSq (spread S *ᵥ ψ) = outcomeProb ψ fun I => (S I).Nonempty := by
  rw [← outcomeProb_true, outcomeProb_eq_normSq, normSq_proj_spread hS, outcomeProb_eq]
  refine sum_congr rfl fun I _ => ?_
  rcases (S I).eq_empty_or_nonempty with h | h
  · simp [h]
  · simp [h, h.ne_empty]

theorem norm₂_spread_le (hS : Pairwise (Disjoint on S)) (ψ : Ket ι) : ‖spread S *ᵥ ψ‖₂ ≤ ‖ψ‖₂ :=
  norm₂_le_norm₂.2 ((normSq_spread hS ψ).trans_le (outcomeProb_le_normSq _ _))

end QuantumLubyRackoff.Five
