import QuantumLubyRackoff.FourRounds.PartialEntries
import QuantumLubyRackoff.Method.Hybrid

/-! # Quantities that a query can hardly change

Let B be an operator on ideal databases that vanishes on the empty one, and let B_x consist of its terms that act on the cell
x. A query at x commutes with B − B_x. So if every B_x is small, then B stays small on the states of the ideal world. This is
Step 2 in the proof of Lemma 12.2. The operator B also writes a label `l : Λ` to a new register, so it is a family `B l`. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
set_option synthInstance.maxSize 512
variable {G Λ W : Type} [Fintype G] [DecidableEq G] [Fintype Λ] [Fintype W] [DecidableEq W]

/-- A joint state of the attacker and the purified random function. -/
abbrev IdealState (G W : Type) : Type := Ket (Joint (G × G) (G × G) W (G × G → G × G))

/-- Compresses the random function and applies the family `B`. -/
def stack (B : Λ → Op (Table G)) : Matrix (Λ × Table G) (G × G → G × G) ℂ := of fun p => (B p.1 * embedTable (G := G)) p.2

omit [Fintype Λ] in
theorem stack_mulVec (B : Λ → Op (Table G)) (φ : Ket (G × G → G × G)) (p : Λ × Table G) :
    (stack B *ᵥ φ) p = (B p.1 *ᵥ embedTable *ᵥ φ) p.2 := by
  rw [mulVec_mulVec]
  rfl

/-- The norm that results from applying the family `B x` when the query register holds `x`. -/
def normAfter (B : G × G → Λ → Op (Table G)) (ζ : IdealState G W) : ℝ := ‖atQuery (fun x => stack (B x)) *ᵥ ζ‖₂

theorem normAfter_eq (B : G × G → Λ → Op (Table G)) (ζ : IdealState G W) :
    normAfter B ζ = √(∑ w, ∑ l, normSq (B w.1.1 l *ᵥ embedTable *ᵥ fun ω => ζ (w, ω))) := by
  rw [normAfter, norm₂_eq_sqrt, normSq_eq_sum_fst]
  simp only [normSq_eq_sum_fst, atQuery, controlled_mulVec, stack_mulVec]

theorem abs_normAfter_sub_le (B B' : G × G → Λ → Op (Table G)) (ζ : IdealState G W) :
    |normAfter B ζ - normAfter (fun x l => B x l - B' x l) ζ| ≤ normAfter B' ζ := by
  refine (abs_norm₂_sub_le _ _).trans_eq (congrArg _ (funext fun p => ?_))
  simp only [Pi.sub_apply, atQuery, controlled_mulVec, stack_mulVec, sub_mulVec, sub_sub_cancel]

variable [AddCommGroup G] [DecidableEq Λ]

/-- Operators that ignore the queried cell do not notice the query. -/
theorem normAfter_answer {B : G × G → Λ → Op (Table G)} (ignores : ∀ x l, Ignores x (B x l)) (ζ : IdealState G W) :
    normAfter B (answer id *ᵥ ζ) = normAfter B ζ := by
  have decompressed (ζ : IdealState G W) : normAfter B ζ = normAfter (fun x l => onCell x decompressCell * B x l) ζ := by
    simp only [normAfter_eq, ← mulVec_mulVec, (isUnitary_decompressCell.onCell _).normSq_mulVec]
  rw [decompressed, decompressed, normAfter, ← answer_atQuery (read' := fun p x => invFun complete (p.2 x))]
  · exact (isUnitary_answer _).norm₂_mulVec _
  · intro x p ω ne
    have entry := stack_mulVec (fun l => onCell x decompressCell * B x l) (ket ω) p
    rw [mulVec_ket, ← mulVec_mulVec] at entry
    rw [(ignores x p.1).holds_answer (entry.symm.trans_ne ne), leftInverse_invFun complete_injective, id]

theorem growth {B : Λ → Op (Table G)} (touching : G × G → Λ → Op (Table G)) {η : ℕ → ℝ} (nonneg : ∀ t, 0 ≤ η t)
    (empty : ∀ l, B l *ᵥ ket Database.empty = 0) (ignores : ∀ x l, Ignores x (B l - touching x l))
    (bound : ∀ x t ψ, SizeLE t ψ → ∑ l, normSq (touching x l *ᵥ ψ) ≤ η t ^ 2 * normSq ψ)
    {t : ℕ} {ζ : IdealState G W} (reachable : Reachable id t ζ) :
    ∑ w, ∑ l, normSq (B l *ᵥ embedTable *ᵥ fun ω => ζ (w, ω)) ≤ totalError η t ^ 2 := by
  have near {t : ℕ} {ζ : IdealState G W} (h : Reachable id t ζ) :
      |normAfter (fun _ => B) ζ - normAfter (fun x l => B l - touching x l) ζ| ≤ η t := by
    refine (abs_normAfter_sub_le _ touching ζ).trans ?_
    rw [normAfter_eq, Real.sqrt_le_left (nonneg t)]
    refine (sum_le_sum fun w _ => bound _ t _ (sizeLE_embedTable (h.degreeLE w))).trans_eq ?_
    simp only [isIsometry_embedTable.normSq_mulVec]
    rw [← mul_sum, ← normSq_eq_sum_fst, h.isState.normSq_eq, mul_one]
  suffices normAfter (fun _ => B) ζ ≤ totalError η t from (Real.sqrt_le_iff.1 ((normAfter_eq _ _).symm.trans_le this)).2
  induction reachable with
  | @start φ _ =>
    have start (w) : (fun ω => tensor φ (uniformKet (G × G → G × G)) (w, ω)) = φ w • uniformKet _ := rfl
    simp only [normAfter_eq, start, mulVec_smul, embedTable_uniform, empty]
    simp [totalError]
  | @query t ζ before ih =>
    rw [totalError, sum_range_succ, ← totalError]
    linarith [(abs_le.1 (near before)).1, (abs_le.1 (near before.query)).2, normAfter_answer ignores ζ]
  | unitary hU _ ih => rwa [normAfter, ← onAttacker_onMemory, (isUnitary_onAttacker hU).norm₂_mulVec]

end QuantumLubyRackoff.Four
