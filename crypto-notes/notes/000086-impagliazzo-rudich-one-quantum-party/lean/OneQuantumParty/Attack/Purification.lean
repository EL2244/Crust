import Shared.Quantum.Mixed.Channels
import Shared.Quantum.Queries.Basic
import OneQuantumParty.Definitions.Protocols
import OneQuantumParty.Picture.Tests

/-!
# Purifying Alice

In the proof, Alice's state is a vector on her memory `A` together with an auxiliary register `E`, on which she does not
act. Whatever she discards is added to `E`.
-/

noncomputable section
namespace OneQuantumParty
open Finset Matrix Shared.Quantum
open scoped Kronecker ComplexOrder
variable {A E α Ω : Type} [Fintype E]

/-- The state of Alice's memory. -/
def reduced (ψ : Ket (A × E)) : Op A := traceRight (ketbra ψ ψ)

theorem reduced_apply (ψ : Ket (A × E)) (i j : A) : reduced ψ i j = ∑ e, ψ (i, e) * star (ψ (j, e)) := rfl

variable [Fintype A]

theorem posSemidef_reduced (ψ : Ket (A × E)) : (reduced ψ).PosSemidef := posSemidef_traceRight (posSemidef_ketbra ψ)

theorem trace_reduced (ψ : Ket (A × E)) : (reduced ψ).trace.re = normSq ψ := by
  rw [reduced, trace_traceRight, trace_ketbra_self, Complex.ofReal_re]

variable [DecidableEq E]

theorem reduced_mulVec (L : Op A) (ψ : Ket (A × E)) : reduced (L ⊗ₖ (1 : Op E) *ᵥ ψ) = L * reduced ψ * Lᴴ := by
  rw [reduced, ← conj_ketbra, traceRight_conj_kronecker_one, reduced]

/-- On the purification, a measurement has one operator for each outcome, as in Section 7.1. -/
theorem purify_instrument [DecidableEq A] [Fintype α] {Φ : α → Op A → Op A} (h : IsInstrument Φ) (E : Type) [Fintype E]
    [DecidableEq E] : ∃ (d : ℕ) (L : α → Matrix (A × Fin d × E) (A × E) ℂ),
      (∀ ψ, ∑ a, normSq (L a *ᵥ ψ) = normSq ψ) ∧ ∀ a ψ, Φ a (reduced ψ) = reduced (L a *ᵥ ψ) := by
  obtain ⟨d, K, -, kraus⟩ := id h
  let L (a : α) : Matrix (A × Fin d × E) (A × E) ℂ := of fun z => (K a z.2.1 ⊗ₖ (1 : Op E)) (z.1, z.2.2)
  have same (a : α) (ψ : Ket (A × E)) : Φ a (reduced ψ) = reduced (L a *ᵥ ψ) := by
    ext i j
    rw [kraus, Matrix.sum_apply, reduced_apply, Fintype.sum_prod_type]
    exact sum_congr rfl fun e _ => by rw [← reduced_mulVec]; rfl
  refine ⟨d, L, fun ψ => ?_, same⟩
  simp only [← trace_reduced, ← same]
  rw [← h.sum_trace, Complex.re_sum]

theorem purify_channel [DecidableEq A] {Φ : Op A → Op A} (h : IsChannel Φ) (E : Type) [Fintype E] [DecidableEq E] :
    ∃ (d : ℕ) (L : Matrix (A × Fin d × E) (A × E) ℂ),
      (∀ ψ, normSq (L *ᵥ ψ) = normSq ψ) ∧ ∀ ψ, Φ (reduced ψ) = reduced (L *ᵥ ψ) := by
  obtain ⟨d, L, total, same⟩ := purify_instrument (Φ := fun _ : Unit => Φ)
    (isInstrument_iff.2 ⟨fun _ => h.hasKraus, by simpa using h.trace_eq⟩) E
  exact ⟨d, L (), by simpa using total, same ()⟩

/-! ## One query -/

variable {X Y W : Type} [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [DecidableEq W]

/-- A quantum query, on the purification. -/
def queryOp (H : X → Y) : Op (Memory X Y W × E) := standardOracle H ⊗ₖ (1 : Op W) ⊗ₖ (1 : Op E)

variable [Fintype X] [Fintype Y] [Fintype W]

theorem quantumQuery_reduced (H : X → Y) (ψ : Ket (Memory X Y W × E)) :
    quantumQuery H (reduced ψ) = reduced (queryOp H *ᵥ ψ) := (reduced_mulVec _ ψ).symm

@[simp] theorem normSq_queryOp (H : X → Y) (ψ : Ket (Memory X Y W × E)) : normSq (queryOp H *ᵥ ψ) = normSq ψ :=
  (((isUnitary_standardOracle H).kronecker isUnitary_one).kronecker isUnitary_one).normSq_mulVec ψ

theorem queryOp_mulVec (H : X → Y) (ψ : Ket (Memory X Y W × E)) (x : X) (y : Y) (w : W) (e : E) :
    (queryOp H *ᵥ ψ) (((x, y), w), e) = ψ (((x, y - H x), w), e) := by
  rw [queryOp, kronecker_one_mulVec, kronecker_one_mulVec, standardOracle_mulVec]

/-- Queries to two oracles differ only by the amplitude on the points where the oracles differ. -/
theorem normSq_queryOp_sub_le (H H' : X → Y) (ψ : Ket (Memory X Y W × E)) :
    normSq (queryOp H *ᵥ ψ - queryOp H' *ᵥ ψ) ≤
      4 * ∑ z, (if H z.1.1.1 ≠ H' z.1.1.1 then 1 else 0) * ‖ψ z‖ ^ 2 := by
  let φ : Ket (Memory X Y W × E) := fun z => if H z.1.1.1 ≠ H' z.1.1.1 then ψ z else 0
  have only : queryOp H *ᵥ ψ - queryOp H' *ᵥ ψ = queryOp H *ᵥ φ - queryOp H' *ᵥ φ := by
    funext ⟨⟨⟨x, y⟩, w⟩, e⟩
    by_cases h : H x = H' x <;> simp [queryOp_mulVec, φ, h]
  have size : ∑ z, (if H z.1.1.1 ≠ H' z.1.1.1 then 1 else 0) * ‖ψ z‖ ^ 2 = normSq φ :=
    sum_congr rfl fun z _ => by by_cases h : H z.1.1.1 = H' z.1.1.1 <;> simp [φ, h]
  rw [only, size]
  linarith [normSq_add (queryOp H *ᵥ φ) (queryOp H' *ᵥ φ), normSq_sub (queryOp H *ᵥ φ) (queryOp H' *ᵥ φ),
    normSq_nonneg (queryOp H *ᵥ φ + queryOp H' *ᵥ φ), normSq_queryOp H φ, normSq_queryOp H' φ]

/-- **A query barely notices a sparse change** of the oracle that is independent of Alice's state. -/
theorem ex_test_queryOp_le (μ : Law Ω) {f : Ω → Ket (Memory X Y W × E) → ℝ} (test : ∀ ω, IsTest (f ω))
    {H H' : Ω → X → Y} {γ : ℝ} (hγ : 0 < γ) (sparse : ∀ x, (μ.pr fun ω => H ω x ≠ H' ω x) ≤ γ ^ 2)
    (ψ : Ket (Memory X Y W × E)) :
    (μ.ex fun ω => f ω (queryOp (H ω) *ᵥ ψ)) ≤ (μ.ex fun ω => f ω (queryOp (H' ω) *ᵥ ψ)) + 4 * γ * normSq ψ := by
  have close : (μ.ex fun ω => normSq (queryOp (H ω) *ᵥ ψ - queryOp (H' ω) *ᵥ ψ)) ≤ 4 * (γ ^ 2 * normSq ψ) := by
    refine (μ.ex_mono fun ω => normSq_queryOp_sub_le _ _ ψ).trans ?_
    rw [Law.ex_const_mul, Law.ex_sum, normSq, mul_sum _ _ (γ ^ 2)]
    gcongr with z
    rw [Law.ex_mul_const, ← Law.pr_eq]
    gcongr
    exact sparse _
  have tested := μ.ex_mono fun ω => (test ω).le_add hγ (queryOp (H ω) *ᵥ ψ) (queryOp (H' ω) *ᵥ ψ)
  simp only [Law.ex_add, Law.ex_div_const, normSq_queryOp, Law.ex_const] at tested
  have : (μ.ex fun ω => normSq (queryOp (H ω) *ᵥ ψ - queryOp (H' ω) *ᵥ ψ)) / (2 * γ) ≤ 2 * γ * normSq ψ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end OneQuantumParty
