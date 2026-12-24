import Shared.Quantum.Mixed.Channels
import Shared.Quantum.Queries.Basic
import OneQuantumParty.Definitions.QuantumProtocols

/-! # Queries are channels, and computations are measurements -/

noncomputable section
namespace OneQuantumParty.NormalForm
open Matrix Shared.Quantum
open scoped Kronecker
variable {X Y W M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- The point is measured, with the outcome `x`. -/
def atPoint (x : X) (ρ : Op (Memory X Y W)) : Op (Memory X Y W) :=
  proj (fun z : Memory X Y W => z.1.1 = x) * ρ * proj fun z : Memory X Y W => z.1.1 = x

theorem atPoint_apply (x : X) (ρ : Op (Memory X Y W)) (z z' : Memory X Y W) :
    atPoint x ρ z z' = if z.1.1 = x ∧ z'.1.1 = x then ρ z z' else 0 := by
  by_cases h : z.1.1 = x <;> by_cases h' : z'.1.1 = x <;> simp [atPoint, proj, mul_diagonal, diagonal_mul, h, h']

theorem isInstrument_atPoint : IsInstrument (atPoint : X → Op (Memory X Y W) → _) := by
  have total := (isPOVM_proj fun z : Memory X Y W => z.1.1).sum_eq_one
  have h := isInstrument_kraus (K := fun x => proj fun z : Memory X Y W => z.1.1 = x)
    (by simpa only [conjTranspose_proj, proj_mul_proj, and_self] using total)
  simp only [conjTranspose_proj] at h
  exact h

variable [AddCommGroup Y]

theorem quantumQuery_apply (H : X → Y) (ρ : Op (Memory X Y W)) (z z' : Memory X Y W) :
    quantumQuery H ρ z z' = ρ ((z.1.1, z.1.2 - H z.1.1), z.2) ((z'.1.1, z'.1.2 - H z'.1.1), z'.2) := by
  have entry (z u : Memory X Y W) :
      (standardOracle H ⊗ₖ (1 : Op W)) z u = if u = ((z.1.1, z.1.2 - H z.1.1), z.2) then 1 else 0 := by
    obtain ⟨⟨x, y⟩, w⟩ := z
    obtain ⟨⟨x', y'⟩, w'⟩ := u
    simp only [kronecker_apply, standardOracle, basisMap_apply, Matrix.one_apply, Prod.mk.injEq, eq_sub_iff_add_eq]
    grind
  simp only [quantumQuery, Matrix.mul_apply, conjTranspose_apply, entry]
  simp [apply_ite (starRingEnd ℂ)]

theorem isChannel_quantumQuery (H : X → Y) : IsChannel (quantumQuery H : Op (Memory X Y W) → _) :=
  (IsIsometry.kronecker (isUnitary_standardOracle H) isUnitary_one).isChannel

theorem isChannel_classicalQuery (H : X → Y) : IsChannel (classicalQuery H : Op (Memory X Y W) → _) :=
  (isChannel_quantumQuery H).comp isInstrument_atPoint.isChannel_sum

/-- Once the point has been measured, the query needs only the one value of the oracle at that point. -/
theorem classicalQuery_eq_sum (H : X → Y) (ρ : Op (Memory X Y W)) :
    classicalQuery H ρ = ∑ x, quantumQuery (fun _ => H x) (atPoint x ρ) := by
  refine ((isChannel_quantumQuery H).hasKraus.map_sum _ (atPoint · ρ)).trans (Finset.sum_congr rfl fun x _ => ?_)
  ext z z'
  simp only [quantumQuery_apply, atPoint_apply]
  split_ifs with h
  · rw [h.1, h.2]
  · rfl

variable [Fintype M] [Fintype K] (A : Machine X Y M K)

/-- What a machine does just before the oracle acts: it measures the point if its queries are classical. -/
def prepare (ρ : Op (Memory X Y A.Work)) : Op (Memory X Y A.Work) :=
  if A.queriesClassically then ∑ x, atPoint x ρ else ρ

theorem isChannel_prepare : IsChannel (prepare A) := by
  by_cases h : A.queriesClassically
  · exact isInstrument_atPoint.isChannel_sum.congr fun ρ => (ite_eq_left h).symm
  · exact isChannel_id.congr fun ρ => (ite_eq_right h).symm

theorem quantumQuery_prepare (H : X → Y) (ρ : Op (Memory X Y A.Work)) : quantumQuery H (prepare A ρ) = A.query H ρ := by
  unfold prepare Machine.query
  split_ifs <;> rfl

theorem isChannel_query (H : X → Y) : IsChannel (A.query H) :=
  ((isChannel_quantumQuery H).comp (isChannel_prepare A)).congr (quantumQuery_prepare A H)

/-- With any oracle, a computation is a measurement. -/
theorem isInstrument_run {A α : Type} [Fintype A] [DecidableEq A] [Fintype α] {Q : Op A → Op A} (query : IsChannel Q)
    (c : Computation A α) : IsInstrument (c.run Q) := by
  induction c with
  | last Φ valid => exact valid
  | step Φ valid next ih =>
    refine isInstrument_iff.2 ⟨fun a => ?_, fun ρ => ?_⟩
    · exact (valid.hasKraus (some a)).add ((ih.hasKraus a).comp (query.hasKraus.comp (valid.hasKraus none)))
    · simp only [Computation.run, trace_add, Finset.sum_add_distrib, ih.sum_trace, query.trace_eq]
      rw [← valid.sum_trace ρ, Fintype.sum_option, add_comm]

end OneQuantumParty.NormalForm
