import OneQuantumParty.NormalForm.Queries

/-!
# Dummy queries

To make a query that has no effect, Alice needs a larger memory. It holds her old memory, a spare query register and a
classical status, which is `none` while her computation runs and `some r` once it has stopped with the result `r`. While
it runs, the oracle sees her own query register. Afterwards it sees the spare one, which is maximally mixed and so stays
as it is.
-/

noncomputable section
namespace OneQuantumParty.NormalForm
open Matrix Shared.Quantum
open scoped Kronecker
variable {X Y W R : Type}

/-- The larger memory. -/
abbrev Padded (X Y W R : Type) := Memory X Y (Option R × Memory X Y W)

/-- Where it keeps the status, the old memory and the spare register. -/
def layout : Padded X Y W R ≃ Option R × Memory X Y W × X × Y where
  toFun
    | (own, none, spare, w) => (none, (own, w), spare)
    | (spare, some r, own, w) => (some r, (own, w), spare)
  invFun
    | (none, (own, w), spare) => (own, none, spare, w)
    | (some r, (own, w), spare) => (spare, some r, own, w)
  left_inv := by rintro ⟨_, _ | _, _, _⟩ <;> rfl
  right_inv := by rintro ⟨_ | _, ⟨_, _⟩, _⟩ <;> rfl

variable [Fintype X] [Fintype Y]

/-- Measure the status, and take out the old memory. -/
def load (s : Option R) (σ : Op (Padded X Y W R)) : Op (Memory X Y W) :=
  traceRight (branch (σ.submatrix layout.symm layout.symm) s)

variable [DecidableEq X] [DecidableEq Y] [DecidableEq R]

/-- The state of the spare register. -/
def spareState : Op (X × Y) := (Fintype.card (X × Y) : ℝ)⁻¹ • 1

/-- Put the old memory into the larger one, with the status `s`. -/
def store (s : Option R) (ρ : Op (Memory X Y W)) : Op (Padded X Y W R) :=
  (ketbra (ket s) (ket s) ⊗ₖ (ρ ⊗ₖ spareState)).submatrix layout layout

variable [AddCommGroup Y]

theorem load_store [Nonempty X] (s s' : Option R) (ρ : Op (Memory X Y W)) :
    load s' (store s ρ) = if s' = s then ρ else 0 := by
  have density : IsDensity (spareState : Op (X × Y)) := isDensity_maximallyMixed
  simp only [load, store, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, branch_kronecker, traceRight_smul,
    density.traceRight_kronecker]
  by_cases h : s' = s <;> simp [ketbra_apply, ket_apply, h]

variable [Fintype W] [DecidableEq W] [Fintype R]

omit [AddCommGroup Y] in
theorem isInstrument_load : IsInstrument (load : Option R → Op (Padded X Y W R) → _) :=
  (isInstrument_branch.channel_comp fun _ => isChannel_traceRight).comp_channel (isChannel_submatrix layout.symm)

theorem isChannel_store [Nonempty X] (s : Option R) : IsChannel (store s : Op (Memory X Y W) → _) := by
  have density : IsDensity (spareState : Op (X × Y)) := isDensity_maximallyMixed
  refine ((isChannel_submatrix (layout.trans (Equiv.prodComm _ _))).comp
    ((isState_ket s).isDensity.isChannel_kronecker.comp density.isChannel_kronecker)).congr fun ρ => ?_
  ext z z'
  exact mul_comm _ _

/-- While the computation runs, a query reaches the old memory. -/
theorem quantumQuery_store_none (H : X → Y) (ρ : Op (Memory X Y W)) :
    quantumQuery H (store (none : Option R) ρ) = store none (quantumQuery H ρ) := by
  ext ⟨q, s, p, w⟩ ⟨q', s', p', w'⟩
  cases s <;> cases s' <;> simp [quantumQuery_apply, store, layout, ketbra_apply, ket_apply]

/-- Once it has stopped, a query does nothing. -/
theorem quantumQuery_store_some (H : X → Y) (r : R) (ρ : Op (Memory X Y W)) :
    quantumQuery H (store (some r) ρ) = store (some r) ρ := by
  have mixed (q q' : X × Y) : spareState (q.1, q.2 - H q.1) (q'.1, q'.2 - H q'.1) = spareState q q' := by
    by_cases h : q.1 = q'.1 <;> simp [spareState, Matrix.one_apply, Prod.ext_iff, h]
  ext ⟨q, s, p, w⟩ ⟨q', s', p', w'⟩
  cases s <;> cases s' <;> simp [quantumQuery_apply, store, layout, ketbra_apply, ket_apply, mixed]

end OneQuantumParty.NormalForm
