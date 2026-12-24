import Shared.Quantum.Definitions.States

/-! # Mixed states, measurements and channels -/

noncomputable section
namespace Shared.Quantum
open Matrix
open scoped ComplexOrder
variable {ι κ α R : Type}

/-! ## Density matrices -/

/-- A mixed state is a positive semidefinite matrix of trace one. The pure state `ψ` is `ketbra ψ ψ`. -/
structure IsDensity [Fintype ι] (ρ : Op ι) : Prop where
  posSemidef : ρ.PosSemidef
  trace_eq_one : ρ.trace = 1

/-- The partial trace that discards the second register. -/
def traceRight [Fintype κ] (ρ : Op (ι × κ)) : Op ι := of fun i j => ∑ k, ρ (i, k) (j, k)

/-- The partial trace that discards the first register. -/
def traceLeft [Fintype ι] (ρ : Op (ι × κ)) : Op κ := of fun k l => ∑ i, ρ (i, k) (i, l)

/-- Given a state of the systems `a : α`, where system `a` has the basis `d a`, the reduced state of those in `S`. -/
def marginal [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] (ρ : Op (∀ a, d a)) (S : Finset α) :
    Op (∀ a : {a // a ∈ S}, d a) :=
  traceRight (reindex (Equiv.piEquivPiSubtypeProd (· ∈ S) d) (Equiv.piEquivPiSubtypeProd (· ∈ S) d) ρ)

/-! ## Measurements -/

/-- The expectation tr(Mρ) of `M` in the state `ρ`. For an effect `M` it is the probability of that outcome. -/
def expectation [Fintype ι] (M ρ : Op ι) : ℝ := (M * ρ).trace.re

/-- An effect, 0 ≤ M ≤ 1: the outcome "yes" of a measurement with two outcomes. -/
structure IsEffect [Fintype ι] [DecidableEq ι] (M : Op ι) : Prop where
  posSemidef : M.PosSemidef
  le_one : (1 - M).PosSemidef

/-- A general measurement with outcomes in `α`. -/
structure IsPOVM [Fintype α] [Fintype ι] [DecidableEq ι] (M : α → Op ι) : Prop where
  posSemidef : ∀ a, (M a).PosSemidef
  sum_eq_one : ∑ a, M a = 1

/-- What is left in the second register when the first is measured in the computational basis with the outcome `a`.
It is not normalized: its trace is the probability of that outcome. -/
def branch (ρ : Op (α × R)) (a : α) : Op R := of fun r s => ρ (a, r) (a, s)

/-! ## Channels -/

/-- A quantum channel, that is, a completely positive trace-preserving map, in the form of Kraus. -/
def IsChannel [Fintype ι] [DecidableEq ι] [Fintype κ] (Φ : Op ι → Op κ) : Prop :=
  ∃ (n : ℕ) (K : Fin n → Matrix κ ι ℂ), ∑ e, (K e)ᴴ * K e = 1 ∧ ∀ ρ, Φ ρ = ∑ e, K e * ρ * (K e)ᴴ

/-- A quantum instrument: an operation with a classical outcome `a` and a quantum output. `Φ a ρ` is that output, not
normalized: its trace is the probability of `a`. -/
def IsInstrument [Fintype α] [Fintype ι] [DecidableEq ι] [Fintype κ] (Φ : α → Op ι → Op κ) : Prop :=
  ∃ (n : ℕ) (K : α → Fin n → Matrix κ ι ℂ),
    ∑ a, ∑ e, (K a e)ᴴ * K a e = 1 ∧ ∀ a ρ, Φ a ρ = ∑ e, K a e * ρ * (K a e)ᴴ

/-- The linear map `Φ` applied to the first of two registers: Φ ⊗ id. -/
def onLeft (Φ : Op ι → Op κ) (ρ : Op (ι × R)) : Op (κ × R) :=
  of fun p q => Φ (of fun i j => ρ (i, p.2) (j, q.2)) p.1 q.1

/-- The linear map `Φ` applied to the second of two registers: id ⊗ Φ. -/
def onRight (Φ : Op ι → Op κ) (ρ : Op (R × ι)) : Op (R × κ) :=
  of fun p q => Φ (of fun i j => ρ (p.1, i) (q.1, j)) p.2 q.2

end Shared.Quantum
