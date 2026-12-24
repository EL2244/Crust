import RigidMatrices.Round.Sizes
import RigidMatrices.Round.SparsityReset

/-!
# What the oracle can check

The prover has polynomial time, and so it can afford to multiply matrices. Hence all the conditions that the gadgets
impose are in NP, and the oracle finds values that meet them whenever there are any. Each proof reads the cost off the
definition.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

variable {Γ K T : Type} [Context Γ] [Field K] [Fintype K] [Fintype T] [Data T] [Word T] {φ : Format} {S : Stages K φ Γ}
  (hS : PolyAccessible S)
include hS

/-! ## Dense matrices -/

section
variable {A B : ∀ γ, (S γ).Matrix}

@[checkable] theorem reads_add (hA : PolyAccessible A) (hB : PolyAccessible B) : PolyAccessible fun γ => A γ + B γ := by
  checkable

@[checkable] theorem reads_mul (hA : PolyAccessible A) (hB : PolyAccessible B) : PolyAccessible fun γ => A γ * B γ := by
  checkable

@[checkable] theorem reads_sum {A : ∀ γ, T → (S γ).Matrix} (hA : PolyAccessible fun γ t => A γ t) :
    PolyAccessible fun γ => ∑ t, A γ t := by checkable

@[checkable] theorem reads_Δ {σ : ∀ γ, BitVec (S γ).κ} (hσ : PolyAccessible σ) :
    PolyAccessible fun γ => (Δ (σ γ) : (S γ).Matrix) := by checkable

@[checkable] theorem reads_listed {τ : Γ → ℕ}
    {G : ∀ γ, SparseMatrix (τ γ) (2 ^ logOrder γ) (2 ^ logOrder γ) (Fin (S γ).n → K)} (hG : PolyAccessible G) :
    PolyAccessible fun γ => (G γ).toMatrix := by checkable

@[checkable] theorem reads_value {H : ∀ γ, Register (S γ)} (hH : PolyAccessible H) :
    PolyAccessible fun γ => (H γ).value := by checkable

@[checkable] theorem eq_inNP (hA : PolyAccessible A) (hB : PolyAccessible B) : InNP fun γ => A γ = B γ := by checkable

@[checkable] theorem sparse_inNP {s : Γ → ℕ} (hs : PolyAccessible s) (hA : PolyAccessible A) :
    InNP fun γ => Sparse (s γ) (A γ) := by checkable

@[checkable] theorem member_inNP {c : Γ → CodeName} {A : ∀ γ, Fin φ.length → (S γ).Matrix} (hc : PolyAccessible c)
    (hA : PolyAccessible A) : InNP fun γ => (S γ).tables.Member (c γ) (A γ) := by checkable

/-! ## Lowering the rank -/

@[checkable] theorem blockDiagonal_inNP (hA : PolyAccessible A) : InNP fun γ => BlockDiagonal (S γ).κ (A γ) := by
  checkable

@[checkable] theorem merges_inNP {X Y G G' : ∀ γ, T → (S γ).Matrix} (hX : PolyAccessible X) (hY : PolyAccessible Y)
    (hG : PolyAccessible G) (hG' : PolyAccessible G') (hA : PolyAccessible A) (hB : PolyAccessible B) :
    InNP fun γ => Merges (S γ).κ (X γ) (Y γ) (G γ) (G' γ) (A γ) (B γ) := by checkable

end

@[checkable] theorem combines_inNP {G : ∀ γ, (S γ).OldFamily} {X Y : ∀ γ, T → (S γ).NewFamily} {H : ∀ γ, Register (S γ)}
    (hG : PolyAccessible G) (hX : PolyAccessible X) (hY : PolyAccessible Y) (hH : PolyAccessible H) :
    InNP fun γ => Combines (G γ) (X γ) (Y γ) (H γ) := by checkable

/-! ## Lowering the sparsity -/

variable {p : ∀ γ, Plan (S γ)} {G : ∀ γ, Fin (S γ).batches → (S γ).OldFamily} {H : ∀ γ, (S γ).Node → Register (S γ)}

@[checkable] theorem correct_inNP {i : ∀ γ, Fin (S γ).steps} (hp : PolyAccessible p) (hi : PolyAccessible i) :
    InNP fun γ => (p γ).Correct (i γ) := by checkable

@[checkable] theorem generates_inNP (hp : PolyAccessible p) (hG : PolyAccessible G) :
    InNP fun γ => (p γ).Generates (G γ) := by checkable

@[checkable] theorem input_inNP {i : ∀ γ, Fin (S γ).inputs} {Z : ∀ γ, Register (S γ)} (hp : PolyAccessible p)
    (hi : PolyAccessible i) (hZ : PolyAccessible Z) : InNP fun γ => (p γ).Input (i γ) (Z γ) := by checkable

@[checkable] theorem step_inNP {i : ∀ γ, Fin (S γ).steps} {Z : ∀ γ, Register (S γ)} (hp : PolyAccessible p)
    (hH : PolyAccessible H) (hi : PolyAccessible i) (hZ : PolyAccessible Z) :
    InNP fun γ => (p γ).Step (H γ) (i γ) (Z γ) := by checkable

@[checkable] theorem runs_inNP (hp : PolyAccessible p) (hH : PolyAccessible H) : InNP fun γ => (p γ).Runs (H γ) := by
  checkable

@[checkable] theorem runsTo_inNP {t : Γ → ℕ} (hp : PolyAccessible p) (hH : PolyAccessible H) (ht : PolyAccessible t)
    (short : Polylog t) : InNP fun γ => (p γ).RunsTo (H γ) (t γ) := by checkable

@[checkable] theorem guessable_plan : Guessable .poly fun γ => Plan (S γ) := by checkable

theorem resets_inNP {X Y : ∀ γ, T → Fin (S γ).batches → (S γ).NewFamily} {Z : ∀ γ, (S γ).Registers}
    (hG : PolyAccessible G) (hX : PolyAccessible X) (hY : PolyAccessible Y) (hZ : PolyAccessible Z) :
    InNP fun γ => Resets (G γ) (X γ) (Y γ) (Z γ) := by checkable

end RigidMatrices.Round
