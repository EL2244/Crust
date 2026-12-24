import RigidMatrices.Halving.Equations
import RigidMatrices.Round.Registers

/-!
# How large the numbers of a round are

These are rules for the tactic `checkable`. They say how long the loops over places, members and batches are, and that
the objects of a round can be guessed and read.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round.Stage

variable {Γ K : Type} [Context Γ] {φ : Format} {S : Stages K φ Γ} {m : Slack} {T : Γ → ℕ}

@[checkable] theorem atMost_n : AtMost m T fun γ => (S γ).n :=
  .free <| .of_polylog ⟨2, fun γ => by simpa [Slack.base] using (S γ).n_le⟩

@[checkable] theorem logarithmic_j : Logarithmic fun γ => (S γ).j :=
  .of_arithmetic fun γ => by have := (S γ).j_le; omega

@[checkable] theorem logarithmic_κ : Logarithmic fun γ => (S γ).κ :=
  .of_arithmetic fun γ => by have := (S γ).κ_le; omega

@[checkable] theorem hasExponent_k : HasExponent (fun γ => logOrder γ / 10000) fun γ => 2 ^ (S γ).κ :=
  HasExponent.two_pow.mono fun γ => by have := (S γ).κ_le; omega

@[checkable] theorem atMost_steps : AtMost .poly T fun γ => (S γ).steps :=
  .of_le (b := fun γ => 2 ^ logOrder γ) (by checkable) _ fun γ => (S γ).steps_le

@[checkable] theorem atMost_batches : AtMost .poly T fun γ => (S γ).batches :=
  (atMost_steps (S := S)).of_le _ fun γ => (S γ).batches_le

@[checkable] theorem atMost_inputs : AtMost .poly T fun γ => (S γ).inputs :=
  (atMost_steps (S := S)).of_le _ fun γ => (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (S γ).inputs_le

variable [Field K] [Fintype K] (hS : Reads m (fun _ => 0) S)
include hS

@[checkable] theorem guessable_known : Guessable m fun γ => KnownMatrix (logOrder γ) (Fin (S γ).n → K) := by checkable

@[checkable] theorem guessable_register : Guessable m fun γ => Register (S γ) := by checkable

@[checkable] theorem reads_known {G : ∀ γ, (S γ).Known} (hG : Reads m (fun _ => 0) G) :
    Reads m T fun γ => (G γ).toMatrix := .free (by checkable) T

@[checkable] theorem reads_tables : Reads m T fun γ => (S γ).tables := .free (by checkable) T

/-- Codewords are short, so it costs nothing to check one. -/
@[checkable] theorem checks_isWord {c : Γ → CodeName} {x : ∀ γ, Fin φ.length → Fin (S γ).n → K}
    (hc : Reads m (fun _ => 0) c) (hx : Reads m (fun _ => 0) x) :
    Checks m T fun γ => (S γ).tables.IsWord (c γ) (x γ) := by checkable

end RigidMatrices.Round.Stage
