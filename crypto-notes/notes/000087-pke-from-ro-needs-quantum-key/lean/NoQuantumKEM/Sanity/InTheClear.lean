import NoQuantumKEM.Definitions.BlackBox
import NoQuantumKEM.Sanity.BasisStates
import Shared.Cryptography.Sanity
import Shared.LinearAlgebra.Growth

/-!
# The definitions of Section 11 can be met

Corollary 11.2 would say nothing if no scheme were efficient and correct, or if the definition of a black-box
construction contradicted itself. Sending the bit in the clear meets them all, as a construction from the identity
function, which a reduction can invert.
-/

noncomputable section
namespace NoQuantumKEM.Sanity
open Filter Matrix Shared Shared.Quantum
open scoped Kronecker

section
variable (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- The scheme whose ciphertext is the plaintext. -/
abbrev inTheClear : Encryption Q where
  PublicKey := ⟨Unit⟩
  SecretKey := ⟨Unit⟩
  Ciphertext := ⟨Bool⟩
  gen := compute fun _ => ((), ())
  enc _ m := compute fun _ => m
  dec _ := compute Prod.snd

variable {Q}

theorem inTheClear_size : (inTheClear Q).SizeAtMost 0 :=
  ⟨le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, .inl ⟨le_rfl, le_rfl⟩⟩

theorem inTheClear_correctness (O : Op Q) : (inTheClear Q).correctness O = 1 := by
  simp [Encryption.correctness, stateWith, one_eq_basisState, run_compute, branch_basisState, basisState_kronecker,
    prob_compute, Law.ex_const]

theorem inTheClear_classical (O : Op Q) : (inTheClear Q).HasClassicalCiphertexts O := fun _ m c c' differ => by
  simp only [one_eq_basisState, run_compute]
  simp only [basisState, ketbra_apply, ket_apply]
  split_ifs <;> simp_all

/-- The adversary does receive the ciphertext. She wins by discarding the public key and returning the rest. -/
theorem inTheClear_guessProb (O : Op Q) : (inTheClear Q).guessProb O traceLeft = 1 := by
  simp [Encryption.guessProb, Encryption.challenge, traceLeft_controlled, probOf, one_eq_basisState, prob_compute,
    run_compute, expectation_basisState, Law.ex_const]

end

/-- A classical adversary is a channel that measures the challenge. -/
theorem classicalGuessProb_eq_guessProb {Q : Type} [Fintype Q] [DecidableEq Q] (E : Encryption Q) (O : Op Q)
    (A : E.Challenge → Bool) : E.classicalGuessProb O A = E.guessProb O ((compute (Q := Unit) A).run 1) := by
  refine Law.ex_congr _ fun m => ?_
  rw [run_compute_eq_sum, expectation_sum_right, expectation_proj]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases m <;> cases A c <;> simp [expectation_proj, basisState, ketbra_apply, ket_apply]

instance {L : ℕ} : Nonempty (QueryUpTo L) := ⟨⟨0, 0, 0⟩⟩

theorem inTheClear_isConstruction (allowed : LengthPreserving → Prop) :
    IsConstruction allowed fun κ => inTheClear (QueryUpTo κ) where
  efficient := ⟨_, .const 0, fun _ => inTheClear_size⟩
  correct := ⟨1, fun _ _ => (eventually_ge_atTop 2).mono fun κ large => by
    rw [inTheClear_correctness, pow_one]
    linarith [one_div_le_one_div_of_le two_pos (by exact_mod_cast large : (2 : ℝ) ≤ κ)]⟩

theorem not_negligible_one : ¬Cryptography.Negligible fun _ => 1 := by
  simpa using Cryptography.not_negligible_inv_pow 0

theorem inTheClear_isBlackBoxConstruction :
    IsBlackBoxConstruction (allowed := fun F => ∀ ℓ x, F ℓ x = x) fun κ => inTheClear (QueryUpTo κ) := by
  refine ⟨inTheClear_isConstruction _, fun _ =>
    ⟨fun κ => ⟨0, 0, ⟨BitString κ⟩, id, [], compute Prod.snd⟩, .const 0, fun F A identity _ _ => ?_⟩⟩
  simpa [Reduction.inversionProb, ← basisState.eq_1, prob_compute, identity, Law.ex_const] using not_negligible_one

theorem inTheClear_isRewindingConstruction :
    IsRewindingConstruction (allowed := fun F => ∀ ℓ x, F ℓ x = x) fun κ => inTheClear (QueryUpTo κ) := by
  let R (Space κ) : RewindingReduction Space κ := ⟨0, 0, compute id⟩
  have inverts (Space κ) (F : LengthPreserving) (U) (identity : ∀ ℓ x, F ℓ x = x) :
      (R Space κ).inversionProb F U = 1 := by
    simp [R, RewindingReduction.inversionProb, findsPreimage, ← basisState.eq_1, prob_compute, identity, Law.ex_const]
  refine ⟨inTheClear_isConstruction _, fun _ _ => ⟨R _, .const 0, fun F U identity _ _ => ?_⟩⟩
  simpa only [inverts _ _ F _ identity] using not_negligible_one

end NoQuantumKEM.Sanity
