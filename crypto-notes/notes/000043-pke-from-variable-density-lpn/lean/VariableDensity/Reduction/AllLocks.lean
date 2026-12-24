import VariableDensity.Reduction.Locks
import VariableDensity.Reduction.Stacks
import VariableDensity.Reduction.Tables

/-!
# The locks of the reduction (Sections 4.4 and 4.5)

For every block and every guess for it, the first key of the guess's chain is locked under that guess, one string at a time.
These locks are what the program with two stacks needs.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Stacks

variable {Counter : Type} [Zero Counter] {n m w l g a R S S' : ℕ} {ε : ℝ} {χ : Law F2}

-- Without these two shortcuts, Lean does not find the `Bits` instance that presents the locks to a circuit.
instance : Finite (Guess g a) := inferInstance
instance : Finite (Copy g a l R) := inferInstance

/-- All locks, made from samples that are drawn from `μ`. The path for the pad gets a lock too, of the string 0. -/
def allLocks (R : ℕ) (μ : Law (Short (Fin (n + 1)) g a × F2)) (κ : Keys (Time n m) (Guess g a) w l) :
    Law (Locks (Guess g a) (Copy g a l R) n w l) :=
  Law.pi fun (B, y, p) => lock R μ B y (carry (κ (.locked B, y, 0)) 0 p)

/-- The weight `u = T (W + 1) ^ J` of the secret. -/
def secretWeight (n m w l : ℕ) : ℕ := Fintype.card (Time n m) * (w * l + 1) ^ (n + 1)

/-- The number of majorities that the true paths take. -/
def majorities (n w l g a : ℕ) : ℕ := Fintype.card (Fin (n + 1) × Name w l) * Fintype.card (Fin l × Share g a)

/-- The number of samples and gates for all locks. -/
def allLocksCost (n w l g a R : ℕ) : ℕ := Fintype.card (Fin (n + 1) × Guess g a × Name w l) * lockCost (n + 1) g a l R

/-- **The locks are good,** if the short strings predict seven labels in eight and their samples look uniform. -/
theorem allLocks_good [NeZero g] [NeZero a] (short : LooksRandom (unif (Short (Fin (n + 1)) g a)) shortF χ S ε)
    (rate : χ.mass 1 ≤ 1 / 8) {M : Reader (Copy g a l R) Counter (Str l) (m + 1)}
    (finds : ∀ votes, M.Finds votes (unlock votes)) (size : S' + allLocksCost n w l g a R ≤ S) :
    (program (Guess g a) n w M).GoodLocks (unif _) blockOf (fun k => allLocks R (sample (shortF k) χ))
      (secretWeight n m w l) S' ε (majorities n w l g a * Real.exp (-(R / 8))) where
  look_empty := ⟨allLocks (m := m) R (unif _) 0, fun κ => by
    have empty : allLocks (m := m) R (unif _) 0 = allLocks R (unif _) κ :=
      congrArg Law.pi (funext fun (B, y, _) => lock_unif B y _ _)
    rw [empty]
    exact short.indist (P := fun μ => allLocks R μ κ) (.pi fun (B, y, _) => fromSamples_lock B y _)
      (by rwa [Fintype.card_fin])⟩
  secrecy k κ κ' same := congrArg Law.pi <| funext fun (B, y, p) => by
    by_cases right : y = blockOf k B
    · simp only [same (.locked B) y 0 (by simpa only [program, Time.block_locked])]
    · exact lock_wrong right χ _ _
  opening k κ := by
    let fails (i : Fin (n + 1) × Name w l) (ballots : Copy g a l R → Ballot (Fin (n + 1)) (Guess g a)) : Prop :=
      unlock (fun c => vote (blockOf k) (ballots c)) ≠ carry (κ (.locked i.1, blockOf k i.1, 0)) 0 i.2
    calc _ ≤ (allLocks R (sample (shortF k) χ) κ).pr fun locks => ∃ i, fails i (locks (i.1, blockOf k i.1, i.2)) :=
          Law.pr_mono _ fun locks stuck => not_forall.1 fun opens => stuck (exists_secret fun B p => opens (B, p) ▸ finds _)
      _ ≤ _ := by
        rw [majorities, Nat.cast_mul, mul_assoc, allLocks]
        refine Law.pr_exists_le_card_mul_const _ fun i => ?_
        rw [Law.pr_pi_apply (A := fun _ => Copy g a l R → Ballot (Fin (n + 1)) (Guess g a)) _ (i.1, _, i.2) (fails i)]
        exact lock_opens rate k i.1 _

end VariableDensity
