import EquivalenceEncryption.Security.SamplingErrors

/-! # Whoever can find the permutation can decrypt

This is the easy direction of the equivalence: any solution of the instance serves as the secret key. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Real

section
variable {G : Symmetry} {p : OddPrime} {n B : ℕ} {E : Scheme p n B}

open Classical in
/-- Chooses the messages 0 and 1, runs the solver on the public key, and guesses 1 if that gives a solution which decrypts the
challenge to 1. -/
def decryptWith (G : Symmetry) (E : Scheme p n B) (I : Instance p n) (answer : Law (Table p n)) :
    Strategy (Ciphertext p n (tableCount n B)) :=
  .pure (⟨([false], [true]), rfl⟩, fun c => answer.map fun M => decide (Solves G I M ∧ E.dec M c = some [true]))

/-- Its advantage is nearly the solver's probability of success. -/
theorem Follows.success_le_advantage (h : Follows G B E) (hG : G ≠ .monomial) (four : 4 ∣ n) (wide : 4 ≤ B) (small : 2 * B < p.val)
    (solver : Instance p n → Law (Table p n)) :
    success G solver - 2 * exp (-n) ≤ cpaAdvantage (randomInstance G p n) (encrypt B _) fun I => decryptWith G E I (solver I) := by
  classical
  rw [cpaAdvantage_eq, success, ← (randomInstance G p n).ex_const (2 * exp (-n)), ← Law.ex_sub]
  refine (Law.ex_mono_support _ fun (I, _) drawn => ?_).trans (le_abs_self _)
  let guessesOne (M : Table p n) (m : List Bool) : ℝ :=
    (encrypt B (tableCount n B) I m).pr fun c => Solves G I M ∧ E.dec M c = some [true]
  have edge_eq : edge (wins (decryptWith G E I (solver I)) (encrypt B _ I)) =
      (solver I).ex fun M => guessesOne M [true] - guessesOne M [false] := by
    simp only [edge_wins, decryptWith, Law.ex_pure, Law.pr_bind, Law.pr_map, decide_eq_true_eq, Law.ex_sub]
    exact congrArg₂ _ (Law.ex_comm ..) (Law.ex_comm ..)
  rw [edge_eq, Law.pr_eq, ← (solver I).ex_const (2 * exp (-n)), ← Law.ex_sub]
  refine Law.ex_mono _ fun M => ?_
  split_ifs with solves
  · have errs := h.pr_dec_ne_le hG wide small (of_mem_randomInstance four drawn).1 solves
    have one : 1 - exp (-n) ≤ guessesOne M [true] := by simpa [guessesOne, solves, Law.pr_not, add_comm] using errs [true]
    have zero : guessesOne M [false] ≤ exp (-n) :=
      (Law.pr_mono _ fun c h => by simp [h.2]).trans ((errs [false]).trans (by simp))
    linarith
  · simp [guessesOne, solves, (exp_pos _).le]

end

/-- It is efficient if the solver is. -/
theorem Model.HasAlgorithm.hasAttacker_decryptWith {𝓜 : Model} {p : ℕ → OddPrime} {E : Schemes p}
    {solver : ∀ k, Instance (p k) (4 * k) → Law (Table (p k) (4 * k))} (h : 𝓜.HasAlgorithm solver) (G : Symmetry) (hp : PolyTime p)
    (hE : Encryption.IsEfficient E) : 𝓜.HasAttacker fun k I => decryptWith G (E k) I (solver k I) := by
  obtain ⟨advice, machine, allowed, samples, same⟩ := h
  refine ⟨advice, fun a => decryptWith G (E a.1) a.2.2 (machine a), allowed, ?_, fun k I => congrArg _ (same k I)⟩
  classical
  refine samples.plays _ (guess := fun a x => decide (Solves G a.2.2 x.1 ∧ (E a.1).dec x.1 x.2 = some [true])) ?_
  unfold Efficient
  polytime [hE.dec.call₂]

end EquivalenceEncryption
