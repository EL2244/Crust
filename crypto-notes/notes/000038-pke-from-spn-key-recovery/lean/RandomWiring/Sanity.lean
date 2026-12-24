import RandomWiring.Sanity.BlindGuess
import RandomWiring.Sanity.ChosenPlaintexts
import RandomWiring.Sanity.Conditions
import RandomWiring.Sanity.Depth
import RandomWiring.Sanity.HardKey
import RandomWiring.Sanity.LaterRounds
import RandomWiring.Sanity.MatrixCipher
import RandomWiring.Sanity.Objects
import Shared.Algebra.Fields.Defs

/-!
# The definitions behave as they should

That the key of an efficient cipher is hard to recover is beyond present proofs. These theorems check that the
assumption is not trivially true or trivially false, and that the other hypotheses can be met. Two admissible pairs are
in `FiniteTest/Example`, and the folder beside this file has some more tests.

* `ChosenPlaintexts`: an attacker sees only a small part of the codebook.
* `Conditions`: a linear S-box fails the conditions, a natural property exists at one depth and not at another, some
  family of functions hides its key, and broken schemes fail the conclusion.
* `Depth`: the depth of a function means what it does in the shared library.
* `HardKey`: some cipher with no bound on its size hides its key at exponential size, and exhaustive search breaks all.
* `LaterRounds`: the rounds of the network are later rounds of the kind that Theorem 1.2 asks for.
* `MatrixCipher`: the cipher with a random matrix is broken without its later rounds, and not by a blind guess.
* `Objects`: a scheme, a gadget with its fault, a fault attack and a keyed formula exist.
-/

namespace RandomWiring.Sanity
open Complexity Cryptography Filter

/-- There are words of every width. -/
theorem exists_words {w : ℕ} (w_pos : 0 < w) : ∃ (F : Type) (_ : Words F), width F = w := by
  obtain ⟨bits⟩ : Nonempty (GaloisField 2 w ≃ₗ[F2] Str w) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [GaloisField.finrank 2 w_pos.ne'])
  exact ⟨GaloisField 2 w, { width := w, toBits := bits.toAddEquiv }, rfl⟩

variable {F : Type} [Words F] {a h : ℕ}

/-- The random matrix ranges over exactly the invertible matrices. -/
theorem mem_support_invertibleMatrix (A : BitMatrix F a) : A ∈ (invertibleMatrix F a).support ↔ IsUnit A :=
  mem_support_law

/-- An attacker can use its chosen plaintexts: with no rounds, one ciphertext and `n` gates give the key. -/
theorem not_hard_without_rounds (N : Network F a h) (c : ℕ → State F a h) (keys : Law (State F a h))
    {δ : ℝ} (δ_lt : δ < 1) :
    ¬KeyRecoveryHard (N.cipher 0 (fun _ k => k) c) keys (blockLength F a h) δ := fun hard => by
  have size := ((IsProj.apply (δ := fun _ => State F a h) (0 : State F a h)).hasCirc (s := 0)).add
    ((IsProj.const (c 0)).hasCirc (s := 0))
  refine δ_lt.not_ge ((Law.pr_eq_one _ fun k => ?_).symm.trans_le (hard _ (size.mono (by rw [len_state]; omega))))
  have found : N.cipher 0 (fun _ k => k) c k 0 + c 0 = k :=
    (congrArg (· + c 0) (zero_add (k + c 0))).trans (LinearBits.add_add_cancel_right _ _)
  rw [found, ApproxEquivalent, Law.pr_eq_zero _ fun _ ne => ne rfl]
  positivity

/-- It has to use them: although an approximately equivalent key counts as a success, for almost all constants no key
that is chosen without looking at the ciphertexts is a success for more than 3/4 of all keys. This holds for every
wiring. -/
theorem blind_guess_fails {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} (adm : Admissible S M)
    {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ h in atTop, ∀ (W : Wiring a h) (r : ℕ), 0 < r → ((randomOn (.range (r + 1)) 0).pr fun c =>
      ∃ guess, 3 / 4 < (unif _).pr (ApproxEquivalent (Network.cipher ⟨S, M, W⟩ r (fun _ k => k) c) guess)) ≤ δ := by
  have nonneg : 0 ≤ (unif F).ex differential := Law.ex_nonneg _ _ fun η =>
    (Law.pr_nonneg _ _).trans (pr_sbox_le (N := ⟨S, M, (1 : Wiring a 0)⟩) adm 0 0 η)
  obtain ⟨h₀, small⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / 8) (ex_differential_lt_one (F := F))
  filter_upwards [eventually_ge_atTop h₀, eventually_ge_atTop 2] with h large two_le W r r_pos
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero r_pos.ne'
  have mean := (ex_agreement_le (N := ⟨S, M, W⟩) adm (T := .range (r + 1 + 1)) (r := r) (by simp) 0).trans
    ((pow_le_pow_of_le_one nonneg ex_differential_lt_one.le
      (large.trans (Nat.le_mul_of_pos_right h (by have := adm.three_le; omega)))).trans small.le)
  refine (Law.pr_mono _ fun c ⟨guess, good⟩ =>
    le_agreement (by rw [len_state]; exact two_le.trans (le_blockLength adm.three_le)) good).trans ?_
  refine (Law.pr_ge_le _ (fun c => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)
    (by norm_num)).trans ?_
  exact (div_le_iff₀ (by norm_num)).2 (mean.trans_eq (by ring))

end RandomWiring.Sanity
