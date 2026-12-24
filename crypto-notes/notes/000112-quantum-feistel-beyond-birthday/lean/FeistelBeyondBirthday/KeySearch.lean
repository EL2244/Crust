import FeistelBeyondBirthday.Statements
import FeistelBeyondBirthday.Degree.Independence
import Shared.Quantum.Algorithms.Realization

/-! # Searching for the key

With unlimited time, an attacker encrypts as many plaintexts as the tables have entries, and looks for a key that explains the
answers. A ciphertext has two words and an entry has one, so for a random permutation there is almost never such a key.
This also shows that the quantum attackers of the statements can do what classical ones can. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Matrix Shared.Quantum

/-- An attacker can encrypt a set of plaintexts and then decide as it likes. -/
theorem exists_attacker {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] (T : Finset V) (accept : (T → V) → Prop) :
    ∃ A : Attacker V, A.queries = #T ∧ ∀ μ, accepts A μ = μ.pr fun π => accept fun x => π x := by
  classical
  let question (i : Fin #T) : Bool × V := (false, T.equivFin.symm i)
  obtain ⟨A, queries, prob⟩ := ((QueryImplements.oracle fun π : Perm V => standardOracle (bothWays π)).parallel #T).exists_algorithm
    (isState_ket fun i => (question i, 0)) fun answers => decide (accept fun x => (answers (T.equivFin x)).2)
  have answered (π : Perm V) : parallel #T (standardOracle (bothWays π)) *ᵥ ket (fun i => (question i, 0)) =
      ket fun i => (question i, bothWays π (question i)) := by
    ext y
    simp [mulVec, dotProduct, ket_def, parallel, tensorPi, standardOracle, basisMap, prod_boole, funext_iff (f := y)]
  refine ⟨A, queries.trans (mul_one _), fun μ => μ.ex_congr fun π => ?_⟩
  rw [QueryAlgorithm.acceptance, prob, answered, outcomeProb_ket]
  simp [question, bothWays]

/-- **The search is classical.** Encrypt any `t` plaintexts, and accept if some key explains the ciphertexts. -/
theorem exists_key_test {Key V : Type} [Fintype Key] [Fintype V] [DecidableEq V] (keys : Law Key) (cipher : Key → Perm V) {t : ℕ}
    (half : 2 * t ≤ Fintype.card V) : ∃ (T : Finset V) (accept : (T → V) → Prop), #T = t ∧
      ((keys.map cipher).pr fun π => accept fun x => π x) = 1 ∧
      ((unif (Perm V)).pr fun π => accept fun x => π x) ≤ Fintype.card Key * (2 / Fintype.card V) ^ t := by
  obtain ⟨T, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := t) (by rw [card_univ]; omega)
  refine ⟨T, fun y => ∃ key, ∀ x, y x = cipher key x, rfl, keys.pr_eq_one fun key => ⟨key, fun _ => rfl⟩, ?_⟩
  simp only [Subtype.forall]
  exact Law.pr_exists_le_card_mul_const _ fun key => (wiseIndependent_unif #T).pr_agree_le (cipher key) le_rfl half

/-- It breaks any network with `r` tables of `B` entries, if a block is an entry's address and one more word. -/
theorem exists_key_search {U G V : Type} [Fintype U] [Fintype G] [Nonempty G] [Fintype V] [DecidableEq V] [AddCommGroup V] {r : ℕ}
    (round : (U → G) → Perm V) (hV : Fintype.card V = Fintype.card G * Fintype.card U) (hr : 2 * r ≤ Fintype.card G) :
    ∃ A : Attacker V, A.queries ≤ r * Fintype.card U ∧
      1 - (2 / Fintype.card U : ℝ) ^ (r * Fintype.card U) ≤ advantage A ((unif (Fin r → U → G)).map (network round)) := by
  classical
  obtain ⟨T, accept, size, real, ideal⟩ := exists_key_test (unif (Fin r → U → G)) (network round) (t := r * Fintype.card U)
    (by rw [hV, ← mul_assoc]; exact Nat.mul_le_mul_right _ hr)
  obtain ⟨A, queries, prob⟩ := exists_attacker T accept
  rw [Fintype.card_fun, Fintype.card_fun, hV, Fintype.card_fin, ← pow_mul', Nat.cast_pow, ← mul_pow, Nat.cast_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at ideal
  exact ⟨A, (queries.trans size).le, le_trans (by rw [prob, prob, real]; linarith) (le_abs_self _)⟩

theorem key_search_succeeds : KeySearchSucceeds := fun b r hr => by
  simpa [balanced] using exists_key_search (U := Word b) (G := Word b) feistelRound (Fintype.card_prod _ _) (by simpa using hr)

/-- So a contracting network does not resist as many queries as its tables have entries. -/
theorem contracting_key_search (b n r : ℕ) (hr : 2 * r ≤ 2 ^ b) : ∃ A : Attacker (Fin (n + 1) → Word b), A.queries ≤ r * (2 ^ b) ^ n ∧
    1 - (2 / (2 ^ b) ^ n : ℝ) ^ (r * (2 ^ b) ^ n) ≤ advantage A (contracting b n r) := by
  simpa [contracting] using exists_key_search (U := Fin n → Word b) (G := Word b) contractingRound (by simp [pow_succ']) (by simpa using hr)

end FeistelBeyondBirthday
