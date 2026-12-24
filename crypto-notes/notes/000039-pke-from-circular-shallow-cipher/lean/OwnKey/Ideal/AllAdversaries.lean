import OwnKey.Ideal.ManyGames
import OwnKey.Ideal.OneGame
import OwnKey.Statements.Assumptions
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Pseudorandom.LazyCircuits

/-! # All adversaries against an ideal cipher

Steps 1 and 2 of Proposition 10.1 show that a fixed adversary succeeds against very few ciphers. Step 3 is a union
bound over all adversaries. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {m n q S b : ℕ}

/-- The cipher whose permutations are `E k`, as an oracle. -/
def cipherOracle (E : Key m n → Equiv.Perm (Str n)) : CipherOracle m n := fun query => bothWays (E query.1) query.2

/-- The advantage against the cipher E of the adversary with the queries Q and the circuit D. -/
def advantageAgainst (E : Key m n → Equiv.Perm (Str n)) (Q : Fin q → Query m n)
    (D : CipherOracle m n → Answers Q → F2) : ℝ :=
  |(realAnswers (E ·) Q).pr (D (cipherOracle E) · = 1) - (idealAnswers (E ·) Q).pr (D (cipherOracle E) · = 1)|

/-- A fixed adversary has an advantage above 1/S for very few ciphers. The hypothesis `room` says that the bound for
one game is still below 1/(2S) after 3S(b + 1) games have fixed 1 + Sn permutations each. -/
theorem one_adversary (m_pos : 0 < m) (n_pos : 0 < n) (S_pos : 0 < S) {Q : Fin q → Query m n}
    (cheap : ∑ i, (Q i).size ≤ S) {D : CipherOracle m n → Answers Q → F2} (small : HasOracleCirc D (S * n))
    (room : 2 * (3 * S * (b + 1) * (1 + S * n) + S * n + 2 * (m * S) ^ 2) * (2 * S) ≤ 2 ^ n) :
    ((unif _).pr fun E => 1 / S < advantageAgainst E Q D) ≤ 1 / 2 ^ b := by
  -- A game uses the permutation of the secret key, and one permutation for each gate.
  have gates (a : Answers Q) : HasQueries (fun E => D (cipherOracle E) a) (S * n) :=
    (HasQueries.comp (C := cipherOracle) (small.exists_queryAlg id a) fun query =>
      (HasQueries.query query.1).map (bothWays · query.2)).mono (Nat.mul_one _).le
  have game (w : Key m n → ∀ i, Fin (Q i).length → Str n) :
      IsExperiment (fun E => (keyDependentAnswers E w).map (D (cipherOracle E))) (1 + S * n) :=
    ⟨_, (unif (Key m n)).prod (unif (Fin q → Str n)), _, fun ω => (HasQueries.query ω.1).bind
      fun (π : Equiv.Perm (Str n)) => gates fun i => counterMode π (w ω.1 i) (ω.2 i), fun _ => rfl⟩
  refine many_games S_pos (game fun k i => (Q i).plaintext k) (game 0) fun τ short possible =>
    (one_game m_pos possible (few_blocks m_pos n_pos cheap) gates _ _).mono ?_
  have room : 2 * (τ.length + S * n + 2 * (m * S) ^ 2) * (2 * S) ≤ 2 ^ n := le_trans (by gcongr) room
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast room

/-- There are few lists of queries. Each is described by the lengths and the blocks of its messages. -/
theorem describable_queries (pos : 0 < n) (few : q ≤ S) :
    Describable (fun Q : Fin q → Query m n => ∑ i, (Q i).size ≤ S) (S * (S + 2 + S * n)) := by
  have : Nonempty (Query m n) := ⟨.key⟩
  let decode (c : Hot (Option (Fin (S + 1))) × (Fin S → Str n)) : Query m n :=
    Option.elim c.1 .key fun l => .message l fun j => c.2 (j.castLE l.is_le)
  have onto : ∀ query : Query m n, query.size ≤ S → ∃ c, decode c = query
    | .key, _ => ⟨(none, 0), rfl⟩
    | .message l w, cheap =>
      have short : l < S + 1 := by rw [Query.size] at cheap; linarith [Nat.le_mul_of_pos_right l pos]
      ⟨(some ⟨l, short⟩, fun j => if h : j < l then w ⟨j, h⟩ else 0), congrArg _ (funext fun j => dite_eq_left j.2)⟩
  refine .of_code (fun (c : Fin q → _) i => decode (c i)) (by simp; gcongr) fun Q cheap => ?_
  choose c decodes using fun i => onto (Q i) <|
    (Finset.single_le_sum (f := fun i => (Q i).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans cheap
  exact ⟨c, funext decodes⟩

/-- **Proposition 10.1 at one block length.** An adversary is described by the number of its queries, the queries, and
the circuit. Up to a polynomial in m and n, that takes b = S² bits, and then `one_adversary` needs S⁵ ≤ 2^n. -/
theorem all_adversaries {M : ℕ} (m_pos : 0 < m) (n_pos : 0 < n) (S_pos : 0 < S) (large : 8 ≤ M) (m_le : m ≤ M)
    (n_le : n ≤ M) (S_le : S ≤ M ^ 10) (room : M ^ 60 ≤ 2 ^ n) :
    ((idealCipher (Key m n) (Str n)).pr fun O => ¬CircularSecureWithGates O S (1 / S)) ≤ 1 / 2 ^ n := by
  have answers {q : ℕ} {Q : Fin q → Query m n} (few : q ≤ S) (cheap : ∑ i, (Q i).size ≤ S) :
      len (Answers Q) + len (Str n) + S * n + 5 ≤ S * n + m * S * n + n + S * n + 5 := by
    have blocks := few_blocks m_pos n_pos cheap
    rw [len_pi]
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, ← Finset.sum_mul]
    gcongr
  have rare : ((unif _).pr fun E => ∃ q ≤ S, ∃ Q : Fin q → Query m n, ∑ i, (Q i).size ≤ S ∧
      ∃ D, HasOracleCirc D (S * n) ∧ 1 / S < advantageAgainst E Q D) ≤ 1 / 2 ^ n := by
    refine (describable_le S).union_bound fun q few => ?_
    refine (describable_queries n_pos few).union_bound fun Q cheap => ?_
    refine (describable_oracleCircuit (answers few cheap)).union_bound fun D small => ?_
    refine one_adversary m_pos n_pos S_pos cheap small (le_trans ?_ room)
    simp only [len_prod, len_fun, len_bool, len_F2, Fintype.card_fin]
    monomial_bound large
  refine le_trans (Law.pr_mono (unif _) fun E broken => ?_) rare
  simp only [CircularSecureWithGates, not_forall, not_le] at broken
  obtain ⟨q, Q, gates, size, D, small, wins⟩ := broken
  have costs (i : Fin q) : 1 ≤ (Q i).size := by cases Q i <;> simp [Query.size]
  have few : q ≤ ∑ i, (Q i).size := by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => costs i
  exact ⟨q, by omega, Q, by omega, D, small.mono (Nat.mul_le_mul_right n (by omega)), wins⟩

variable {O : CipherOracle m n} {Z Z' : ℕ} {ε ε' : ℝ}

theorem CircularSecureWithGates.mono (secure : CircularSecureWithGates O Z ε) (smaller : Z' ≤ Z) (larger : ε ≤ ε') :
    CircularSecureWithGates O Z' ε' :=
  fun q Q S size D small => (secure q Q S (size.trans smaller) D small).trans larger

/-- An adversary need not use its gates for the cipher. -/
theorem CircularSecureWithGates.circularSecure (secure : CircularSecureWithGates O Z ε) (pos : 0 < n) :
    CircularSecure (fun k x => O (k, true, x)) Z ε :=
  fun q Q S size D small => secure q Q S size (fun _ => D) (small.hasOracleCirc.mono (Nat.le_mul_of_pos_right S pos))

end OwnKey
