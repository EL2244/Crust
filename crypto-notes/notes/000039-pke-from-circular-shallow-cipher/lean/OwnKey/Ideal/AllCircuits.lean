import OwnKey.Ideal.ManyGames
import OwnKey.Ideal.MixedCipher
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Pseudorandom.LazyCircuits

/-! # All circuits against the mixed cipher

The end of Section 10. The bound of Proposition 10.2 survives when some values of P are fixed. So many games and a union
bound show that nearly every P resists all circuits, although they depend on P and have gates for it. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Equiv

variable {n S T b : ℕ}

/-- The mixed cipher in both directions, computed with one query to an oracle for P. -/
def mixedCipherFrom (O : Bool × Str n → Str n) (key : Str n × Str n) : Bool × Str n → Str n
  | (true, x) => O (true, x + key.1) ⊞ₙ key.2
  | (false, y) => O (false, y ⊟ₙ key.2) + key.1

theorem mixedCipherFrom_bothWays (P : Perm (Str n)) (key : Str n × Str n) :
    mixedCipherFrom (bothWays P) key = mixedCipherOracle P key := by
  funext ⟨forward, x⟩
  cases forward <;> rfl

/-- A fixed attacker with T queries has an advantage above 1/S for very few P. -/
theorem one_attacker (pos : 0 < S) {D : (Bool × Bool × Str n → Str n) → F2} (queries : HasQueries D T)
    (room : 2 * (3 * S * (b + 1) * T + T) * T * (2 * S) ≤ 2 ^ n) :
    ((unif (Perm (Str n))).pr fun P => 1 / S <
      |(law fun key => cipherAndPermutation (mixedCipherOracle P key) (bothWays P)).pr (D · = 1) -
        (law fun π => cipherAndPermutation (bothWays π) (bothWays P)).pr (D · = 1)|) ≤ 1 / 2 ^ b := by
  have real : IsExperiment (fun O => law fun key => D (cipherAndPermutation (mixedCipherFrom O key) O)) T := by
    refine ⟨_, unif _, _, fun key => (queries.comp (c := 1) ?_).mono (Nat.mul_one T).le, fun _ => rfl⟩
    rintro ⟨_ | _, _ | _, x⟩
    exacts [.query _, .query _, (HasQueries.query _).map (· + key.1), (HasQueries.query _).map (· ⊞ₙ key.2)]
  have ideal : IsExperiment (fun O => law fun π => D (cipherAndPermutation (bothWays π) O)) T := by
    refine ⟨_, unif _, _, fun π => (queries.comp (c := 1) ?_).mono (Nat.mul_one T).le, fun _ => rfl⟩
    rintro ⟨_ | _, q⟩
    exacts [.query _, .const _]
  have rare := many_games (μ := idealPermutation (Str n)) (b := b) pos real ideal fun τ short possible E => by
    classical
    -- One game: the attacker is an algorithm with T queries to the two oracles of Proposition 10.2.
    obtain ⟨A, few, runs⟩ : HasQueries (fun O : Bool × Str n ⊕ Bool × Str n → Str n =>
        decide (E (D (cipherAndPermutation (O ∘ .inl) (O ∘ .inr))))) T := by
      refine ((queries.comp (c := 1) ?_).mono (Nat.mul_one T).le).map fun bit => decide (E bit)
      rintro ⟨_ | _, q⟩
      exacts [.query _, .query _]
    have costs := QueryAlg.atMost_iff_costsAtMost.1 few
    have bound := advantage_given_values possible.pos A (p := T) (q := T)
      (costs.of_le (by rintro (_ | _) <;> simp) le_rfl) (costs.of_le (by rintro (_ | _) <;> simp) le_rfl)
    have small : (2 * (τ.length + T) * T / 2 ^ n : ℝ) ≤ 1 / (2 * S) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast le_trans (by gcongr) room
    refine le_trans (le_of_eq ?_) (bound.trans small)
    simp only [QueryAlg.advantage, given, idealPermutation, law, Law.cond_map, Law.map_bind, Law.pr_map, Law.pr_bind,
      Law.pr_prod, runs, decide_eq_true_eq, mixedCipherFrom_bothWays, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simpa only [idealPermutation, pr_law, acceptanceGap, mixedCipherFrom_bothWays] using rare

/-- There are few circuits, so nearly every P resists them all. -/
theorem all_circuits {M : ℕ} (pos : 0 < S) (large : 8 ≤ M) (n_le : n ≤ M) (S_le : S ≤ M ^ 11) (room : M ^ 80 ≤ 2 ^ n) :
    ((unif (Perm (Str n))).pr fun P => ¬MixedCipherIsSecureWithGates P S (1 / S)) ≤ 1 / 2 ^ n := by
  have circuits := describable_oracleCircuit (Q := Bool × Bool × Str n) (R := Str n) (X := Unit) (S := S * n)
    (w := n + S * n + 5) (by simp)
  have rare := circuits.union_bound (t := n) fun D small =>
    one_attacker pos (D := (D · ())) (small.exists_queryAlg id ()) <| le_trans (by
      simp only [len_prod, len_fun, len_bool, len_F2, Fintype.card_fin]
      monomial_bound large) room
  refine le_trans (Law.pr_mono _ fun P broken => ?_) rare
  simp only [MixedCipherIsSecureWithGates, OracleIndist, not_forall, not_le] at broken
  obtain ⟨D, small, wins⟩ := broken
  exact ⟨fun O _ => D O, small, wins⟩

theorem MixedCipherIsSecureWithGates.mono {P : Perm (Str n)} {Z Z' : ℕ} {ε ε' : ℝ}
    (secure : MixedCipherIsSecureWithGates P Z ε) (smaller : Z' ≤ Z) (larger : ε ≤ ε') :
    MixedCipherIsSecureWithGates P Z' ε' :=
  fun D small => (secure D (small.mono (Nat.mul_le_mul_right n smaller))).trans larger

end OwnKey
