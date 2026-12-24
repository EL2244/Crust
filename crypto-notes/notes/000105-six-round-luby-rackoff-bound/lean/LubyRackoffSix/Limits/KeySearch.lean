import LubyRackoffSix.Statements
import Shared.Cryptography.Ideal.Permutations

/-!
# The number of queries is optimal (Section 4)

The halves lie in an abelian group of order `N ≥ 8`. A uniform permutation can answer `4N` fixed queries in at least
`4^N · N^(6N)` equally likely ways, and six rounds have only `N^(6N)` keys. So it is very unlikely that any key explains its
answers.
-/

namespace LubyRackoffSix
open Cryptography

/-- There are at least `4^N` times as many lists of answers as keys. -/
private theorem keys_le_answers {N : ℕ} (large : 8 ≤ N) : (N ^ N) ^ 6 * 4 ^ N ≤ (N * N).descFactorial (4 * N) := by
  have eight : 8 * N ≤ N * N := Nat.mul_le_mul_right N large
  have one : 16 * (N ^ 6 * 4) ≤ 16 * (N * N + 1 - 4 * N) ^ 4 :=
    calc 16 * (N ^ 6 * 4) = N ^ 6 * 64 := by ring
      _ ≤ N ^ 6 * (N * N) := Nat.mul_le_mul_left _ (by omega)
      _ = (N * N) ^ 4 := by ring
      _ ≤ (2 * (N * N + 1 - 4 * N)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = _ := mul_pow _ _ _
  calc (N ^ N) ^ 6 * 4 ^ N = (N ^ 6 * 4) ^ N := by rw [mul_pow, pow_right_comm]
    _ ≤ ((N * N + 1 - 4 * N) ^ 4) ^ N := Nat.pow_le_pow_left (by omega) N
    _ ≤ _ := pow_mul (N * N + 1 - 4 * N) 4 N ▸ Nat.pow_sub_le_descFactorial _ _

/-- It is rare that some key explains the answers of a uniform permutation to the `4N` distinct queries `x`. -/
private theorem rarely_explained {G : Type} [AddCommGroup G] [Fintype G] {N : ℕ} (size : Fintype.card G = N) (large : 8 ≤ N)
    (x : Fin (4 * N) ↪ G × G) :
    ((unif (Equiv.Perm (G × G))).pr fun π => ∃ f : Fin 6 → G → G, ∀ i, π (x i) = feistel f (x i)) ≤
      (1 / 4) ^ N := by
  classical
  calc _ ≤ Fintype.card (Fin 6 → G → G) * (1 / (N * N).descFactorial (4 * N) : ℝ) := by
        refine Law.pr_exists_le_card_mul_const _ fun f => ?_
        have one_key := pr_perm_forall_eq x.injective ((feistel f).injective.comp x.injective)
        rw [Fintype.card_prod, size, Fintype.card_fin] at one_key
        exact one_key.le
    _ ≤ (1 / 4) ^ N := by
        rw [Fintype.card_fun, Fintype.card_fun, size, Fintype.card_fin, mul_one_div]
        refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
        rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        exact_mod_cast keys_le_answers large

/-- **The number of queries is optimal up to a constant.** Ask `4N` fixed queries, and accept if some key explains the
answers. -/
theorem queries_are_optimal : QueriesAreOptimal := by
  classical
  intro G _ _ large
  generalize size : Fintype.card G = N at large ⊢
  obtain ⟨x⟩ : Nonempty (Fin (4 * N) ↪ G × G) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_prod, size, Fintype.card_fin]
    exact Nat.mul_le_mul_right N (by omega)
  obtain ⟨D, few, run⟩ := (HasQueries.pi fun i => HasQueries.query (R := G × G) (true, x i)).map
    fun y => decide (∃ f : Fin 6 → G → G, ∀ i, y i = feistel f (x i))
  have real : (law fun f : Fin 6 → G → G => bothWays (feistel f)).pr (D.run · = true) = 1 :=
    (unif (Fin 6 → G → G)).pr_eq_one fun f => (run _).trans (decide_eq_true ⟨f, fun _ => rfl⟩)
  have ideal : (idealPermutation (G × G)).pr (D.run · = true) ≤ (1 / 4) ^ N := by
    simp only [idealPermutation, pr_law, run, decide_eq_true_eq, bothWays_true]
    exact rarely_explained size large x
  refine ⟨D, by simpa using few, le_trans ?_ (le_abs_self _)⟩
  rw [real]
  exact sub_le_sub_left ideal 1

end LubyRackoffSix
