import QuantumEvenMansour.Embedding.Restriction
import QuantumEvenMansour.Embedding.Rounds

/-! # The three properties of `expand`

The map `expand` takes the place of the adjoint W† of Kim's embedding. The first two properties are those of Lemmas 6.4
and 6.5, for databases of fewer than √N entries and up to constants. The third replaces Lemma 12.3. Each is proved for one
round and then tensored.

For one round, `Wave` has three identities for the explicit formula. `Harmonic`, `Gram` and `GramEstimate` compute the Gram
matrix of the indicators on harmonic vectors, with no representation theory, and `Homogeneous` turns that into an approximate
Parseval identity. The three properties are then in `Bounded`, `Decompression` and `Restriction`. -/

namespace QuantumEvenMansour
open Equiv Finset Waves
open Fintype (card)
open scoped BigOperators
variable {ρ X : Type} [Fintype ρ] [DecidableEq ρ] [Fintype X] [DecidableEq X] {t : ℕ} {g : Database ρ X → ℝ}

/-- It is bounded. -/
theorem expand_bounded (few : Few X t) (hg : ∀ I, g I ≠ 0 → Bounded t I) :
    𝔼 P : ρ → Perm X, expand g P ^ 2 ≤ 8 ^ card ρ * sqLen g := by
  have oneRound := dominated_wave ((small_of_few few).mono (t.le_add_right 4))
  refine (Dominated.pi (fun _ : ρ => oneRound) (fun _ _ => by norm_num) g fun I ne c => (hg I ne c).2).trans_eq ?_
  simp only [prod_const, card_univ, ← sum_mul]
  exact mul_comm _ _

/-- It turns a compressed query into an exact one, up to a squared error of O(1 / N). -/
theorem expand_query (few : Few X t) (hg : ∀ I, g I ≠ 0 → Bounded t I) (x : Point ρ X) {φ : X → ℝ} (hφ : ∀ y, |φ y| ≤ 1) :
    𝔼 P : ρ → Perm X,
      (expand (compress x fun I => read x.2 φ (I x.1) * compress x g I) P - φ (answer P x) * expand g P) ^ 2 ≤
      108 * 8 ^ card ρ / card X * sqLen g := by
  have small : Small X (t + 1) := (small_of_few few).mono (by omega)
  -- Reading is exact, so the only errors are those of the decompression before it and the compression after it.
  have before := expandPinned_close small x (bounded_compress x hg)
  rw [compress_twice, sqLen_compress] at before
  have after := expandPinned_close small x (g := fun I => read x.2 φ (I x.1) * compress x g I)
    fun I ne => bounded_compress x hg I (right_ne_zero_of_mul ne)
  have shorter : sqLen (fun I : Database ρ X => read x.2 φ (I x.1) * compress x g I) ≤ sqLen g :=
    (sqLen_mul_le (fun I => by unfold read; split_ifs <;> simp [hφ]) _).trans_eq (sqLen_compress x g)
  have total := mul_le_mul_of_nonneg_left
    (add_le_add (after.trans (mul_le_mul_of_nonneg_left shorter (by positivity))) before) (zero_le_two (α := ℝ))
  rw [← expect_add_distrib, mul_expect] at total
  refine le_trans (expect_le_expect fun P _ => ?_) (total.trans_eq (by ring))
  have triangle (a b c s : ℝ) (hs : |s| ≤ 1) : (a - s * c) ^ 2 ≤ 2 * ((a - s * b) ^ 2 + (c - b) ^ 2) := by
    linarith [sq_mul_le_of_abs_le_one hs (c - b), sq_nonneg (a - s * b + s * (c - b))]
  rw [expandPinned_read]
  exact triangle _ _ _ _ (hφ _)

/-- Asking that the permutations contain a few given entries costs a factor O(1 / N) for each of them that is not in the
database. -/
theorem expand_restrict (few : Few X t) (hg : ∀ I, g I ≠ 0 → Bounded t I) (S : Database ρ X) (hS : ∀ c, #(S c) ≤ 4) :
    𝔼 P : ρ → Perm X, (if ∀ c, Extends (P c) (S c) then expand g P ^ 2 else 0) ≤
      (8 * 561 ^ 4) ^ card ρ * ∑ I, g I ^ 2 * ∏ c, ∏ e ∈ S c, if e ∈ I c then 1 else 1 / (card X : ℝ) := by
  have oneRound (c : ρ) := dominated_restrict (hS c) (small_of_few few)
  have all := Dominated.pi oneRound
    (fun _ _ => mul_nonneg (by norm_num) (prod_nonneg fun _ _ => ite_nonneg zero_le_one (by positivity)))
    g fun I ne c => (hg I ne c).2
  refine le_of_eq_of_le (expect_congr rfl fun P _ => ?_) (all.trans_eq ?_)
  · simp only [Fintype.prod_ite_zero]
    split_ifs
    · rfl
    · simp
  · rw [mul_sum]
    exact sum_congr rfl fun I _ => by beta_reduce; rw [prod_mul_distrib, prod_const, card_univ, mul_left_comm]

end QuantumEvenMansour
