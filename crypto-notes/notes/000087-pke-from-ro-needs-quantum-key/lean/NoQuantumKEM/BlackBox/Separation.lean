import NoQuantumKEM.BlackBox.Adversary
import NoQuantumKEM.BlackBox.Inversion
import NoQuantumKEM.BlackBox.Repetition

/-!
# One adversary that helps no inverter

This is Corollary 11.2(b) without any mention of reductions. The attack succeeds on average over the permutations, and
hence for a positive fraction of them. Each inverter fails for almost all of them. So both happen for some permutation.
-/

namespace NoQuantumKEM
open Filter Shared Shared.Quantum
open Cryptography (Negligible)

variable {L : ℕ → ℕ} {scheme : ∀ κ, Encryption (QueryUpTo (L κ))} {allowed : LengthPreserving → Prop}

/-- If decryption is correct with probability 2/3, then the adversary wins with probability 9/16, infinitely often and
for a positive fraction of the permutations. -/
theorem exists_adversary_of_two_thirds (efficient : Efficient scheme)
    (correct : ∀ F, IsPermutation F → ∀ᶠ κ in atTop, 2 / 3 ≤ (scheme κ).correctness (oracleOf F)) :
    ∃ A : ∀ κ, QueryChannel (QueryUpTo (L κ)) (scheme κ).Challenge Bool, PolyBounded (fun κ => (A κ).queries) ∧
      ∃ᵐ F ∂randomPermutation, ∃ᶠ κ in atTop, 9 / 16 < (scheme κ).guessProb (oracleOf F) ((A κ).run (oracleOf F)) := by
  obtain ⟨s, small, size⟩ := efficient
  obtain ⟨q, polynomial, attack⟩ := exists_adversary_for_permutations
  choose A queries guesses using fun κ => attack _ _ _ (size κ)
  have decrypting (κ) := (size κ).correctness_ofDegree
  have guessing (κ) := (size κ).guessProb_ofDegree (queries κ)
  have correct : ∀ᶠ κ in atTop, 13 / 20 < ∫ F, (scheme κ).correctness (oracleOf F) ∂randomPermutation :=
    eventually_lt_integral (fun κ => (decrypting κ).measurable) (fun κ => (decrypting κ).abs_le_one) (by norm_num)
      (ae_isPermutation.mono correct)
  exact ⟨A, (polynomial.comp small).mono queries,
    frequently_lt_of_le_integral (b := 3 / 5) (fun κ => (guessing κ).measurable) (fun κ => (guessing κ).abs_le_one)
      (by norm_num) (correct.frequently.mono fun κ correct => by linarith [guesses κ])⟩

/-- Polynomially many queries break any construction, for a positive fraction of the permutations. -/
theorem IsConstruction.exists_breaks (h : IsConstruction allowed scheme)
    (permutations : ∀ F, IsPermutation F → allowed F) :
    ∃ (c : ℕ) (A : ∀ κ, QueryChannel (QueryUpTo (L κ)) (scheme κ).Challenge Bool),
      PolyBounded (fun κ => (A κ).queries) ∧
      ∃ᵐ F ∂randomPermutation, Breaks scheme F c fun κ => (A κ).run (oracleOf F) := by
  obtain ⟨⟨s, small, size⟩, e, correct⟩ := h
  -- Repeat the scheme until it is correct with probability 2/3, and attack the result.
  choose repeated size' amplifies secure using fun κ => Encryption.exists_repeated (size κ) (Nat.add_one_pos (κ ^ e))
  obtain ⟨A', few, wins⟩ := exists_adversary_of_two_thirds (scheme := repeated) ⟨_, by fun_prop, size'⟩
    fun F permutation => by
      filter_upwards [correct F (permutations F permutation), eventually_gt_atTop 0] with κ correct pos
      exact amplifies κ F (correct.trans' (by push_cast; gcongr; linarith))
  -- The hybrid argument turns this into an attack on the scheme itself, and loses a polynomial factor.
  choose A advantage queries using fun κ => secure κ (A' κ)
  obtain ⟨c, loss⟩ := PolyBounded.exists_le_pow (f := fun κ => 16 * (2 * (κ ^ e + 1) ^ 2)) (by fun_prop)
  refine ⟨c, A, (PolyBounded.add (by fun_prop) few).mono queries, wins.mono fun F wins => ?_⟩
  refine wins.mp ((eventually_ge_atTop 2).mono fun κ large wins => le_sub_iff_add_le'.1 ?_)
  calc 1 / (κ : ℝ) ^ c ≤ 1 / 16 / (2 * (κ ^ e + 1 : ℕ) ^ 2) := by
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast loss κ large)
    _ ≤ (repeated κ).advantage (A' κ) F / (2 * (κ ^ e + 1 : ℕ) ^ 2) := by
        gcongr
        rw [Encryption.advantage]
        linarith
    _ = _ := (advantage κ F).symm

/-- No inverter of polynomial degree can profit from that adversary: there is a permutation that it fails to invert, and
with which the adversary wins. -/
theorem IsConstruction.separation (h : IsConstruction allowed scheme)
    (permutations : ∀ F, IsPermutation F → allowed F) :
    ∃ (c : ℕ) (A : ∀ κ, QueryChannel (QueryUpTo (L κ)) (scheme κ).Challenge Bool),
      PolyBounded (fun κ => (A κ).queries) ∧ ∀ I : ∀ κ, Inverter κ, HasPolynomialDegree I →
        ∃ F, IsPermutation F ∧ Breaks scheme F c (fun κ => (A κ).run (oracleOf F)) ∧
          Negligible fun κ => (I κ).inversionProb F :=
  let ⟨c, A, few, breaks⟩ := h.exists_breaks permutations
  ⟨c, A, few, fun _ degree => (ae_isPermutation.and_frequently (breaks.and_eventually degree.ae_negligible)).exists⟩

end NoQuantumKEM
