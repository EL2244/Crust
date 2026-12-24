import RefutingSat.Forger.Models
import RefutingSat.Forger.Minimax
import RefutingSat.Forger.Retransmission
import Shared.Cryptography.OneWay.Losses
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Birthday

/-!
# A cipher that nobody can run (Section 2.2 and Lemma 8.4)

A forged clause stands for 0 and a fresh clause for 1. The solution of the forged formula falsifies some of the fresh
clauses and no forged one. The ones that it misses are sent again in the next turn.

The cipher has two virtues. With `J` turns, a key of `J (k n + 1)` bits reads a message of `m` bits, one for each clause. And
each bit of the message is a sum of `J` products of only `k + 1` bits of the key.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography

/-- `dec` is the decryption map of a one-time cipher. For every message there is a joint distribution of a ciphertext and
a key that decrypt to it, and the ciphertext alone looks like a sample from `ideal`. Nobody has to be able to encrypt. -/
def IsCipher {Text Key Message : Type} [Bits Text] (dec : Text → Key → Message) (ideal : Law Text) (S : ℕ) (ε : ℝ) :
    Prop :=
  ∀ message, ∃ μ : Law (Text × Key), (∀ c ∈ μ.support, dec c.1 c.2 = message) ∧ μ.map Prod.fst ≈[S, ε] ideal

variable {k n m J : ℕ}

/-- The key of one turn is an assignment in `k` parts and, at `none`, a flag that says whether to trust it. A clause with
distinct variables gets a star if a trusted assignment falsifies it. -/
def star (C : Clause k n) (key : Option (Fin k × Fin n) → F2) : F2 :=
  truth (Distinct C) * key none * ∏ l, (key (some (l, (C l).1)) + (C l).2 + 1)

/-- A bit of the message is the parity of the number of stars in its column. -/
def decrypt (formulas : Fin J → Formula k n m) (key : Fin J → Option (Fin k × Fin n) → F2) (i : Fin m) : F2 :=
  ∑ t, star (formulas t i) (key t)

theorem len_formula_le (k n m : ℕ) : len (Formula k n m) ≤ m * (k * (n + 1)) := by
  simp only [len_fun, len_prod, len_fin, len_F2, Fintype.card_fin]
  gcongr
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem star_trusted (C : Clause k n) (x : Fin k → Fin n → F2) :
    star C (fun o => o.elim 1 x.uncurry) = truth (Distinct C ∧ PartiteFalsifies x C) := by
  have same (a b : F2) : a + b + 1 = truth (a = b) := by rw [truth_eq_ite]; decide +revert
  simp [star, same, PartiteFalsifies, truth_and, truth_forall]

/-- Whatever the variables of a clause are, its signs make `x` falsify it with probability `2 ^ -k`. -/
theorem pr_falsifies [NeZero n] (x : Fin k → Fin n → F2) (E : (Fin k → Fin n) → Prop) :
    ((unif (Clause k n)).pr fun C => E (fun l => (C l).1) ∧ PartiteFalsifies x C) = (unif _).pr E / 2 ^ k := by
  classical
  rw [← pr_unif_equiv (Equiv.arrowProdEquivProdArrow ..).symm, pr_unif_prod, Law.pr_eq _ E, ← Law.ex_div_const]
  refine Law.ex_congr _ fun p => ?_
  change ((unif (Fin k → F2)).pr fun b => E p ∧ ∀ l, x l (p l) = b l) = _
  by_cases h : E p
  · rw [Law.pr_congr _ (F := (· = fun l => x l (p l))) fun b => by simp [h, funext_iff, eq_comm], pr_unif_eq]
    simp [h]
  · simp [h, Law.pr_false]

theorem half_injective [NeZero n] (wide : 2 * k ^ 2 ≤ n) : 1 / 2 ≤ (unif (Fin k → Fin n)).pr Function.Injective := by
  have repeated := pr_not_injective (ι := Fin k) (α := Fin n)
  have : (k : ℝ) ^ 2 / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos n)) two_pos]
    exact_mod_cast (by omega : k ^ 2 * 2 ≤ 1 * n)
  rw [Law.pr_not, Fintype.card_fin, Fintype.card_fin] at repeated
  linarith

/-- **Retransmission.** If refutation is hard, then `decrypt` is a cipher whose ciphertexts look like uniform formulas. -/
theorem PartiteHard.isCipher [NeZero n] {N : ℕ} (hard : PartiteHard k n m (budget N 7)) (short : m * (k * (n + 1)) ≤ N)
    (pos : 0 < N) (wide : 2 * k ^ 2 ≤ n) {a : ℕ} (turns : 2 ^ (k + 2) * a ≤ J) (rare : m < 2 ^ a) :
    IsCipher decrypt (unif (Fin J → Formula k n m)) N (J / N + m / 2 ^ a) := by
  classical
  obtain ⟨forged, often, looks⟩ := exists_forger (unif (Formula k n m)) (fun Φ => ∃ x, PartiteSolves x Φ) (p := 1 / 2)
    ((len_formula_le k n m).trans short) pos (by norm_num) (by norm_num) fun A easy sound => by
      simpa using hard _ (easy.decide id) fun Φ x solves => by simpa using sound Φ ⟨x, solves⟩
  let key (Φ : Formula k n m) : Option (Fin k × Fin n) → F2 :=
    if h : ∃ x, PartiteSolves x Φ then (·.elim 1 h.choose.uncurry) else 0
  have own (Φ i) : star (Φ i) (key Φ) = 0 := by
    by_cases h : ∃ x, PartiteSolves x Φ
    · simpa only [key, dite_eq_left h, star_trusted, truth_eq_zero, not_and] using h.choose_spec i
    · simp only [key, dite_eq_right h, star, Pi.zero_apply, mul_zero, zero_mul]
  have distinct := half_injective wide
  have fresh : 1 / 2 ^ (k + 2) ≤ forged.ex fun Φ => (unif (Clause k n)).pr (star · (key Φ) = 1) :=
    calc _ = 1 / 2 * (1 / 2 / 2 ^ k : ℝ) := by rw [pow_add]; field_simp
      _ ≤ (forged.pr fun Φ => ∃ x, PartiteSolves x Φ) * (1 / 2 / 2 ^ k) := by gcongr; linarith
      _ ≤ _ := by
        rw [Law.pr_eq, ← Law.ex_mul_const]
        refine forged.ex_mono fun Φ => ?_
        split_ifs with h
        · simp only [key, dite_eq_left h, star_trusted, truth_eq_one, Distinct, one_mul]
          rw [pr_falsifies h.choose Function.Injective]
          gcongr
        · simpa using Law.pr_nonneg _ _
  have q_le : (1 : ℝ) / 2 ^ (k + 2) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have missed : (1 - 1 / 2 ^ (k + 2) : ℝ) ^ J ≤ 1 / 2 ^ a := by
    refine (Real.one_sub_pow_le_exp_neg_mul q_le J).trans (exp_neg_le_one_div_two_pow ?_)
    have : (a : ℝ) ≤ J / 2 ^ (k + 2) := (le_div_iff₀' (by positivity)).2 (by exact_mod_cast turns)
    rw [div_eq_mul_one_div] at this
    linarith
  intro message
  obtain ⟨μ, hides, reads⟩ := retransmission star key looks own fresh q_le J message
  have wrong : (μ.pr fun c => ¬decrypt c.1 c.2 = message) ≤ m / 2 ^ a := by
    refine le_trans (μ.pr_mono fun c ne => Function.ne_iff.1 ne) ((μ.pr_exists_le_card_mul_const (p := 1 / 2 ^ a)
      fun i => (reads i).trans ?_).trans_eq (by simp [div_eq_mul_inv]))
    split_ifs
    exacts [missed, by positivity]
  -- Condition on correct decryption.
  have possible : 0 < μ.pr fun c => decrypt c.1 c.2 = message := by
    have : (m : ℝ) / 2 ^ a < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast rare)
    rw [Law.pr_not] at wrong
    linarith
  exact ⟨μ.cond _, fun c hc => ((Law.mem_support_cond possible).1 hc).2,
    (((close_cond μ _).symm.map Prod.fst).indist.trans hides).mono le_rfl (by rw [mul_one_div]; linarith)⟩

end RefutingSat
