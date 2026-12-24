import MerkleKeySize.Background.Surprise
import MerkleKeySize.Background.Averages

/-!
# A symmetric hint is hard to check

The points of an oracle are of several kinds, and a hint about the oracle does not change when points of the same kind are
permuted. Then the information in the hint is spread evenly over the points of each kind, and a few queries, however they
are chosen, notice little of it.

The paper proves this for the counts of ones, by exchangeability and an estimate for shifted binomial distributions. Here it
comes from the chain rule that the attack uses.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography Record Real Finset
open scoped Classical

variable {Q R K α β : Type} [Fintype Q] [Finite R] [Nonempty R] {kind : Q → K} {L : Record Q R} {E : (Q → R) → Prop}

/-- `f` does not change when points of the same kind are permuted. -/
def SymmetricIn (kind : Q → K) (f : (Q → R) → β) : Prop :=
  ∀ σ : Equiv.Perm Q, (∀ x, kind (σ x) = kind x) → ∀ O, f (fun x => O (σ x)) = f O

theorem SymmetricIn.answer_eq (symm : SymmetricIn kind E) {x x' : Q} (alike : kind x' = kind x) (new : L x = none)
    (new' : L x' = none) : L.answer E x' = L.answer E x := by
  have swapped : (L.oracles.map fun O z => O (Equiv.swap x x' z)) = L.oracles := by
    rw [oracles_eq_pi, Law.pi_map_comp (A := fun _ => R) _ (Equiv.swap x x').injective]
    exact congrArg Law.pi (funext fun z => by rw [show L (Equiv.swap x x' z) = L z by grind [Equiv.swap_apply_def]])
  rw [answer, ← swapped, Law.cond_map]
  simp only [symm (Equiv.swap x x') (by grind [Equiv.swap_apply_def]), Law.map_map, Equiv.swap_apply_right, answer]

/-- If `x` has the unrecorded twins `T`, then its value holds at most a fraction `1 / |T|` of the information. -/
theorem SymmetricIn.card_mul_klDiv_le (symm : SymmetricIn kind E) (pos : 0 < L.oracles.pr E) {x : Q} (new : L x = none)
    {T : Finset Q} (twins : ∀ x' ∈ T, kind x' = kind x ∧ L x' = none) : #T * klDiv (L.answer E x) (unif R) ≤ L.surprise E := by
  have sub := L.oracles.support_cond_subset E
  calc #T * klDiv (L.answer E x) (unif R) = ∑ x' ∈ T, klDiv (L.answer E x') (L.oracles.map (· x')) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun x' h => by
          rw [symm.answer_eq (twins x' h).1 new (twins x' h).2, oracles_map_apply (twins x' h).2]
    _ ≤ ∑ x', klDiv (L.answer E x') (L.oracles.map (· x')) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => klDiv_nonneg (Law.support_map_mono sub _)
    _ ≤ klDiv (L.oracles.cond E) L.oracles := by
        simp only [answer, oracles_eq_pi, Law.pi_map_apply] at sub ⊢
        exact sum_klDiv_marginal_le sub
    _ = L.surprise E := klDiv_cond_self pos

/-- While each point has `k` unrecorded twins, each query uses up at most a fraction `1 / k` of the information. -/
theorem SymmetricIn.noticed_le (symm : SymmetricIn kind E) (pos : 0 < L.oracles.pr E) {A : QueryAlg Q R α} {m k : ℕ}
    (hA : A.AtMost m) (twins : ∀ x, ∃ T : Finset Q, k + m ≤ #T ∧ ∀ x' ∈ T, kind x' = kind x ∧ L x' = none) :
    k * L.noticed E A ≤ m * L.surprise E := by
  rw [eq_sub_of_add_eq (surprise_eq_noticed_add pos A).symm]
  induction A generalizing L m with
  | ret a => simpa [view_ret] using mul_nonneg m.cast_nonneg (L.surprise_nonneg E)
  | ask x next ih =>
    obtain _ | m := m
    · simp at hA
    rw [QueryAlg.atMost_ask_succ] at hA
    cases known : L x with
    | some y => exact view_ask_old (k := next) known ▸ ih y pos ((hA y).mono m.le_succ) twins
    | none =>
      have later := (L.answer E x).ex_mono_support fun y hy => ih y (pr_set_pos pos known hy) (hA y) fun z =>
        have ⟨T, large, hT⟩ := twins z
        ⟨T.erase x, by have := T.pred_card_le_card_erase (a := x); omega, by grind [set_apply]⟩
      obtain ⟨T, large, hT⟩ := twins x
      have nonneg := klDiv_nonneg (Law.support_subset_support_unif (L.answer E x))
      have now := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((k.le_add_right _).trans large)) nonneg).trans
        (symm.card_mul_klDiv_le pos known hT)
      simp only [Law.ex_const_mul, Law.ex_sub] at later
      rw [view_ask_new pos known, Law.ex_bind, Nat.cast_succ]
      rw [surprise_eq_klDiv_add pos known] at now ⊢
      linarith [mul_nonneg (m.cast_nonneg (α := ℝ)) nonneg]

/-- **With `m` queries, a symmetric hint about the oracle can hardly be told from a hint about another oracle,** if there are
at least `k + m` points of each kind. -/
theorem SymmetricIn.pr_le [Fintype β] {hint : (Q → R) → β} (symm : SymmetricIn kind hint) {A : β → QueryAlg Q R α} {m k : ℕ}
    (hA : ∀ y, (A y).AtMost m) (pos : 0 < k) (twins : ∀ x, ∃ T : Finset Q, k + m ≤ #T ∧ ∀ x' ∈ T, kind x' = kind x)
    (event : α → Prop) :
    ((randomOracle Q R).pr fun O => event ((A (hint O)).run O)) ≤
      ((randomOracle Q R).ex fun other => (randomOracle Q R).pr fun O => event ((A (hint other)).run O)) +
        √(m / k * log (Fintype.card β) / 2) := by
  have each := (law hint).ex_mono fun y => (Record.empty.close_run (hint · = y) (A y)).pr_le event
  rw [Law.ex_add] at each
  refine le_trans (le_of_eq ?_) (each.trans (add_le_add (by rw [oracles_empty]; rfl)
    (ex_sqrt_half_le _ (fun _ => noticed_nonneg ..) ?_)))
  · rw [oracles_empty]
    exact ((randomOracle Q R).ex_ex_cond hint fun y O => (Law.pure O).pr fun O => event ((A y).run O)).symm
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ex_neg_log_mass_le (law hint)) (by positivity))
    rw [← Law.ex_const_mul]
    refine Law.ex_mono_support _ fun y hy => ?_
    have := SymmetricIn.noticed_le (kind := kind) (L := .empty) (E := (hint · = y)) (k := k)
      (fun σ h O => by simp only [symm σ h O]) (by rw [oracles_empty]; exact Law.mass_pos hy) (hA y) (by simpa using twins)
    rw [surprise, oracles_empty] at this
    rwa [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos.2 pos)]

end MerkleKeySize
