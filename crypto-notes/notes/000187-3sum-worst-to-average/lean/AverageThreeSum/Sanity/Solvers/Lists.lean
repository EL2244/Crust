import AverageThreeSum.Sanity.Solvers.Success
import AverageThreeSum.Sums.Forms
import AverageThreeSum.Wedge.Search
import Shared.LinearAlgebra.Estimates

/-!
# The textbook algorithm for lists

For each pair of positions, it looks up the entry that is missing from the sum. To show that it also tells planted lists
from uniform ones, we need that a uniform list often has no solution.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles

section
variable {Γ : Type} [AddCommGroup Γ] {n : ℕ}

/-- Extend the pair `e` to a triple with the target sum, by the first position that holds the missing entry. -/
def extendPair (p : (Fin n → Γ) × Γ) (e : Fin n × Fin n) : Option (Triple n) :=
  (first fun u => p.1 u = p.2 - p.1 e.2 - p.1 e.1).bind fun u => asTriple u e.1 e.2

/-- Given a list and a target, extend the first pair that can be extended. -/
def textbookSearch (p : (Fin n → Γ) × Γ) : Option (Triple n) :=
  (someWith fun e => (extendPair p e).isSome).bind fun e => extendPair p e

theorem textbookSearch_finds : AlwaysFinds (lessTarget (tripleSum Γ n)) textbookSearch where
  sound p I found := by
    obtain ⟨e, -, extended⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨u, missing, ordered⟩ := Option.bind_eq_some_iff.1 extended
    obtain ⟨_, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 ordered
    simp [lessTarget, tripleSum_eq, (first_eq_some.1 missing).1]
  complete p I zero := by
    have missing : p.1 (I.val 0) = p.2 - p.1 (I.val 2) - p.1 (I.val 1) := by
      rwa [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← tripleSum_eq, ← sub_eq_zero]
    -- The lookup returns the first position of `I` or an earlier one, so the three are in order.
    have extended : (extendPair p (I.val 1, I.val 2)).isSome := by
      rcases found : first fun u => p.1 u = p.2 - p.1 (I.val 2) - p.1 (I.val 1) with _ | u
      · exact absurd missing (first_eq_none.1 found _)
      have early : u ≤ I.val 0 := not_lt.1 fun lt => (first_eq_some.1 found).2 _ lt missing
      simp [extendPair, found, asTriple, early.trans_lt I.2.1, I.2.2]
    obtain ⟨e, chosen, extended⟩ := someWith_spec (p := fun e => (extendPair p e).isSome) ⟨_, extended⟩
    rwa [textbookSearch, chosen]

variable [Finite Γ]

/-- Draw the entries one at a time. Each has to avoid at most `m²` values. -/
private theorem pow_le_pr_no_triple (σ : Γ) {m : ℕ} (sparse : (m ^ 2 / Nat.card Γ : ℝ) ≤ 1) (le : n ≤ m) :
    (1 - m ^ 2 / Nat.card Γ : ℝ) ^ n ≤ (unif (Fin n → Γ)).pr fun h => ¬ ∃ I, tripleSum Γ n h I = σ := by
  classical
  induction n with
  | zero => exact (pow_zero _).trans_le (Law.pr_eq_one _ fun _ ⟨I, _⟩ => (I.val 0).elim0).ge
  | succ n ih =>
    have avoids (h : Fin n → Γ) :
        1 - m ^ 2 / Nat.card Γ ≤ (unif Γ).pr fun x => ¬ ∃ e : Fin n × Fin n, x = σ - h e.2 - h e.1 := by
      refine (sub_le_sub_left ((Law.pr_exists_le_card_mul_const _ fun _ => (mass_unif' _).le).trans ?_) 1).trans
        (Law.pr_not ..).ge
      rw [mul_one_div, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow]
      gcongr
      omega
    have stays (x : Γ) (h : Fin n → Γ) : (∃ I, tripleSum Γ (n + 1) (Fin.cons x h) I = σ) →
        (∃ I, tripleSum Γ n h I = σ) ∨ ∃ e : Fin n × Fin n, x = σ - h e.2 - h e.1 := by
      rintro ⟨⟨I, order⟩, eq⟩
      obtain ⟨v, second⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt order.1)
      obtain ⟨w, third⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt order.2)
      rcases Fin.eq_zero_or_eq_succ (I 0) with new | ⟨u, old⟩
      · exact .inr ⟨(v, w), by simp [← eq, tripleSum_eq, new, second, third]⟩
      · exact .inl ⟨⟨![u, v, w], by simpa [old, second, third] using order⟩,
          by simp [← eq, tripleSum_eq, old, second, third]⟩
    rw [pow_succ, ← pr_unif_equiv ((Equiv.prodComm ..).trans (Fin.consEquiv fun _ => Γ)), pr_unif_prod]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.2 sparse)).trans ?_
    rw [Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun h => ?_
    split_ifs with solvable
    · exact (zero_mul _).trans_le (Law.pr_nonneg ..)
    · exact (one_mul _).trans_le <| (avoids h).trans <|
        Law.pr_mono _ fun x avoided solution => (stays x h solution).elim solvable avoided

/-- A uniform list has no triple with a given sum with constant probability, even where a union bound says nothing. -/
theorem exp_le_pr_no_triple (σ : Γ) {C : ℕ} (large : n ^ 3 ≤ C * Nat.card Γ) (long : 2 * C < n) :
    Real.exp (-(2 * C)) ≤ (unif (Fin n → Γ)).pr fun h => ¬ ∃ I, tripleSum Γ n h I = σ := by
  replace long : (2 * C : ℝ) < n := by exact_mod_cast long
  have total : n * (n ^ 2 / Nat.card Γ : ℝ) ≤ C := by
    rw [← mul_div_assoc, ← pow_succ', div_le_iff₀ (Nat.cast_pos.2 Nat.card_pos)]
    exact_mod_cast large
  have half : (n ^ 2 / Nat.card Γ : ℝ) ≤ 1 / 2 := le_of_lt (lt_of_mul_lt_mul_left (by linarith) n.cast_nonneg)
  calc _ ≤ Real.exp (-(2 * n * (n ^ 2 / Nat.card Γ))) := Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := Real.exp_neg_two_mul_le_one_sub_pow (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) half n
    _ ≤ _ := pow_le_pr_no_triple σ (by linarith) le_rfl

end

/-- The algorithm makes `n²` lookups. -/
theorem fast_textbookSearch [Scale] [Model] {Γ : ℕ → Type} [∀ n, AddCommGroup (Γ n)] [∀ n, Stored (Γ n)]
    [∀ n, Numbered (Γ n)] [∀ n, Written (Γ n)] (group : Arithmetic Γ) :
    Fast 2 fun n (p : (Fin n → Γ n) × Γ n) => textbookSearch p := by
  have := group.index
  have := group.legible.sized
  have := group.sub
  have := Grows.length
  have missing := Fast.first (a := 2) (m := fun n => n) (key := fun n (p : (Fin n → Γ n) × Γ n) => p.1)
    (query := fun n p (e : Fin n × Fin n) => p.2 - p.1 e.2 - p.1 e.1) .of_local .of_local
  have extended := missing.step (fun n _ found (e : Fin n × Fin n) => (found e).bind fun u => asTriple u e.1 e.2)
    (by unfold asTriple; locality)
  have chosen := (fast_someWith (a := 2) fun n => Fin n × Fin n).call
    fun n (triple : Fin n × Fin n → Option (Triple n)) e => (triple e).isSome
  exact (chosen.step fun _ triple pair => pair.bind fun e => triple e).comp extended

end AverageThreeSum
