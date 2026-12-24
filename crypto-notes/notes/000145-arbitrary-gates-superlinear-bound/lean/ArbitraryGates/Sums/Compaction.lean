import ArbitraryGates.Sums.Exact
import Superlinear.Oracles.Selection

/-! # Compaction (Lemma 8.6)

A few items of a long list are flagged, and we want them in a short list of *slots*, at a constant number of gates for
each bit. A signed sum need not work out which item goes where. It guesses a way of sending the flagged items to
distinct slots, and weights the guesses with signs that add up to 1. So if the rest of a program has the same result for
every guess of nonzero weight, then the whole program has this result.

The guesses, their signs and the circuits that move the items form a `Selection`. Note 000139's project builds
one from its Lemma 9.2 by repeated halving, just as our paper does. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
open Recursion (Selection)
set_option synthInstance.maxSize 4096
variable {O : Oracle} {ι R : Type} [Fintype ι] [Fintype R] {N n t size : ℕ}

/-- **Lemma 8.6.** It is enough to have `sparsity` slots for each flagged item, where `sparsity` is an absolute
constant. -/
theorem exists_compaction (ι : Type) [Fintype ι] (large : 4 ≤ n) (few : sparsity * t ≤ n) :
    ∃ size ≤ 2 ^ 21 * (Fintype.card ι + n), Nonempty (Selection ι (Fin n) t size) := by
  have enough := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card ι / n))
  have tight := Nat.mul_le_mul_right n (Nat.pow_log_le_add_one 2 (Fintype.card ι / n))
  obtain ⟨size, small, S⟩ := Selection.exists_gathering large few (Nat.log 2 (Fintype.card ι / n)) ι
    (by rw [Nat.pow_succ] at enough; linarith)
  exact ⟨size, by linarith [Nat.div_mul_le_self (Fintype.card ι) n], S⟩

/-- As a step of a program, a selection finds distinct slots for the flagged items and leaves the other slots empty. -/
theorem Solves.select (S : Selection ι R t size) :
    Solves O N (fun flag : ι → Bool => #{i | flag i} ≤ t)
      (fun flag guess => ∀ r i, S.source guess r = some i ↔ flag i ∧ S.slot guess i = r)
      (2 * size + 4 + O.guessPrice * size) := by
  have short := S.short
  have norm : NormLE (fun flag guess => S.sign (flag, guess)) (2 ^ size) := .of_sum fun flag =>
    (sum_le_sum fun _ _ => S.abs_sign _).trans (by simpa [card_strings] using pow_le_pow_right₀ one_le_two short)
  refine ⟨_, (Runs.step S.sign_cheap norm).le (by omega), S.source_iff, fun flag few _ => ?_⟩
  convert S.sum_sign flag few

/-- A product over a few flagged items needs copies of its factor only at the slots. -/
theorem exists_sparse_product (ι : Type) [Fintype ι] {α : Type} [Strings α] {F : α → ℝ} {s t : ℕ}
    (cheap : IsSignedSum F s) :
    ∃ Φ : (ι → Bool × α) → ℝ,
      IsSignedSum Φ (2 ^ 30 * (sparsity * t * (s + len α + 1) + Fintype.card ι * (len α + 1))) ∧
      ∀ x, #{i | (x i).1} ≤ t → Φ x = ∏ i, if (x i).1 then F (x i).2 else 1 := by
  classical
  obtain rfl | pos := t.eq_zero_or_pos
  · refine ⟨_, IsSignedSum.one.mono (Nat.zero_le _), fun x none => (prod_eq_one fun i _ => ite_eq_right fun flag => ?_).symm⟩
    exact (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, flag⟩⟩).not_ge none
  have large : 4 ≤ sparsity * t := by unfold sparsity; omega
  obtain ⟨size, small, ⟨S⟩⟩ := exists_compaction ι large le_rfl
  generalize sparsity * t = n at *
  -- The copy at an empty slot is switched off.
  let factor (item : Bool × α) : ℝ := if item.1 then F item.2 else 1
  have slots : IsSignedSum (fun y : Fin n → Bool × α => ∏ r, factor (y r)) _ :=
    .prod univ fun r _ => .switch (u := 0) (by gates) (cheap.comp (t := 0) (by gates))
  have flags : HasCirc (fun p : (ι → Bool × α) × S.Guess => (fun i => (p.1 i).1, p.2)) 0 := by gates
  have swap : HasCirc (fun p : (ι → Bool × α) × S.Guess => (p.2, p.1)) 0 := by gates
  have term := (S.sign_cheap.comp flags).mul (slots.comp ((S.gather (false, blank α)).comp swap))
  refine ⟨_, term.sum.mono ?_, fun x few => ?_⟩
  · lengths
    linarith [S.short, Nat.mul_le_mul_right (len α) small, Nat.zero_le (n * s), Nat.zero_le (n * len α),
      Nat.zero_le (Fintype.card ι * len α), Nat.zero_le (Fintype.card ι)]
  refine Eq.trans ?_ ((congrArg (· * _) (S.sum_sign _ few)).trans (one_mul _))
  rw [sum_mul]
  refine sum_congr rfl fun guess _ => ?_
  by_cases zero : S.sign (fun i => (x i).1, guess) = 0
  · simp only [zero, zero_mul]
  have entry (r : Fin n) : factor ((S.source guess r).elim (false, blank α) x) =
      ∏ i, if S.source guess r = some i then factor (x i) else 1 := by
    cases S.source guess r <;> simp [factor]
  simp only [entry, S.source_iff _ guess zero]
  refine congrArg _ (prod_comm.trans (prod_congr rfl fun i _ => ?_))
  cases flag : (x i).1 <;> simp [factor, flag]

end ArbitraryGates
