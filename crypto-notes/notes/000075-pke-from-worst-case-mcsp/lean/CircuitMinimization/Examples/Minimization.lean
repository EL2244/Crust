import CircuitMinimization.Examples.Tools
import CircuitMinimization.Learning.Counting
import Shared.LinearAlgebra.GrowthTactic

/-! # Tests of the definitions: circuit minimization and natural properties -/

namespace CircuitMinimization
open Complexity Cryptography Finset Filter Examples

/-- **Exhaustive search solves the problem,** in size about 2^(O(s log s)) N. So the content of the assumption is the bound on the size. -/
theorem gap_solved_by_search {n s b : ℕ} {S : ℝ} (names : n + 2 + s ≤ 2 ^ b) (gap : s ≤ S) :
    ∃ test : TruthTable n → F2, HasCirc test (2 ^ ((b + 2) * (2 * s + 1)) * (2 ^ n + 1)) ∧ SolvesGap test s S := by
  obtain ⟨F, mem, few⟩ := few_small_functions names
  refine ⟨fun t => if t ∈ F then 1 else 0,
    ((HasCirc.sum F fun f _ => hasCirc_eq_const f).congr fun t => by simp).mono (Nat.mul_le_mul few (by simp)), fun f => ?_⟩
  exact ⟨fun small => ite_eq_left ((mem f).2 (small.mono (by simp))),
    fun big => ite_eq_right fun listed => big (((mem f).1 listed).mono (Nat.le_floor gap))⟩

/-- A test accepts every table that is zero wherever it looks, so all those tables must have small circuits. -/
theorem SolvesGap.reads_most {n t b : ℕ} {test : TruthTable n → F2} {s S : ℝ} (solves : SolvesGap test s S)
    (small : HasCirc test t) (names : n + 2 + ⌊S⌋₊ ≤ 2 ^ b) : 2 ^ n ≤ (b + 2) * (2 * ⌊S⌋₊ + 1) + (2 * t + 1) := by
  obtain ⟨J, few, reads⟩ := reads_few_bits small
  obtain ⟨F, mem, count⟩ := few_small_functions names
  let fill (g : ↥Jᶜ → F2) : TruthTable n := Function.extend Subtype.val g 0
  have accepted (g) : test (fill g) = 1 :=
    (reads fun x seen => Function.extend_apply' _ _ _ (by simpa using seen)).trans ((solves 0).1 (IsProj.const 0).hasCirc)
  have easy (g) : fill g ∈ F := (mem _).2 (by_contra fun big => zero_ne_one (((solves _).2 big).symm.trans (accepted g)))
  have distinct : Function.Injective fill := Function.extend_injective Subtype.val_injective _
  have many := card_le_card_of_injOn (s := univ) (t := F) fill (fun g _ => easy g) distinct.injOn
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card, card_compl, show Fintype.card (Str n) = 2 ^ n by simp] at many
  have := (Nat.pow_le_pow_iff_right one_lt_two).1 (many.trans count)
  omega

/-- **No trivial test refutes the assumption.** For δ < 1, it holds with the size N/4 in place of N^(1 + δ). -/
theorem gap_needs_linear_size {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ s (test : TruthTable n → F2), SolvesGap test s ((2 ^ n : ℝ) ^ δ) → ¬HasSize test (2 ^ n / 4) := by
  filter_upwards [(by growth : ∀ᶠ n : ℕ in atTop, n + 2 + (2 ^ n : ℝ) ^ δ ≤ 2 ^ n),
    (by growth : ∀ᶠ n : ℕ in atTop, (n + 2) * (2 * (2 ^ n : ℝ) ^ δ + 1) + 1 < 2 ^ n / 2)] with n names long s test solves small
  have gates := Nat.floor_le (a := (2 ^ n : ℝ) ^ δ) (by positivity)
  have quarter := Nat.floor_le (a := (2 ^ n / 4 : ℝ)) (by positivity)
  have most := solves.reads_most (b := n) small (by rify; linarith)
  rify at most
  linarith [mul_le_mul_of_nonneg_left gates n.cast_nonneg]

/-- **Both cases of the promise occur** for δ < 1. -/
theorem both_cases_occur {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) :
    ∀ᶠ n : ℕ in atTop, (∃ f : TruthTable n, HasSize f 0) ∧ ∃ f : TruthTable n, ¬HasSize f ((2 ^ n : ℝ) ^ δ) :=
  (gap_needs_linear_size pos lt).mono fun _ hard => ⟨⟨_, (IsProj.const 0).hasCirc⟩, by_contra fun none =>
    hard 0 (fun _ => 1) (fun f => ⟨fun _ => rfl, fun big => (none ⟨f, big⟩).elim⟩) (IsProj.const 1).hasCirc⟩

/-- **The two cases do not overlap** at large lengths, so the assumption does not hold merely because no answer is right. -/
theorem cases_are_disjoint {c δ : ℝ} (c_pos : 0 < c) (δ_pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : TruthTable n, HasSize f (c * n) → HasSize f ((2 ^ n : ℝ) ^ δ) :=
  (by growth : ∀ᶠ n : ℕ in atTop, c * n ≤ (2 ^ n : ℝ) ^ δ).mono fun _ le _ small => small.mono (Nat.floor_mono le)

/-- **The assumption can fail.** For δ > 1 no function needs N^δ gates, and there is nothing to decide. -/
theorem not_hard_for_large_exponent {δ : ℝ} (large : 1 < δ) : ∀ᶠ n : ℕ in atTop, ∀ s, ¬MinimizationIsHard n s δ := by
  filter_upwards [(by growth : ∀ᶠ n : ℕ in atTop, 2 ^ n * (n + 2) ≤ (2 ^ n : ℝ) ^ δ)] with n room s hard
  exact hard ⟨fun _ => 1, (IsProj.const 1).hasCirc, fun f => ⟨fun _ => rfl, fun big =>
    (big ((HasCirc.table f).mono (Nat.le_floor (by simpa using room)))).elim⟩⟩

/-- **A natural property exists against very small circuits.** They ignore some variable, so their tables have an even number of ones. -/
theorem natural_property_against_few_gates {n s : ℕ} (few : 2 * s + 1 < n) : NaturalPropertyExists n s := by
  refine ⟨fun f => ∑ x, f x, (HasCirc.sum (s := 0) univ fun x _ => IsProj.hasCirc (by fun_prop)).mono (by simp),
    (fair_of_flips (Pi.single 0 1) fun f => ?_).ge, fun f small => ?_⟩
  · simpa only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true] using F2.add_one_eq_one_iff
  · obtain ⟨J, short, reads⟩ := reads_few_bits (small.mono (Nat.floor_natCast s).le)
    obtain ⟨i, unread⟩ : Jᶜ.Nonempty := card_pos.1 (by rw [card_compl, Fintype.card_fin]; omega)
    have same (x : Str n) : f (x + Pi.single i 1) = f x := reads fun j read => by
      simp [show j ≠ i from fun e => mem_compl.1 unread (e ▸ read)]
    exact sum_ninvolution (· + Pi.single i 1) (fun x => by rw [same, CharTwo.add_self_eq_zero]) (by simp) (by simp)
      fun x => by rw [add_assoc, ZModModule.add_self, add_zero]

/-- **No natural property exists against all functions.** -/
theorem no_natural_property_against_all_functions (n : ℕ) : ¬NaturalPropertyExists n (2 ^ n * (n + 2)) := fun ⟨test, _, large, rejects⟩ => by
  rw [Law.pr_eq_zero _ fun f => (rejects f ((HasCirc.table f).mono (Nat.le_floor (by simp)))).trans_ne zero_ne_one] at large
  norm_num at large

end CircuitMinimization
