import MaxCutOneWay.Background.Models
import MaxCutOneWay.Statements
import MaxCutOneWay.Verifier.Williams

/-!
# Long weights are essential (Section 6)

If the weights have only `ρ N` bits, then Williams's algorithm needs no prover. It tells in time
`2 ^ (ρ N) · 2 ^ (ω N / 3)` whether some cut has a given weight, and polynomially many such questions find the maximum,
one bit of the weights at a time. The algorithm tosses no coins.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles MerklePuzzles.Cuts Exponential

namespace ShortWeights
open Verifier

/-! ## The algorithm -/

section
variable {N : ℕ} (A h : ℕ) (w : Fin N → Fin N → Long 1 N)

/-- Add the bound `A` on the weights to what each pair of vertices contributes, and write the result with `h` bits. -/
def shiftedTerms : Terms N (Numeral h 1) := fun u v a b l =>
  let shifted := Fin.ofNat (2 ^ h) ((if u < v ∧ a ≠ b then (w u v).val else 0) + A).toNat
  ⟨shifted.val / 2 ^ l.val % 2, Nat.mod_lt _ two_pos⟩

/-- Find the maximum for the shifted terms, and shift it back. -/
def heaviest : Bounded (N * N * 2 ^ N ^ 1) :=
  recenter _ (value (search (shiftedTerms A h w) h) + N * N * 2 ^ N ^ 1 - N * N * A)

variable {A h w} (short : ∀ u v, |(w u v).val| ≤ A) (enough : 2 * A < 2 ^ h)
include short enough

theorem total_shiftedTerms (x : Fin N → Fin 2) :
    (total (values (shiftedTerms A h w)) x : ℤ) = cutWeight 1 N w x + (N * N * A : ℕ) := by
  have term (u v a b) : (value (shiftedTerms A h w u v a b) : ℤ) = (if u < v ∧ a ≠ b then (w u v).val else 0) + A := by
    have := abs_le.1 (short u v)
    simp only [value, shiftedTerms]
    rw [sum_digits, Fin.val_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt] <;> split_ifs <;> omega
  simp only [total, values, Nat.cast_sum, term, Finset.sum_add_distrib, ite_and, cutWeight, pairSum]
  simp [mul_assoc]

/-- For short weights, the answer is right. -/
theorem isGreatest_heaviest : IsGreatest (Set.range (cutWeight 1 N w)) (heaviest A h w).val := by
  obtain ⟨⟨best, attained⟩, le⟩ := isMaximum_search (shiftedTerms A h w)
  have shifted := total_shiftedTerms short enough best
  have greatest (x : Fin N → Fin 2) : cutWeight 1 N w x ≤ cutWeight 1 N w best := by
    have := total_shiftedTerms short enough x
    have := le ⟨x, rfl⟩
    omega
  have nonneg : 0 ≤ cutWeight 1 N w best := le_trans (by simp [cutWeight, pairSum]) (greatest fun _ => 0)
  have bounded : cutWeight 1 N w best ≤ (N * N * 2 ^ N ^ 1 : ℕ) :=
    pairSum_le fun u v => by split_ifs; exacts [(abs_le.1 (w u v).2).2, Nat.cast_nonneg _]
  have answer : (heaviest A h w).val = cutWeight 1 N w best := by
    simp only [heaviest, recenter]
    split_ifs <;> omega
  rw [answer]
  exact ⟨⟨best, rfl⟩, Set.forall_mem_range.2 greatest⟩

end

/-! ## Its cost, when the shifted terms have `ξ N` bits -/

variable [Model] (h : ℕ → ℕ) [Param h] [Small h] {ξ a : ℝ} (digits : Grows (fun N => 2 ^ h N) ξ)

scoped instance : Param fun N => 2 ^ N ^ 1 := .of_eq scale fun N => congrArg (2 ^ ·) (pow_one N).symm

include digits

/-- A short number fits in a word. -/
theorem local_value (K : ℕ → ℕ) : Local fun N (d : Numeral (h N) (K N)) => value d :=
  have power : Local fun N (p : Numeral (h N) (K N) × Fin (h N)) => 2 ^ p.2.val :=
    .pow digits.poly fun _ p => Nat.pow_le_pow_right two_pos p.2.2.le
  Local.sum (u := fun N (d : Numeral (h N) (K N)) l => (d l).val * 2 ^ l.val)
    (.table ((Local.id.fst.app Local.id.snd).fin_val.mul power))

variable (lt : ξ + ω / 3 < a)
include lt

open Classical in
/-- Some cut has the target weight if the count is not zero. -/
theorem fast_exact (K : ℕ → ℕ) [Param K] [Small K] :
    Fast a fun N (p : Terms N (Numeral (h N) 1) × Numeral (h N) (K N)) =>
      decide (Attained (values p.1) (value p.2)) := by
  have := digits.nonneg
  have := Param.pow (m := fun _ => 2) (k := h) digits.poly
  have := local_value h digits fun _ => 1
  have := local_value h digits K
  have counting := count_solutions (X := fun N => Terms N (Numeral (h N) 1) × Numeral (h N) (K N)) .infer
    (fun N => h N * (1 * 2 ^ h N) + h N * (K N * 2 ^ h N)) (ξ := ξ) .infer lt
    (f := fun _ p => values p.1) (t := fun _ p => value p.2) (by locality) (by locality)
    (fun _ _ _ _ _ _ => (value_le _).trans (Nat.le_add_right ..)) fun _ _ => (value_le _).trans (Nat.le_add_left ..)
  have := counting.nonneg
  refine (counting.step fun _ _ solutions => decide (solutions ≠ 0)).of_eq fun N p => decide_eq_decide.2 ?_
  rw [Finset.card_ne_zero, Finset.filter_nonempty_iff, Attained, (cutOf_surjective N).exists]
  simp only [Finset.mem_univ, true_and]

/-- Each round of the search asks one such question for each value of the next digit. -/
theorem fast_maximum : Fast a fun N (f : Terms N (Numeral (h N) 1)) => search f (h N) := by
  have asking := fast_exact h digits lt fun N => N * N * 1
  have := asking.nonneg
  have questions : Fast a
    fun N (p : Terms N (Numeral (h N) 1) × ℕ × Numeral (h N) (N * N * 1)) (e : Fin (N * N * 1 + 1)) =>
      (rounded (h N - 1 - p.2.1) p.1, roundDown (h N - 1 - p.2.1) (setDigit p.2.2 (h N - 1 - p.2.1) e)) := Fast.of_local
  have round := (questions.each asking).step fun N p yes => setDigit p.2.2 (h N - 1 - p.2.1) (largest yes)
  have start : Fast a fun N (f : Terms N (Numeral (h N) 1)) => search f 0 :=
    Fast.of_local (by simp only [search]; locality)
  exact Fast.loop h (fun N (f : Terms N (Numeral (h N) 1)) => search f) start round fun _ _ _ _ => rfl

theorem fast_heaviest (A : ℕ → ℕ) [Param A] :
    Fast a fun N (w : Fin N → Fin N → Long 1 N) => heaviest (A N) (h N) w := by
  have searching := fast_maximum h digits lt
  have := searching.nonneg
  have := Param.pow (m := fun _ => 2) (k := h) digits.poly
  have := local_value h digits fun N => N * N * 1
  have shifting : Fast a fun N (w : Fin N → Fin N → Long 1 N) => shiftedTerms (A N) (h N) w :=
    Fast.of_local (by unfold shiftedTerms; locality)
  exact (searching.comp shifting).step
    fun N _ best => recenter (N * N * 2 ^ N ^ 1) (value best + N * N * 2 ^ N ^ 1 - N * N * A N)

end ShortWeights

open ShortWeights in
/-- The algorithm is built in the intersection of the two models, so it is both a circuit and a program. -/
theorem solvedIn_shortMaxCut {ρ γ : ℝ} (nonneg : 0 ≤ ρ) (lt : ρ + ω / 3 < γ) : SolvedIn γ (shortMaxCut ρ) := by
  let _ := circuitsAndPrograms
  obtain ⟨a, slower, faster⟩ := exists_between lt
  -- The weights are below a bound `A` that can be computed, and that has hardly more than `ρ N` bits.
  obtain ⟨ξ, longer, shorter⟩ := exists_between (lt_sub_iff_add_lt.2 slower)
  obtain ⟨A, _, grows, large⟩ := exists_param_between nonneg longer
  have := grows.nonneg
  obtain ⟨h, _, _, digits, enough⟩ := exists_two_pow_ge (x := ξ) (fun N => 2 * A N + 1) .infer
  have fast := fast_heaviest h digits (lt_sub_iff_add_lt.1 shorter) A
  have := fast.nonneg
  obtain ⟨program, circuit⟩ := fast.realized.explicit .written .written faster
  simp only [scale_rpow] at program circuit large
  have correct (N : ℕ) (w : Fin N → Fin N → Long 1 N) (valid : (shortMaxCut ρ N).valid w) :
      (shortMaxCut ρ N).correct w (heaviest (A N) (h N) w) :=
    isGreatest_heaviest (fun u v => by exact_mod_cast (valid u v).trans (large N).2) (enough N)
  exact ⟨circuit.mono fun N small => solvedWithoutCoins_of_pure (P := shortMaxCut ρ N) small (correct N), _, program,
    .of_forall fun N w valid => le_of_le_of_eq (b := 1) (by norm_num) (ite_eq_left (correct N w valid)).symm⟩

/-- **Section 6.** -/
theorem short_weights_are_easy : ShortWeightsAreEasy :=
  ⟨fun _ _ => solvedIn_shortMaxCut, fun published => solvedIn_shortMaxCut (by norm_num) (by linarith)⟩

end MaxCutOneWay
