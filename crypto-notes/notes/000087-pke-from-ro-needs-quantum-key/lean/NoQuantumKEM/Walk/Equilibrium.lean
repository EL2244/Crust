import NoQuantumKEM.Walk.Rounds

/-!
# The walk stays in equilibrium

We use the argument of Section 3.1. Put Eve's oracle side by side with the values that she is not using, invented or
real, and forget which are which. A round then proposes to swap one block between these two oracles. Swapping twice
changes nothing, so detailed balance applies: after every round, Eve's oracle and key are nearly a uniform working pair.

The paper first treats exact measurements, and then replaces them one at a time. Here one induction carries the errors
along. It gives both conclusions: the final key works, and few moves are rejected.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum

variable {X Y W : Register} {J : ℕ} (block : X → Fin J)

/-! ## A round swaps a block -/

/-- Eve's oracle and the values that she is not using, when the blocks in `I` are invented. -/
def sideBySide (I : Finset (Fin J)) (p : OraclePair X Y) : OraclePair X Y :=
  (eveOracle block I p, eveOracle block I p.swap)

/-- Exchange the values of two oracles on block `j`. -/
def swapBlock (j : Fin J) (p : OraclePair X Y) : OraclePair X Y :=
  (fun x => if block x = j then p.2 x else p.1 x, fun x => if block x = j then p.1 x else p.2 x)

theorem involutive_sideBySide (I : Finset (Fin J)) : (sideBySide (Y := Y) block I).Involutive := fun p => by
  ext x <;> by_cases h : block x ∈ I <;> simp [sideBySide, eveOracle, h]

theorem involutive_swapBlock (j : Fin J) : (swapBlock (Y := Y) block j).Involutive := fun p => by
  ext x <;> by_cases h : block x = j <;> simp [swapBlock, h]

theorem sideBySide_toggle (j : Fin J) (I : Finset (Fin J)) (p : OraclePair X Y) :
    sideBySide block (toggle j I) p = swapBlock block j (sideBySide block I p) := by
  ext x <;> simp only [sideBySide, swapBlock, eveOracle, mem_toggle, Prod.fst_swap, Prod.snd_swap] <;> grind

/-- The danger of block `j`: the probability that drawing it again breaks the key of a uniform working pair,
multiplied by the mean dimension of the working subspace. -/
def danger (P : (X → Y) → Op W) (j : Fin J) : ℝ :=
  (unif (OraclePair X Y)).ex fun p => expectation (1 - P (swapBlock block j p).1) (P p.1)

namespace Moves
variable [AddCommGroup Y] {P : (X → Y) → Op W} {q : ℕ} {η : ℝ} (moves : Moves P q η)

/-- Eve's key when her oracle is `p.1` and the unused values are `p.2`, whichever blocks are invented. -/
def key (js : List (Fin J)) (p : OraclePair X Y) : Op W :=
  ∑ I, moves.rounds block (sideBySide block I p) (P (sideBySide block I p).1) js I

/-- Whatever is linear in the key and ignores `I` can be computed from `key`. -/
theorem ex_sum_rounds (js : List (Fin J)) (f : OraclePair X Y → Op W → ℝ)
    (linear : ∀ p (σ : Finset (Fin J) → Op W), f p (∑ I, σ I) = ∑ I, f p (σ I)) :
    (unif (OraclePair X Y)).ex (fun p => ∑ I, f (sideBySide block I p) (moves.rounds block p (P p.1) js I)) =
      (unif (OraclePair X Y)).ex fun p => f p (moves.key block js p) := by
  simp only [key, linear, Law.ex_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [← ex_unif_comp (law_bijective (involutive_sideBySide block I).bijective)]
  simp only [involutive_sideBySide block I _]

/-- The walk starts in equilibrium. -/
theorem key_nil (p : OraclePair X Y) : moves.key block [] p = P p.1 := by
  simp only [key, rounds, sum_ite_eq', mem_univ, ite_true]
  exact congrArg P (funext fun _ => ite_eq_left (mem_univ _))

/-- A round is a step of the Metropolis algorithm that proposes to swap a block. -/
theorem key_cons (j : Fin J) (js : List (Fin J)) (p : OraclePair X Y) :
    moves.key block (j :: js) p =
      metropolis (fun p p' => moves.attempt p.1 p'.1) (swapBlock block j) (moves.key block js) p := by
  have current (I) : eveOracle block I (sideBySide block I p) = p.1 :=
    congrArg Prod.fst (involutive_sideBySide block I p)
  have swapped (I) : sideBySide block (toggle j I) (sideBySide block I p) = swapBlock block j p := by
    rw [sideBySide_toggle, involutive_sideBySide]
  have proposed (I) : eveOracle block (toggle j I) (sideBySide block I p) = (swapBlock block j p).1 :=
    congrArg Prod.fst (swapped I)
  have back (I) : sideBySide block (toggle j I) (swapBlock block j p) = sideBySide block I p := by
    rw [← swapped I, involutive_sideBySide]
  conv_rhs => rw [metropolis, key, ← (involutive_toggle j).bijective.sum_comp]
  simp only [key, rounds, metropolis, current, proposed, back, sum_add_distrib,
    ((moves.isInstrument _ _).hasKraus _).map_sum]

/-! ## Equilibrium and its consequences -/

theorem ex_moveError_le (j : Fin J) :
    (unif (OraclePair X Y)).ex (fun p =>
      moveError (moves.attempt p.1 (swapBlock block j p).1) (P p.1) (P (swapBlock block j p).1)) ≤ η :=
  have before := law_fst_of_bijective (Function.bijective_id (α := OraclePair X Y))
  have after := law_fst_of_bijective (involutive_swapBlock (Y := Y) block j).bijective
  moves.error_le (law fun p : OraclePair X Y => (p.1, (swapBlock block j p).1)) ⟨before, after⟩

/-- **Stationarity, inequality (7.1).** After every round, Eve's oracle and key are nearly a uniform working pair, and
nearly independent of the values that she is not using. -/
theorem equilibrium (js : List (Fin J)) :
    (unif (OraclePair X Y)).ex (fun p => traceDist (moves.key block js p) (P p.1)) ≤ js.length * η := by
  induction js with
  | nil => simp [key_nil]
  | cons j earlier ih =>
    simp only [key_cons, List.length_cons, Nat.cast_succ, add_one_mul]
    exact (detailed_balance (fun _ _ => moves.isInstrument _ _) (involutive_swapBlock block j) (fun p => P p.1) _).trans
      (add_le_add ih (moves.ex_moveError_le block j))

/-- **The key does not wear down.** It passes any test nearly as often at the end as at the start. -/
theorem le_mean_test {V : (X → Y) → Op W} (hV : ∀ G, IsEffect (V G)) (js : List (Fin J)) :
    (unif (X → Y)).ex (fun G => expectation (V G) (P G)) - 2 * (js.length * η) ≤ moves.mean block js fun _ => V := by
  have final : moves.mean block js (fun _ => V) = _ :=
    moves.ex_sum_rounds block js (fun p => expectation (V p.1)) fun _ _ => expectation_sum_right ..
  have close := (unif (OraclePair X Y)).abs_ex_sub_le fun p =>
    abs_expectation_sub_le_two_mul (hV p.1) (moves.key block js p) (P p.1)
  rw [Law.ex_const_mul, ex_unif_pair fun p : OraclePair X Y => expectation (V p.1) (P p.1)] at close
  simp only [Law.ex_const] at close
  linarith [(abs_le.1 close).1, moves.equilibrium block js]

/-- **Few blocks stay invented.** Of those that have had their round, each does so about as often as it is dangerous. -/
theorem mean_card_le (hP : ∀ G, IsStarProjection (P G)) {js : List (Fin J)} (nodup : js.Nodup) :
    moves.mean block js (fun I _ => (I.card : ℝ) • 1) ≤
      (J - js.length) * (unif (OraclePair X Y)).ex (fun p => (P p.1).trace.re) +
        ∑ j ∈ js.toFinset, danger block P j + (js.length + 1) * (js.length * η) := by
  simp only [mean, expectation_smul_left, expectation_one_left, mul_comm _ (Complex.re _)]
  induction js with
  | nil => simp [rounds, apply_ite, ← Law.ex_const_mul, mul_comm]
  | cons j earlier ih =>
    obtain ⟨later, nodup⟩ := List.nodup_cons.1 nodup
    have rejections := moves.ex_sum_rounds block earlier
      (fun p σ => (moves.attempt p.1 (swapBlock block j p).1 false σ).trace.re) fun _ _ => by
        rw [((moves.isInstrument _ _).hasKraus _).map_sum, trace_sum, Complex.re_sum]
    have rare := rejections.trans_le <| Law.ex_mono _ fun p =>
      trace_rejected_le (moves.isInstrument _ _) (hP p.1) (P (swapBlock block j p).1) _
    simp only [← sideBySide_toggle, Law.ex_add, Law.ex_const_mul] at rare
    simp only [sideBySide] at rare
    simp only [moves.sum_trace_rounds_mul_card block _ _ later, Law.ex_add, Law.ex_sub]
    rw [List.toFinset_cons, sum_insert (mt List.mem_toFinset.1 later), danger, List.length_cons, Nat.cast_succ]
    linarith [ih nodup, moves.equilibrium block earlier, moves.ex_moveError_le block j]

end Moves

end NoQuantumKEM
