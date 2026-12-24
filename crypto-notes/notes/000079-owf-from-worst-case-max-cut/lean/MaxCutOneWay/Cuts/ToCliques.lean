import MaxCutOneWay.Background.Exponential
import MaxCutOneWay.Background.Models
import MerklePuzzles.Graphs.Cuts

/-!
# From cuts to cliques (Lemma 9.3)

Divide the `N` variables into `k` sets of `ν`, and make a vertex for each assignment to a set. Then an assignment is a
clique. A random modulus shortens the weights to `N + o(N)` bits, which matters here because longer weights have more
carries. The companion paper (note 000076) then handles weights of any polynomial length, and finds the maximum by asking about exact
weights.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles MerklePuzzles.Cuts Filter Classical

section
variable [Scale] [Model] {good : Filter ℕ} {a ρ : ℝ} {k ν m : ℕ → ℕ} [Param m] [Small m]

/-- A modulus of `m + o(log n)` bits is long enough to tell `2 ^ m` numbers of `H` bits from a target. -/
theorem exists_modulus_length (cuts : Grows (fun N => 2 ^ m N) 1) (H : ℕ → ℕ) [Param H] [Small H] :
    ∃ ℓ, Param ℓ ∧ Small ℓ ∧ Grows (fun N => 2 ^ ℓ N) 1 ∧ ∀ N, 2 * (ℓ N + 1 + ℓ N * (2 ^ m N * H N)) ≤ 2 ^ ℓ N := by
  obtain ⟨s, _, _, _, enough⟩ := exists_two_pow_ge (x := 0) (fun N => 4 * (m N + 1) * (H N + 1)) Small.grows
  have product : Grows (fun N => 2 ^ m N * 2 ^ s N * 2 ^ s N) 1 := .infer
  refine ⟨fun N => m N + s N + s N, inferInstance, inferInstance, product.of_le fun N => by rw [pow_add, pow_add],
    fun N => ?_⟩
  have bits : m N + s N + s N + 1 ≤ (m N + 1) * (2 * 2 ^ s N) := by nlinarith [Nat.lt_two_pow_self (n := s N)]
  calc _ ≤ 2 * ((m N + s N + s N + 1) * 2 ^ m N + (m N + s N + s N + 1) * (2 ^ m N * H N)) :=
        Nat.mul_le_mul_left 2 (add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (by gcongr; simp))
    _ = (m N + s N + s N + 1) * (2 * (H N + 1) * 2 ^ m N) := by ring
    _ ≤ 2 ^ (m N + s N) * (4 * (m N + 1) * (H N + 1)) := by linear_combination 2 * (H N + 1) * 2 ^ m N * bits
    _ ≤ 2 ^ (m N + s N + s N) := by grw [enough N, ← pow_add]

variable (good a k ν) in
/-- Zero-Weight `k`-Clique is solved for parts of `2 ^ ν` vertices and weights up to `n ^ (1 + o(1))`. -/
def DecidesCliques : Prop := ∀ (W : ℕ → ℕ) [Param W], Grows W 1 →
  Computes good a fun N (w : Weights (k N) (2 ^ ν N) (W N)) => decide (∃ v, cliqueWeight w v = 0)

variable [Param k] [Small k] [Param fun N => 2 ^ ν N] [vertices : Grows (fun N => 2 ^ ν N) ρ]
  (solver : DecidesCliques good a k ν) (two : ∀ N, 2 ≤ k N) (covers : ∀ N, m N ≤ k N * ν N) (graphs : 2 * ρ ≤ a)
include solver two covers graphs

/-- **Weights of `(1 + o(1)) log n` bits.** Write down the graph, and look for a clique of weight zero. -/
theorem DecidesCliques.attained (Q T : ℕ → ℕ) [Param Q] [Param T] (weights : Grows Q 1) (target : Grows T 1) :
    Computes good a fun N (p : Terms (m N) (Fin (Q N)) × Fin (T N)) =>
      decide (Attained (fun u v a b => p.1 u v a b) p.2) := by
  have := vertices.nonneg
  have bit : Local fun N (p : Fin (2 ^ ν N) × Fin (m N)) => p.1.val / 2 ^ (p.2.val / k N) :=
    .div_pow m vertices.poly (fun _ p => p.1.2.le) fun _ p => (Nat.div_le_self ..).trans p.2.2.le
  have edges : Local fun N (x : Terms (m N) (Fin (Q N)) × Fin (T N)) p p' y y' =>
      (graph (k N) (2 ^ ν N) x.1 x.2 p p' y y').val := by
    simp only [graph]
    locality
  have build : Fast a fun N (p : Terms (m N) (Fin (Q N)) × Fin (T N)) => graph (k N) (2 ^ ν N) p.1 p.2 :=
    .of_local (edges.recode fun _ _ => rfl)
  exact ((solver (fun N => m N * m N * Q N + T N) Grows.infer).comp build.computes).of_eq
    fun N p => decide_eq_decide.2 (exists_clique_iff (two N) (covers N) ..)

/-- **Modulo a number of that length.** The reduced terms have to add up to one of a few targets. -/
theorem DecidesCliques.modulo (Q T M : ℕ → ℕ) [Param M] [modulus : Grows M 1] :
    Computes good a fun N (p : (Terms (m N) (Fin (Q N)) × Fin (T N)) × Fin (M N)) =>
      decide (AttainedMod (p.2 + 1) (fun u v a b => p.1.1 u v a b) p.1.2) := by
  have := vertices.nonneg
  have questions : Fast a fun N (p : (Terms (m N) (Fin (Q N)) × Fin (T N)) × Fin (M N)) (i : Fin (m N * m N + 1)) =>
      (fun u v a b => remainder p.2 (p.1.1 u v a b), (⟨remainder p.2 p.1.2 + (p.2.val + 1) * i.val,
        Nat.add_lt_add_of_lt_of_le (Fin.is_lt _) (Nat.mul_le_mul p.2.2 i.is_le)⟩ : Fin (M N + M N * (m N * m N)))) :=
    .of_local
  have answers := (solver.attained two covers graphs M (fun N => M N + M N * (m N * m N)) modulus .infer).each questions
  refine (answers.step fun _ _ yes => decide (∃ i, yes i = true)).of_eq fun N p => decide_eq_decide.2 ?_
  simp only [decide_eq_true_eq, attainedMod_iff p.2.val.succ_pos]
  rfl

/-- **Weights of `O(log n)` bits.** Answer yes if the target is attained modulo each of many random numbers. -/
theorem DecidesCliques.decidesShort (cuts : Grows (fun N => 2 ^ m N) 1) : DecidesShort good a m := by
  intro Q T _ _
  have : 0 ≤ a := by linarith [vertices.nonneg]
  obtain ⟨c, short⟩ := (Param.poly (m := fun N => m N * m N * Q N + T N)).exists_lt_two_pow
  obtain ⟨ℓ, _, _, grows, long⟩ := exists_modulus_length cuts fun N => c * logScale N
  have := Param.pow (m := fun _ => 2) (k := ℓ) grows.poly
  have questions : Fast a fun N
    (p : (Terms (m N) (Fin (Q N)) × Fin (T N)) × (Fin (2 * ℓ N * repetitions N) → Fin (2 ^ ℓ N))) j => (p.1, p.2 j) :=
    .of_local
  have answers := (solver.modulo two covers graphs Q T fun N => 2 ^ ℓ N).each questions
  refine (answers.step fun _ _ yes => decide (∀ j, yes j = true)).of_random
    (.pow_repetitions (Real.exp_pos (-1)) (by simp)) (.of_forall fun N ⟨f, t⟩ => ?_)
  have := short N
  simpa only [ne_eq, decide_eq_decide, decide_eq_true_eq] using pr_test_wrong (f := fun u v a b => f u v a b) (t := t)
    (fun x => (sum_pairs_le fun u v => (f u v (x u) (x v)).2.le).trans (by omega)) (by omega) (long N) (repetitions N)

end

open Exponential

/-- What the reduction needs to know about a problem on `N` variables. Its answers are unique, its inputs and outputs
have `2 ^ o(N)` bits, and it costs no more than deciding exact weight for weights of `O(N)` bits. -/
structure ReducesToExactWeight (P : ℕ → Problem) : Prop where
  unique : ∀ N, Unambiguous (P N)
  short : Small fun N => Written.length (P N).Input + Written.length (P N).Output
  solvable [Model] {good : Filter ℕ} {a : ℝ} : (DecidesShort good a fun N => N) → good ≤ atTop → Solvable good a P

variable {P : ℕ → Problem}

/-- The companion paper shows this for all four problems. -/
theorem ReducesToExactWeight.of_mem (problem : P ∈ cutProblems) : ReducesToExactWeight P where
  unique := cutProblems_unique problem
  short := cutProblems_short problem
  solvable short large := by
    obtain ((⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩ := problem
    · exact (isCSP_cspWeight c).solvable_exactWeight short large grows_two_pow.poly
    · exact (isCSP_cspWeight c).solvable_maxWeight short large grows_two_pow.poly
    · exact (isCSP_cutWeight c).solvable_exactWeight short large grows_two_pow.poly
    · exact (isCSP_cutWeight c).solvable_maxWeight short large grows_two_pow.poly

/-- The coins of a circuit for such a problem can be removed, at an arbitrarily small loss in the exponent. -/
theorem ReducesToExactWeight.without_coins (problem : ReducesToExactWeight P) {t γ : ℝ} (nonneg : 0 ≤ t) (lt : t < γ) :
    ∀ᶠ N in atTop,
      (∃ A, InSize A (exponential t N) ∧ (P N).SolvedBy A) → (P N).SolvedWithoutCoins (exponential γ N) := by
  simpa only [scale_rpow]
    using eventually_without_coins (τ := γ) problem.unique problem.short.grows nonneg (by linarith)

/-- **Lemma 9.3.** -/
theorem DecidesCliques.solvable [Model] {good : Filter ℕ} {a ρ : ℝ} {k ν : ℕ → ℕ} [Param k] [Small k]
    [Param fun N => 2 ^ ν N] [Grows (fun N => 2 ^ ν N) ρ] (solver : DecidesCliques good a k ν) (two : ∀ N, 2 ≤ k N)
    (covers : ∀ N, N ≤ k N * ν N) (graphs : 2 * ρ ≤ a) (large : good ≤ atTop) (problem : ReducesToExactWeight P) :
    Solvable good a P :=
  problem.solvable (solver.decidesShort (m := fun N => N) two covers graphs grows_two_pow) large

end MaxCutOneWay
