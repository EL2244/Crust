import MerklePuzzles.Graphs.Cuts.Moduli
import MerklePuzzles.Graphs.Cuts.Numerals
import MerklePuzzles.Graphs.Questions

/-!
# Weighted 2-CSP from cliques of weight zero (Lemma 12.11)

An algorithm for cliques decides exact weight when the weights are short, hence modulo a short number, hence for long
weights, and hence it finds the maximum. Each step makes `n ^ o(1)` calls to the one before.
-/

noncomputable section
namespace MerklePuzzles.Cuts
open Filter Classical

variable [Scale] [Model] {good : Filter ℕ} {a ρ : ℝ} {m ν h K K' Q : ℕ → ℕ} [Param m] [Small m] [Param h] [Small h]

/-- Exact weight is decided when the weights and the target fit in a word. -/
def DecidesShort (good : Filter ℕ) (a : ℝ) (m : ℕ → ℕ) : Prop :=
  ∀ (Q T : ℕ → ℕ) [Param Q] [Param T], Computes good a fun N (p : Terms (m N) (Fin (Q N)) × Fin (T N)) =>
    decide (Attained (fun u v a b => p.1 u v a b) p.2)

/-- **Short weights.** Write down the graph, which has `n ^ (2 ρ)` edges, and look for a clique of weight zero. -/
theorem decidesShort_of_cliques {k : ℕ} (two : 2 ≤ k) [Param fun N => 2 ^ ν N] [Grows (fun N => 2 ^ ν N) ρ]
    (covers : ∀ N, m N ≤ k * ν N) (le : 2 * ρ ≤ a) (cliques : FindsCliques k (fun N => 2 ^ ν N) good a) :
    DecidesShort good a m := by
  intro Q T _ _
  have := Grows.nonneg (f := fun N => 2 ^ ν N)
  have bit : Local fun N (p : Fin (2 ^ ν N) × Fin (m N)) => p.1.val / 2 ^ (p.2.val / k) :=
    .div_pow m (.infer fun N => 2 ^ ν N) (fun _ p => p.1.2.le) fun _ p => (Nat.div_le_self ..).trans p.2.2.le
  have weights : Local fun N (x : Terms (m N) (Fin (Q N)) × Fin (T N)) p p' y y' =>
      (graph k (2 ^ ν N) x.1 x.2 p p' y y').val := by
    simp only [graph]
    locality
  have build : Fast a fun N (p : Terms (m N) (Fin (Q N)) × Fin (T N)) => graph k (2 ^ ν N) p.1 p.2 :=
    .of_local (weights.recode fun _ _ => rfl)
  exact ((cliques fun N => m N * m N * Q N + T N).comp build.computes).of_eq
    fun N p => decide_eq_decide.2 (exists_clique_iff two (covers N) ..)

/-- Moduli of `m + log n` bits fit in a word, and are long enough for `pr_test_wrong` on numbers of `n ^ o(1)` bits. -/
theorem exists_modulus_length (poly : Poly fun N => 2 ^ m N) (H : ℕ → ℕ) [Small H] :
    ∃ ℓ, Param ℓ ∧ Small ℓ ∧ (Poly fun N => 2 ^ ℓ N) ∧
      ∀ᶠ N in atTop, 2 * (ℓ N + 1 + ℓ N * (2 ^ m N * H N)) ≤ 2 ^ ℓ N := by
  refine ⟨fun N => m N + logScale N, inferInstance, inferInstance,
    (poly.mul (.infer fun N => (scale N + 1) * 2)).of_le fun N => ?_, ?_⟩
  · rw [pow_add, logScale, pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 (Nat.pow_log_le_add_one ..))
  have small : Small fun N => 2 * (m N + logScale N + 1 + (m N + logScale N) * H N) := inferInstance
  filter_upwards [small.grows.le 1 one_pos] with N small
  rw [Real.rpow_one, Nat.cast_le] at small
  have long := Nat.mul_le_mul_left (2 ^ m N) (small.trans (scale_lt_two_pow N).le)
  rw [pow_add]
  linarith [Nat.le_mul_of_pos_left (m N + logScale N + 1) (Nat.two_pow_pos (m N))]

omit [Model] [Param m] [Param h] in
/-- The weights of all assignments, and the target, have `n ^ o(1)` bits. -/
theorem exists_weight_length (K K' : ℕ → ℕ) [Small K] [Small K'] : ∃ H, Small H ∧
    (∀ N (f : Terms (m N) (Numeral (h N) (K N))) x, total (values f) x ≤ 2 ^ H N) ∧
    ∀ N (t : Numeral (h N) (K' N)), value t ≤ 2 ^ H N := by
  have bits {v c e H : ℕ} (le : v ≤ c * 2 ^ e) (few : c + e ≤ H) : v ≤ 2 ^ H :=
    calc v ≤ 2 ^ c * 2 ^ e := le.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ ≤ 2 ^ H := (pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos few)
  refine ⟨fun N => m N * m N * h N * K N + h N * K' N + h N, inferInstance, fun N f x => ?_, fun N t => ?_⟩
  · exact bits (c := m N * m N * h N * K N) (e := h N) ((sum_pairs_le fun _ _ => value_le _).trans_eq (by ring))
      (by simp)
  · exact bits (c := h N * K' N) (e := h N) ((value_le t).trans_eq (by ring)) (by simp)

namespace DecidesShort
variable (short : DecidesShort good a m)
include short

omit [Param m] [Small m] in
theorem nonneg : 0 ≤ a := (short (fun _ => 0) fun _ => 0).input.nonneg

/-- **Long weights modulo a short number.** Reduce the terms, and try each target that is congruent to the given one. -/
theorem modulo [Param Q] [Grows Q ρ] :
    Computes good a fun N (p : (Terms (m N) (Numeral (h N) (K N)) × Numeral (h N) (K' N)) × Fin (Q N)) =>
      decide (AttainedMod (p.2 + 1) (values p.1.1) (value p.1.2)) := by
  have := short.nonneg
  have := local_remainder (Q := Q) (h := h) (K := K)
  have := local_remainder (Q := Q) (h := h) (K := K')
  have questions : Fast a fun N (p : (Terms (m N) (Numeral (h N) (K N)) × Numeral (h N) (K' N)) × Fin (Q N))
      (i : Fin (m N * m N + 1)) => (fun u v a b => remainder p.2 (value (p.1.1 u v a b)),
        (⟨remainder p.2 (value p.1.2) + (p.2.val + 1) * i.val,
          Nat.add_lt_add_of_lt_of_le (Fin.is_lt _) (Nat.mul_le_mul p.2.2 i.is_le)⟩ : Fin (Q N + Q N * (m N * m N)))) :=
    .of_local
  refine (((short Q fun N => Q N + Q N * (m N * m N)).each questions).step
    fun _ _ yes => decide (∃ i, yes i = true)).of_eq fun N p => decide_eq_decide.2 ?_
  simp only [decide_eq_true_eq, attainedMod_iff p.2.val.succ_pos]
  rfl

/-- **Long weights.** Answer yes if the target is attained modulo each of many random numbers. -/
theorem long [Small K] [Small K'] (large : good ≤ atTop) (poly : Poly fun N => 2 ^ m N) :
    Computes good a fun N (p : Terms (m N) (Numeral (h N) (K N)) × Numeral (h N) (K' N)) =>
      decide (Attained (values p.1) (value p.2)) := by
  have := short.nonneg
  obtain ⟨H, _, weights, target⟩ := exists_weight_length (m := m) (h := h) K K'
  obtain ⟨ℓ, _, _, ⟨_, grows⟩, enough⟩ := exists_modulus_length poly H
  have := Param.pow (m := fun _ => 2) (k := ℓ) grows.poly
  have questions : Fast a fun N (p : (Terms (m N) (Numeral (h N) (K N)) × Numeral (h N) (K' N)) ×
      (Fin (2 * ℓ N * repetitions N) → Fin (2 ^ ℓ N))) j => (p.1, p.2 j) := .of_local
  have test := ((short.modulo (Q := fun N => 2 ^ ℓ N)).each questions).step fun _ _ yes => decide (∀ j, yes j = true)
  refine test.of_random (.pow_repetitions (Real.exp_pos (-1)) (by simp)) ?_
  filter_upwards [enough.filter_mono large] with N enough ⟨f, t⟩
  simpa only [ne_eq, decide_eq_decide, decide_eq_true_eq]
    using pr_test_wrong (weights N f) (target N t) enough (repetitions N)

/-- **The maximum.** Each round of the search asks one question for each value of the next digit. -/
theorem maximum [Param K] [Small K] (large : good ≤ atTop) (poly : Poly fun N => 2 ^ m N) :
    Computes good a fun N (f : Terms (m N) (Numeral (h N) (K N))) => search f (h N) := by
  have := short.nonneg
  have questions : Fast a fun N (p : Terms (m N) (Numeral (h N) (K N)) × ℕ × Numeral (h N) (m N * m N * K N))
      (e : Fin (m N * m N * K N + 1)) =>
      (rounded (h N - 1 - p.2.1) p.1, roundDown (h N - 1 - p.2.1) (setDigit p.2.2 (h N - 1 - p.2.1) e)) := .of_local
  have round := ((short.long (K' := fun N => m N * m N * K N) large poly).each questions).step
    fun N p yes => setDigit p.2.2 (h N - 1 - p.2.1) (largest yes)
  exact .loop h (fun _ f => search f) (.of_local (by simp only [search]; locality)) round fun _ _ _ _ => rfl

end DecidesShort
end MerklePuzzles.Cuts
