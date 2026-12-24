import ShannonKEM.Quantum.Evaluation.KeySearch
/-!
# The overhead of a run

Key search with success probability γ has gates times depth `4^β γ`, if it is sequential. A run of the
solver takes some multiple `E` of this, because a simulated query costs `A` gates in `layers` layers where a
real one costs `h = 150562` gates. Every bit of `E` comes off the margin.

The worst attacker is deep. She spends half of her gates on queries, which raise the solver's gates, and
half on gates in sequence, which raise its depth. So `E` is only about `A / (4 h)`.
-/
namespace ShannonKEM.KEM.QuantumLevel
set_option exponentiation.threshold 600

/-- The inequalities between numbers that make `E` an overhead. Watching adds 64 gates to a query, and the
classical cost of a run is at most 776 times the attacker's. -/
abbrev Overhead {K : Type} [Field K] [LE K] (L : QuantumLevel) (deep : Bool) (A layers E : K) : Prop :=
  (150562 ≤ A ∧ 194 ≤ layers ∧ layers ≤ 43000) ∧
  (if deep then 1001 / 1000 * (A - layers) ^ 2 ≤ 4 * E * ((A - 150498) * (150498 - layers)) ∧
      A + 64 ≤ 5 * 150562 * E
    else (A + 64) * layers * 2 ^ L.η ≤ 174 * 150562 * E * 2 ^ L.twoβ) ∧
  776 * 2 ^ (L.lam + 14) ≤ E * 2 ^ L.twoβ ∧ A ≤ 2 ^ 22 * E

theorem Overhead.cast {L : QuantumLevel} {deep : Bool} {A layers : ℕ} {E : ℚ}
    (h : L.Overhead deep (A : ℚ) layers E) : L.Overhead deep (A : ℝ) layers E := by
  simp only [Overhead, ← Rat.cast_le (K := ℝ)] at h
  push_cast at h
  exact h

private theorem deep_product {g q A layers E : ℝ} (q0 : 0 ≤ q) (qg : 150562 * q ≤ g) (hA : 150562 ≤ A)
    (thin : layers ≤ 43000)
    (peak : 1001 / 1000 * (A - layers) ^ 2 ≤ 4 * E * ((A - 150498) * (150498 - layers)))
    (floor : A + 64 ≤ 5 * 150562 * E) :
    (g + 320 + (A - 150498) * q) * max (g + 320 - (150498 - layers) * q) (2 ^ 40) ≤
      E * (g ^ 2 + 2 ^ 83) := by
  have E0 : 0 ≤ E := by linarith
  have g0 : 0 ≤ g := by linarith
  have a0 : 0 < A - 150498 := by linarith
  have b0 : 0 < 150498 - layers := by linarith
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le (le_of_mul_le_mul_right ?_ (mul_pos a0 b0)) ?_
  · have size : (g + 320) ^ 2 ≤ 1001 / 1000 * (g ^ 2 + 2 ^ 83) := by linarith [sq_nonneg (g - 320000)]
    linarith [mul_le_mul_of_nonneg_right peak (show 0 ≤ g ^ 2 + 2 ^ 83 by positivity),
      mul_le_mul_of_nonneg_right size (sq_nonneg (A - layers)),
      sq_nonneg ((150498 - layers) * (g + 320 + (A - 150498) * q) -
        (A - 150498) * (g + 320 - (150498 - layers) * q))]
  · linarith [mul_le_mul_of_nonneg_left qg a0.le, mul_le_mul_of_nonneg_right floor g0,
      mul_nonneg E0 (sq_nonneg (g - 5 * 2 ^ 39))]

variable {L : QuantumLevel} {deep : Bool} {r : Resources} {u v A layers E : ℝ}
  (h : L.Overhead deep A layers E) (hL : L.IsSpecified) (spends : L.Spends deep r u v)
include h hL spends

/-- **Gates times depth of one run.** -/
theorem Overhead.product_le : (r.observed.plainGates + A * r.queries) *
    max (min (r.observed.depth * layers / 194) (r.observed.plainGates + layers * r.queries)) (2 ^ 40) ≤
      E * (2 ^ L.twoβ * (u + v)) := by
  obtain ⟨⟨hA, thick, thin⟩, quantum, -, least⟩ := h
  obtain ⟨⟨plain, queries, _, hv⟩, ⟨_, steps⟩, depth, spent⟩ := spends
  have E0 : 0 ≤ E := by linarith
  have allowance := mul_le_mul_of_nonneg_left (show 2 ^ 83 ≤ 2 ^ L.twoβ * u by
    rcases hL with rfl | rfl | rfl <;>
      simp only [quantumLevel1, quantumLevel3, quantumLevel5] at steps ⊢ <;> linarith) E0
  have Aq : 0 ≤ A * r.queries := mul_nonneg (by linarith) queries
  simp only [Resources.observed, Resources.watched, Resources.halted]
  unfold Resources.gates at spent
  split_ifs at quantum spent
  · refine le_trans (mul_le_mul ?_ (max_le_max ((min_le_right _ _).trans ?_) le_rfl)
      (le_max_of_le_right (by positivity)) ?_) ((deep_product (g := r.plainGates + 150562 * r.queries) queries
        (by linarith) hA thin quantum.1 quantum.2).trans ?_) <;>
      linarith [mul_le_mul_of_nonneg_left spent E0]
  · have deeper := mul_le_mul_of_nonneg_left depth (show 0 ≤ layers by linarith)
    have g0 : 0 ≤ r.plainGates + 150562 * r.queries := by positivity
    generalize hd : max (min _ _) (2 ^ 40 : ℝ) = d
    have d0 : 0 ≤ d := hd ▸ le_max_of_le_right (by positivity)
    have byDepth : d ≤ r.depth * layers / 175 :=
      hd ▸ max_le ((min_le_left _ _).trans (by linarith)) (by linarith)
    have byGates : d ≤ r.plainGates + 150562 * r.queries + 2 ^ 40 := hd ▸ max_le
      ((min_le_right _ _).trans (by linarith [mul_le_mul_of_nonneg_right thin queries])) (by linarith)
    have wide : 150562 * 194 ≤ (A + 64) * layers := mul_le_mul (by linarith) thick (by norm_num) (by linarith)
    linarith [mul_nonneg (mul_nonneg (show 0 ≤ A - 150498 by linarith) plain) d0,
      mul_le_mul_of_nonneg_left byDepth (mul_nonneg (show 0 ≤ A + 64 by linarith) g0),
      mul_le_mul_of_nonneg_left depth g0,
      mul_le_mul_of_nonneg_right wide (mul_nonneg g0 (show 0 ≤ r.depth by linarith)),
      mul_le_mul_of_nonneg_left spent (show 0 ≤ (A + 64) * layers by linarith),
      mul_le_mul_of_nonneg_right quantum hv]

/-- The classical cost of a run is another 14 bits lower. -/
theorem Overhead.steps_le : r.observed.steps + 600 * r.asked + 2 ^ 15 * A * r.queries + 3 * 2 ^ 67 ≤
    E * (2 ^ L.twoβ * (u + v)) / 2 ^ 14 := by
  obtain ⟨⟨hA, -⟩, -, enough, least⟩ := h
  have pos := spends.pos
  have issuing := mul_le_mul least (spends.queries_le_mul hL) spends.nonneg.2.1 (by linarith)
  replace enough := mul_le_mul_of_nonneg_right enough pos.le
  obtain ⟨⟨-, -, _, hv⟩, ⟨_, steps⟩, -⟩ := spends
  simp only [Resources.observed, Resources.watched, Resources.halted]
  rcases hL with rfl | rfl | rfl <;>
    simp only [quantumLevel1, quantumLevel3, quantumLevel5, Nat.reduceAdd, Nat.reduceSub]
      at issuing steps enough ⊢ <;> linarith

end ShannonKEM.KEM.QuantumLevel
