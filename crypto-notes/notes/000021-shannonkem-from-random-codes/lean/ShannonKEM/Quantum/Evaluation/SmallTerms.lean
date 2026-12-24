import ShannonKEM.Quantum.Evaluation.KeySearch
/-!
# Seeds, failures and guessing

These three terms need no assumption. For each parameter set, they are small multiples of the
probability `u + v` that key search succeeds.
-/
noncomputable section
namespace ShannonKEM.KEM.QuantumLevel
set_option exponentiation.threshold 600

/-- The square of this number times that probability bounds the guessing term. The message of
ShannonKEM-5 is the shortest for its level, and there a deep attacker does better than a shallow one. -/
def guess (L : QuantumLevel) (deep : Bool) : ℝ :=
  if L.lam < 272 then 1 / 4000 else if deep then 1 / 355 else 1 / 515

theorem guess_pos (L : QuantumLevel) (deep : Bool) : 0 < L.guess deep := by
  unfold guess; split_ifs <;> norm_num

/-- The arithmetic, for classical queries of cost `T` and `Q` queries in superposition. -/
private theorem terms_le {L : QuantumLevel} (hL : L.IsSpecified) (deep : Bool) {T Q qQ u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hT : T ≤ 2 ^ L.lam * u) (hQ : Q ≤ 2 ^ (L.twoβ - 58) * (u + v))
    (hqQ : if deep then 150562 ^ 2 * qQ ≤ 2 ^ L.twoβ * v else 174 * 150562 * qQ ≤ 2 ^ L.η * v) :
    let chain := (181 / 10 * (T / hashGates) + 33 * Q) / L.params.κ + 1400 * qQ / L.params.κ ^ 2
    T / hashGates + qQ ≤ 2 ^ 263 * (u + v) ∧
      2 ^ 10 * chain / 2 ^ L.lam ≤ (u + v) / 7500 ∧ chain / 2 ^ L.params.m ≤ L.guess deep ^ 2 * (u + v) := by
  rcases hL with rfl | rfl | rfl <;> cases deep <;>
    simp only [guess, quantumLevel1, quantumLevel3, quantumLevel5, shannonKEM1, shannonKEM3,
      shannonKEM5, hashGates, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceLT, Nat.cast_ofNat,
      Bool.false_eq_true, ite_true, ite_false, lt_self_iff_false] at hT hQ hqQ ⊢ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

variable {L : QuantumLevel} {deep : Bool} {r : Resources} {u v : ℝ}

/-- The product of the query depth and the number of queries is bounded by her gates times her depth,
or by the square of her gates. -/
theorem Spends.small_terms (h : L.Spends deep r u v) (hL : L.IsSpecified) :
    r.observed.work ≤ 2 ^ 263 * (u + v) ∧
    2 ^ 10 * r.observed.chainWork L.params.κ / 2 ^ L.lam ≤ (u + v) / 7500 ∧
    r.observed.chainWork L.params.κ / 2 ^ L.params.m ≤ L.guess deep ^ 2 * (u + v) := by
  have hu := h.classical_pos
  have most := h.queries_le_mul hL
  obtain ⟨⟨plain, queries, _, hv⟩, ⟨_, steps⟩, depth, quantum⟩ := h
  refine terms_le hL deep hu.le hv (show r.asked ≤ _ by linarith) most
    (qQ := min r.queries (r.observed.depth / 194) * r.queries) ?_
  unfold Resources.gates at quantum
  split_ifs at quantum ⊢
  · linarith [mul_le_mul_of_nonneg_right (min_le_left r.queries (r.observed.depth / 194)) queries,
      mul_nonneg plain queries, sq_nonneg r.plainGates]
  · have := mul_le_mul_of_nonneg_right ((min_le_right r.queries _).trans
      (show r.observed.depth / 194 ≤ r.depth / 174 by
        simp only [Resources.observed, Resources.watched, Resources.halted]; linarith)) queries
    linarith [mul_le_mul_of_nonneg_left depth plain]

end ShannonKEM.KEM.QuantumLevel
