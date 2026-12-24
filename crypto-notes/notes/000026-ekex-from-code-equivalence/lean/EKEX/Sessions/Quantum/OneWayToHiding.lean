import EKEX.Sessions.Quantum.OneQuery
import Shared.Quantum.Circuits.Phases

/-! # One-way to hiding, by weak measurements

Two oracles differ only on `S`. Eve's probability of accepting is an amplitude of the circuit that runs her, applies a sign,
and runs her backwards. If every query is measured fully for `S`, this amplitude is the same for both oracles. Now halve the
strength of the measurement again and again. Each halving moves the amplitude by at most a multiple of the probability of a
detection, and not of its square root, because the circuit reads the same in both directions. -/

noncomputable section
namespace EKEX.Watching
open Function Matrix Shared.Quantum
variable {R : Type} [Fintype R] [DecidableEq R]

/-- The damping at level `i`. Level 0 is a full measurement. -/
def level (i : ℕ) : ℝ := 1 - 1 / 2 ^ i

/-- What a detection at level `i` counts in the bound. -/
def levelWeight (i : ℕ) : ℝ := 354 / 1000 / (1 + level i)

theorem level_nonneg (i : ℕ) : 0 ≤ level i := sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
theorem level_le_one (i : ℕ) : level i ≤ 1 := sub_le_self _ (by positivity)
theorem levelWeight_nonneg (i : ℕ) : 0 ≤ levelWeight i := div_nonneg (by norm_num) (by linarith [level_nonneg i])
theorem levelWeight_le (i : ℕ) : levelWeight i ≤ 354 / 1000 := div_le_self (by norm_num) (by linarith [level_nonneg i])

theorem levelWeight_mul (i : ℕ) : levelWeight i * (1 + level i) = 354 / 1000 :=
  div_mul_cancel₀ _ (by linarith [level_nonneg i] : 0 < 1 + level i).ne'

/-- Run `U`, change the sign if the qubit `out` is 1, and run `U` backwards. -/
def rewound (U : Hash → (Block → ℝ) → Op (R → Bool)) (out : R) (H : Hash) (d : Block → ℝ) : Op (R → Bool) :=
  (U H d)ᴴ * ((diagonal fun z : R → Bool => if z out then -1 else 1) * U H d)

theorem conjTranspose_rewound (U : Hash → (Block → ℝ) → Op (R → Bool)) (out : R) (H : Hash) (d : Block → ℝ) :
    (rewound U out H d)ᴴ = rewound U out H d := by
  have real : star (fun z : R → Bool => if z out then (-1 : ℂ) else 1) = fun z => if z out then -1 else 1 :=
    funext fun z => by by_cases h : z out <;> simp [h]
  simp only [rewound, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, real, Matrix.mul_assoc]

theorem braket_rewound (U : Hash → (Block → ℝ) → Op (R → Bool)) (out : R) (H : Hash) (d : Block → ℝ) (φ : Ket (R → Bool)) :
    braket φ (rewound U out H d *ᵥ φ) = (normSq (U H d *ᵥ φ) - 2 * outcomeProb (U H d *ᵥ φ) (fun z => z out) : ℝ) := by
  rw [rewound, ← mulVec_mulVec, ← braket_mulVec_left, ← mulVec_mulVec]
  generalize U H d *ᵥ φ = ψ
  rw [outcomeProb_eq_normSq]
  push_cast
  simp only [← braket_self, braket_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mulVec_diagonal, proj_mulVec]
  split_ifs <;> ring

namespace Program
variable {G : GateSet} {a q g : ℕ} {U : Hash → (Block → ℝ) → Op (R → Bool)} (h : Program G a U q g) (H : Hash)
  (S : Block → Prop) {r r' : ℝ}
include h

theorem rewind (out : R) : Program G a (rewound U out) (q + q) (g + 3 + g) := by
  have sign : Implementable G.gates (diagonal fun z : R → Bool => if z out then -1 else 1) 3 a 3 :=
    (implementable_sign (universal G) out).mono le_rfl (Nat.zero_le a) le_rfl
  exact (h.andThen (.gates sign)).andThen h.backwards

theorem detection_nonneg (r0 : 0 ≤ r) (r1 : r ≤ 1) (ψ : Ket (R → Bool)) : 0 ≤ detection (U H (damping S r)) ψ := by
  induction h generalizing ψ with
  | gates h => exact (detection_unitary (h.isUnitary (invertible G).unitary) ψ).ge
  | query w => rw [detection_query]; exact mul_nonneg (sub_nonneg.2 (pow_le_one₀ r0 r1)) (sq_nonneg _)
  | andThen _ _ before after => rw [detection_mul]; exact add_nonneg (before _) (after _)

theorem punctured {H' : Hash} (agree : ∀ p, ¬S p → H' p = H p) : U H' (damping S 0) = U H (damping S 0) := by
  induction h with
  | gates h => rfl
  | query w => exact query_punctured w H S agree
  | andThen _ _ before after => exact congrArg₂ (· * ·) after before

/-- A change of strength moves an amplitude by the detections forwards from the one state and backwards from the other. -/
theorem change_le {u v : ℝ}
    (means : ∀ y z : ℝ, 0 ≤ y → 0 ≤ z → |r - r'| * (z * y) ≤ u * ((1 - r ^ 2) * y ^ 2) + v * ((1 - r' ^ 2) * z ^ 2))
    (ψ φ : Ket (R → Bool)) :
    ‖braket φ (U H (damping S r) *ᵥ ψ) - braket φ (U H (damping S r') *ᵥ ψ)‖ ≤
      u * detection (U H (damping S r)) ψ + v * detection (U H (damping S r'))ᴴ φ := by
  induction h generalizing ψ φ with
  | gates h =>
    have unitary := h.isUnitary (invertible G).unitary
    simp [detection_unitary unitary, detection_unitary unitary.conjTranspose]
  | query w =>
    rw [conjTranspose_dampedQuery, detection_query, detection_query]
    exact (query_change w H S r ψ φ r').trans (means _ _ (norm₂_nonneg _) (norm₂_nonneg _))
  | @andThen U V _ _ _ _ _ _ before after =>
    have before := before ψ ((V H (damping S r'))ᴴ *ᵥ φ)
    have after := after (U H (damping S r) *ᵥ ψ) φ
    rw [← braket_mulVec_right, ← braket_mulVec_right] at before
    simp only [conjTranspose_mul, detection_mul, ← mulVec_mulVec]
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add after before)).trans_eq (by ring)

/-- A very weak measurement hardly moves an amplitude at all. -/
theorem faint (r0 : 0 ≤ r) (r1 : r ≤ 1) {ψ φ : Ket (R → Bool)} (hψ : normSq ψ ≤ 1) (hφ : normSq φ ≤ 1) :
    ‖braket φ (U H (damping S r) *ᵥ ψ) - braket φ (U H 1 *ᵥ ψ)‖ ≤ q * (1 - r) := by
  induction h generalizing ψ φ with
  | gates h => simp
  | query w =>
    have part (χ : Ket (R → Bool)) : ‖asking w S χ‖₂ ^ 2 ≤ normSq χ := by
      rw [norm₂_sq, ← normSq_asking_add w S χ]
      exact le_add_of_nonneg_right (normSq_nonneg _)
    have := query_change w H S r ψ φ 1
    rw [damping_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 r1)] at this
    rw [Nat.cast_one, one_mul]
    exact this.trans (mul_le_of_le_one_right (sub_nonneg.2 r1)
      (by linarith [part ψ, part φ, sq_nonneg (‖asking w S φ‖₂ - ‖asking w S ψ‖₂)]))
  | @andThen U V _ _ _ _ hU hV before after =>
    have before := before (φ := (V H 1)ᴴ *ᵥ φ) hψ (((hV.isUnitary H).conjTranspose.normSq_mulVec φ).trans_le hφ)
    have after := after (ψ := U H (damping S r) *ᵥ ψ) ((sub_nonneg.1 (hU.detection_nonneg H S r0 r1 ψ)).trans hψ) hφ
    rw [← braket_mulVec_right, ← braket_mulVec_right] at before
    simp only [← mulVec_mulVec, Nat.cast_add]
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add after before)).trans_eq (by ring)

/-- From a full measurement to none, for a circuit that is its own inverse. -/
theorem ladder (symmetric : ∀ d, (U H d)ᴴ = U H d) {φ : Ket (R → Bool)} (state : IsState φ) (k : ℕ) :
    ‖braket φ (U H (damping S 0) *ᵥ φ) - braket φ (U H 1 *ᵥ φ)‖ ≤
      2 * ∑ i ∈ Finset.range (k + 1), levelWeight i * detection (U H (damping S (level i))) φ + q / 2 ^ k := by
  have nonneg (i : ℕ) := mul_nonneg (levelWeight_nonneg i) (h.detection_nonneg H S (level_nonneg i) (level_le_one i) φ)
  have weighted (i : ℕ) (y : ℝ) : levelWeight i * ((1 - level i ^ 2) * y) = 354 / 1000 * (1 / 2 ^ i) * y := by
    rw [← levelWeight_mul i, level]
    ring
  have climb (k : ℕ) : ‖braket φ (U H (damping S 0) *ᵥ φ) - braket φ (U H (damping S (level k)) *ᵥ φ)‖ ≤
      2 * ∑ i ∈ Finset.range k, levelWeight i * detection (U H (damping S (level i))) φ +
        levelWeight k * detection (U H (damping S (level k))) φ := by
    induction k with
    | zero => simpa [level] using nonneg 0
    | succ k ih =>
      have step := h.change_le H S (r := level k) (r' := level (k + 1)) (u := levelWeight k) (v := levelWeight (k + 1))
        (fun y z _ _ => by
          have ε : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
          have half : (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by rw [pow_succ, div_div]
          rw [weighted, weighted, level, level, half]
          generalize (1 : ℝ) / 2 ^ k = e at ε
          rw [abs_of_nonpos (by linarith only [ε])]
          linarith only [mul_nonneg ε (sq_nonneg (z - 250 / 177 * y)), mul_nonneg ε (sq_nonneg y)]) φ φ
      rw [symmetric] at step
      rw [Finset.sum_range_succ]
      exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ih step)).trans_eq (by ring)
  have last := h.faint H S (level_nonneg k) (level_le_one k) state.normSq_eq.le state.normSq_eq.le
  have small : q * (1 - level k) = q / 2 ^ k := by rw [level]; ring
  rw [Finset.sum_range_succ]
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (climb k) last)).trans
    (by linarith only [nonneg k, small])

/-- **One-way to hiding with a logarithmic loss.** -/
theorem one_way_to_hiding (out : R) {H' : Hash} (agree : ∀ p, ¬S p → H' p = H p) {φ : Ket (R → Bool)} (state : IsState φ)
    (k : ℕ) : |outcomeProb (U H 1 *ᵥ φ) (fun z => z out) - outcomeProb (U H' 1 *ᵥ φ) (fun z => z out)| ≤
      ∑ i ∈ Finset.range (k + 1), levelWeight i * (detection (rewound U out H (damping S (level i))) φ +
        detection (rewound U out H' (damping S (level i))) φ) + 2 * q / 2 ^ k := by
  have one := (h.rewind out).ladder H S (conjTranspose_rewound U out H) state k
  have other := (h.rewind out).ladder H' S (conjTranspose_rewound U out H') state k
  rw [(h.rewind out).punctured H S agree, norm_sub_rev] at other
  have both := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add other one)
  rw [braket_rewound, braket_rewound, (h.isUnitary H).normSq_mulVec, (h.isUnitary H').normSq_mulVec, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_le, Nat.cast_add, ← two_mul (q : ℝ)] at both
  simp only [mul_add, Finset.sum_add_distrib]
  exact abs_le.2 ⟨by linarith only [both.1], by linarith only [both.2]⟩

end Program
end EKEX.Watching
