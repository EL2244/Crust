import ShannonKEM.Quantum.Chain.ChainLemma
import ShannonKEM.Quantum.Chain.Sizes
/-!
# The load of all queries together
-/
set_option exponentiation.threshold 2000
noncomputable section
namespace ShannonKEM.KEM.Chain
open Reprogramming
variable {L : QuantumLevel} {n : ℕ} {In : Type} {r : Resources}
  {E : QuantumProgram (L.queries.flagged n) In Unit}

/-- The load, if every query weighs what it costs. -/
def totalLoad (r : Resources) (κ : ℕ) : ℝ := 9 / 2 * r.asked + layerFactor r κ * hashGates * r.queries

/-- The weight of a query with the right point, for each unit of its cost. -/
def unitWeight (κ : ℕ) : ℝ := 2001 / 1000 * (1 / κ) / hashGates

theorem unitWeight_nonneg (κ : ℕ) : 0 ≤ unitWeight κ := by unfold unitWeight; positivity

theorem le_unitWeight_mul (hL : L.IsSpecified) (k) :
    2001 / 1000 * (1 / L.params.κ : ℝ) ≤ unitWeight L.params.κ * L.queries.cost k :=
  (div_mul_cancel₀ _ (by norm_num [hashGates] : (hashGates : ℝ) ≠ 0)).ge.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hashGates_le_cost hL k)) (unitWeight_nonneg _))

variable (hE : E.Within r) (κ : ℕ)
include hE

theorem load_le_total (O x) :
    E.load O (layerFactor r κ) (fun k _ => L.queries.cost k) x ≤ totalLoad r κ :=
  (E.load_cost O x).trans_le (add_le_add (mul_le_mul_of_nonneg_left hE.asked (by norm_num))
    (mul_le_mul_of_nonneg_left hE.queries (mul_nonneg (layerFactor_nonneg hE κ) (Nat.cast_nonneg _))))

theorem totalLoad_nonneg : 0 ≤ totalLoad r κ := by
  have := (Nat.cast_nonneg _).trans hE.asked
  have := (Nat.cast_nonneg _).trans hE.queries
  have := layerFactor_nonneg hE κ
  unfold totalLoad
  positivity

theorem totalLoad_le_chainWork : 2 * (unitWeight κ * totalLoad r κ) ≤ r.chainWork κ := by
  have N := (Nat.cast_nonneg _).trans hE.asked
  have Q := (Nat.cast_nonneg _).trans hE.queries
  have q := (Nat.cast_nonneg _).trans (hE.queryDepth_le rfl)
  have c : (0 : ℝ) ≤ (κ : ℝ)⁻¹ := by positivity
  rw [unitWeight, totalLoad, layerFactor, Resources.chainWork, div_eq_mul_inv _ ((κ : ℝ) ^ 2),
    ← inv_pow, one_div, div_eq_mul_inv _ (κ : ℝ), show (hashGates : ℝ) = 150562 by norm_num [hashGates]]
  generalize min r.queries (r.depth / 194) = depth at *
  generalize (κ : ℝ)⁻¹ = a at *
  linarith [mul_nonneg c N, mul_nonneg c Q, mul_nonneg (sq_nonneg a) (mul_nonneg q Q)]

theorem chainWork_nonneg : 0 ≤ r.chainWork κ :=
  (mul_nonneg zero_le_two (mul_nonneg (unitWeight_nonneg κ) (totalLoad_nonneg hE κ))).trans
    (totalLoad_le_chainWork hE κ)

/-- If each query has the right point with probability at most `p`. -/
theorem load_le_chainWork (hL : L.IsSpecified) {p : ℝ} (hp : 0 ≤ p) {ω : L.queries.Weight}
    (h : ∀ k q, ω k q ≤ p * (2001 / 1000 * (1 / L.params.κ))) (O x) :
    2 * E.load O (layerFactor r L.params.κ) ω x ≤ p * r.chainWork L.params.κ := by
  have := E.load_mono O x (ω' := fun k _ => p * (unitWeight L.params.κ * L.queries.cost k))
    (layerFactor_nonneg hE L.params.κ) fun k q =>
    (h k q).trans (mul_le_mul_of_nonneg_left (le_unitWeight_mul hL k) hp)
  rw [E.load_const_mul, E.load_const_mul] at this
  linarith [mul_le_mul_of_nonneg_left (totalLoad_le_chainWork hE L.params.κ) hp,
    mul_le_mul_of_nonneg_left (load_le_total hE L.params.κ O x)
      (mul_nonneg hp (unitWeight_nonneg L.params.κ))]

end ShannonKEM.KEM.Chain
