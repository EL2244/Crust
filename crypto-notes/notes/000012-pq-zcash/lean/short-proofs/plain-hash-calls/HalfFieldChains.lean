import FrobeniusHalving
/-! Two small identities in characteristic 2: elements of a subfield of index 2 have trace 0 (used in FieldGenerator); a product form for the weight of the first message's pads. -/
open Finset
namespace HashRowRounds
variable {F : Type} [Field F] [CharP F 2]
theorem trace_half {N : ℕ} {u : F} (hu : u ^ 2 ^ N = u) : tr (2 * N) u = 0 := by
  rw [tr, two_mul, sum_range_add]
  simp only [pow_add, pow_mul, hu, CharTwo.add_self_eq_zero]

/-- the weight of the 126 skip pads (positions 128..253) in the verifier's product form; s = σ_6(z) -/
theorem pad_weight (r : ℕ → F) (z s : F) :
    ∑ i ∈ range 64, z ^ i * eqw r 8 (128 + i) + (s + 1) * ∑ i ∈ range 62, z ^ i * eqw r 8 (192 + i) =
      (1 + r 0 * (1 + z)) * r 7 * ((∏ e ∈ range 5, (1 + r (e + 1) * (1 + z ^ 2 ^ (e + 1)))) * (1 + r 6 * s) +
        (∏ e ∈ range 5, r (e + 1)) * z ^ 62 * (r 6 * s + r 6)) := by
  have b1 : ∀ i < 64, (∀ e < 6, (128 + i).testBit e = i.testBit e ∧ (192 + i).testBit e = i.testBit e) ∧
      (128 + i).testBit 6 = false ∧ (128 + i).testBit 7 = true ∧ (192 + i).testBit 6 = true ∧ (192 + i).testBit 7 = true := by
    decide +kernel
  have h : ∀ i < 64, eqw r 8 (128 + i) = eqw r 6 i * (1 + r 6) * r 7 ∧ eqw r 8 (192 + i) = eqw r 6 i * r 6 * r 7 := by
    intro i hi
    obtain ⟨a, b, c, d, e⟩ := b1 i hi
    have l1 : eqw r 6 (128 + i) = eqw r 6 i := prod_congr rfl fun e he => by rw [(a e (mem_range.mp he)).1]
    have l2 : eqw r 6 (192 + i) = eqw r 6 i := prod_congr rfl fun e he => by rw [(a e (mem_range.mp he)).2]
    constructor <;> rw [eqw, prod_range_succ, prod_range_succ, ← eqw] <;> simp only [l1, l2, b, c, d, e] <;> simp
  have e := eqw_sum r z 6
  have t62 : ∀ e < 5, (62 : ℕ).testBit (e + 1) = true ∧ (63 : ℕ).testBit (e + 1) = true := by decide
  have e62 : eqw r 6 62 = (∏ e ∈ range 5, r (e + 1)) * (1 + r 0) := by
    rw [eqw, prod_range_succ', prod_congr rfl fun e he => by rw [(t62 e (mem_range.mp he)).1, if_pos rfl]]; simp
  have e63 : eqw r 6 63 = (∏ e ∈ range 5, r (e + 1)) * r 0 := by
    rw [eqw, prod_range_succ', prod_congr rfl fun e he => by rw [(t62 e (mem_range.mp he)).2, if_pos rfl]]; simp
  have s1 : ∑ i ∈ range 64, z ^ i * eqw r 8 (128 + i) = (∑ i ∈ range 64, eqw r 6 i * z ^ i) * ((1 + r 6) * r 7) := by
    rw [sum_mul]; exact sum_congr rfl fun i hi => by rw [(h i (mem_range.mp hi)).1]; ring
  have s2 : ∑ i ∈ range 62, z ^ i * eqw r 8 (192 + i) = (∑ i ∈ range 62, eqw r 6 i * z ^ i) * (r 6 * r 7) := by
    rw [sum_mul]; exact sum_congr rfl fun i hi => by rw [(h i (by have := mem_range.mp hi; omega)).2]; ring
  rw [show 2 ^ 6 = 62 + 1 + 1 from rfl, prod_range_succ'] at e
  rw [s1, s2, show (64 : ℕ) = 62 + 1 + 1 from rfl, e]
  rw [sum_range_succ, sum_range_succ, e62, e63] at e
  generalize ∑ i ∈ range 62, eqw r 6 i * z ^ i = u at *
  generalize ∏ e ∈ range 5, r (e + 1) = b at *
  generalize ∏ e ∈ range 5, (1 + r (e + 1) * (1 + z ^ 2 ^ (e + 1))) = a at *
  linear_combination (s + 1) * r 6 * r 7 * e + r 6 * r 7 * (1 + r 0 * (1 + z)) * (a - (s + 1) * b * z ^ 62) *
    (CharTwo.two_eq_zero : (2 : F) = 0)
end HashRowRounds
