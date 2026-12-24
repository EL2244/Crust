import Vrf.Lattice.Proof.Gaps.Attempt
/-! # The price of SHAKE128 on an ideal permutation, at category 1

Theorem 1 of note 000012 (`sponge_indifferentiable`, not imported) bounds the distance of a sponge from a random oracle by `distance`, at a
cost `s ≥ 2^10`. This file is only the arithmetic: what the calls of the model cost, and what the formula then gives. -/
noncomputable section
namespace Vrf.Lattice.Witness
open Common (Bytes)

/-- The bound of that theorem, at SHAKE128's capacity of 256 bits in a state of 1,600. -/
def distance (s : ℝ) : ℝ := 12 * √s ^ 3 / √(2 ^ 256) + 9 * √s ^ 3 / √(2 ^ 1600)
/-- A call that runs through k blocks of 168 bytes costs 2k − 1. The padding adds at least a byte, and the first block that is read
comes with the last that is absorbed. -/
def cost (input : Bytes) (read : ℕ) : ℕ := 2 * (input.length / 168 + 1 + (read + 167) / 168 - 1) - 1
/-- The four kinds of call of H, for an input of 32 bytes and a claim of 34: b, the coins and the challenge of an attempt, the output. -/
def Calls : Prop := ∀ (pk : Bytes) (x : Input), pk.length = cat1.offset 7 → x.1.length = 32 →
  cost (hashIn cat1 pk x 0 []) (cat1.logQ / 8 * (256 * cat1.n6)) = 6591 ∧
  (∀ (seed rnd : Seed) a, cost (hashIn cat1 pk x 3 (List.ofFn seed ++ List.ofFn rnd ++ toLE 2 a)) (cat1.coin * (cat1.draws + cat1.T)) = 11165) ∧
  (∀ (y : State cat1) K K7 b claim, claim.length = 34 → cost (hashIn cat1 pk x 1 (y.message K K7 b claim)) (cat1.T / 8) = 13365) ∧
  ∀ w, cost (hashIn cat1 pk x 2 (digits cat1 w)) 32 = 3849
/-- A proof and its output, at `t` attempts. -/
def proofCost (t : ℝ) : ℝ := 6591 + t * (11165 + 13365) + 3849
/-- The distance is about 2^-28 at 2^64 calls and void from 2^83. At three attempts a proof costs about 2^16, and 2^64 proofs, with 2^64
further calls, give just over 2^-4. At six attempts they give over 1/6. -/
def Distances : Prop := (1 / 2 ^ 29 < distance (2 ^ 64) ∧ distance (2 ^ 64) < 1 / 2 ^ 28) ∧
  (distance (2 ^ 82) < 1 ∧ ∀ s, 2 ^ 83 ≤ s → 1 < distance s) ∧ (2 ^ 16 < proofCost 3 ∧ proofCost 3 < 1.3 * 2 ^ 16) ∧
  (1 / 16 < distance (2 ^ 64 * proofCost 3) ∧ distance (2 ^ 64 * (proofCost 3 + 1)) < 1 / 14) ∧
  1 / 6 < distance (2 ^ 64 * proofCost 6) ∧ distance (2 ^ 64 * (proofCost 6 + 1)) < 1 / 5
def SpongeClaim : Prop := Calls ∧ Distances

theorem calls : Calls := fun pk x hk hx => by
  have e : cat1.offset 7 = 323328 := by decide +kernel
  have l (tag data) : (hashIn cat1 pk x tag data).length = 323380 + data.length := by
    simp only [hashIn, xofIn, List.length_append, List.length_cons, List.length_nil, toLE_length, hk, hx, e]; omega
  refine ⟨?_, fun _ _ _ => ?_, fun y K K7 b claim h => ?_, fun w => ?_⟩ <;> rw [cost, l]
  · rfl
  · simp only [List.length_append, List.length_ofFn, toLE_length]; rfl
  · rw [Gaps.message_length, h]; rfl
  · simp only [digits, top, pack, toLE_length, List.length_ofFn]; rfl
theorem distance_eq (s : ℝ) : distance s = (12 / 2 ^ 128 + 9 / 2 ^ 800) * √s ^ 3 := by
  rw [distance, show (2 ^ 256 : ℝ) = (2 ^ 128) ^ 2 by rw [← pow_mul], show (2 ^ 1600 : ℝ) = (2 ^ 800) ^ 2 by rw [← pow_mul],
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]; ring
theorem distance_gt {s r ε : ℝ} (r0 : 0 ≤ r) (h : r ^ 2 ≤ s) (e : ε < 12 / 2 ^ 128 * r ^ 3) : ε < distance s := by
  have : r ≤ √s := Real.le_sqrt_of_sq_le h
  rw [distance_eq]; refine e.trans_le ?_; gcongr; exact le_add_of_nonneg_right (by positivity)
theorem distance_lt {s r ε : ℝ} (r0 : 0 ≤ r) (h : s ≤ r ^ 2) (e : 12.01 / 2 ^ 128 * r ^ 3 < ε) : distance s < ε := by
  have : √s ≤ r := Real.sqrt_le_iff.2 ⟨r0, h⟩
  have u : (9 / 2 ^ 800 : ℝ) ≤ 0.01 / 2 ^ 128 := by
    rw [show (2 ^ 800 : ℝ) = 2 ^ 128 * 2 ^ 128 * 2 ^ 544 by rw [← pow_add, ← pow_add], div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ 544 := one_le_pow₀ one_le_two
    generalize (2 : ℝ) ^ 544 = c at *; nlinarith
  rw [distance_eq]; refine lt_of_le_of_lt ?_ e; gcongr; linarith [show (12.01 / 2 ^ 128 : ℝ) = 12 / 2 ^ 128 + 0.01 / 2 ^ 128 by norm_num]
theorem spongeClaim : SpongeClaim := by
  refine ⟨calls, ⟨distance_gt (r := 2 ^ 32) ?_ ?_ ?_, distance_lt (r := 2 ^ 32) ?_ ?_ ?_⟩, ⟨distance_lt (r := 2 ^ 41) ?_ ?_ ?_,
    fun s h => distance_gt (r := 1.414 * 2 ^ 41) ?_ (le_trans ?_ h) ?_⟩, ⟨?_, ?_⟩, ⟨distance_gt (r := 289 * 2 ^ 32) ?_ ?_ ?_,
    distance_lt (r := 290 * 2 ^ 32) ?_ ?_ ?_⟩, distance_gt (r := 397 * 2 ^ 32) ?_ ?_ ?_, distance_lt (r := 398 * 2 ^ 32) ?_ ?_ ?_⟩ <;>
  norm_num [proofCost]
end Vrf.Lattice.Witness
