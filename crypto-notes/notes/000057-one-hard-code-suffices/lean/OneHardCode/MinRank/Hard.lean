import OneHardCode.Hinting.Assembly
import OneHardCode.MinRank.Parameters
import PlainMinRank.Statements.Primitives
import Shared.LinearAlgebra.GrowthTactic

/-!
# Step 1: MinRank is hard

The paper on plain MinRank shows that uniform instances are hard if three primitives exist: pads on single matrices, hinting
circuits, and a generator that a small branching program computes. The code gives all three. This is the paper's Theorem 9.2. We
keep the conclusion for support learning, of which MinRank is a special case.
-/

noncomputable section
namespace OneHardCode
open Complexity Cryptography Fintype Filter Hinting
open PlainMinRank (Circuits)

namespace Hinting

theorem inv_le_beyondPolynomial {e : ℝ} {N n : ℕ} (h : (N : ℝ) ^ (1 + e) ≤ n) : 1 / 2 ^ n ≤ beyondPolynomial e N := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)

theorem beyondPolynomial_le_inv {e : ℝ} {N n : ℕ} (h : n ≤ (N : ℝ) ^ (1 + e)) : beyondPolynomial e N ≤ 1 / 2 ^ n := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)

/-- A loss of `i` bits. -/
theorem lose_bits {i j k : ℕ} (h : i + k ≤ j) : (2 : ℝ) ^ i * (1 / 2 ^ j) ≤ 1 / 2 ^ k := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two h

/-- The conclusion has `E` bits of security, a little more than any multiple of `N`. -/
theorem exists_security {e e₀ : ℝ} (pos : 0 < e) (below : e < e₀) (tiny : e < 1 / 20) (c : ℕ) {B : ℕ} (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∃ E : ℕ, (N : ℝ) ^ (1 + e) ≤ E ∧ 5 * (E : ℝ) ≤ (N : ℝ) ^ (1 + e₀) ∧
      6 * (E : ℝ) ≤ (N : ℝ) ^ (21 / 20 : ℝ) ∧ (c + 1) * N + 3 ≤ E ∧ 2 * E ≤ 2 ^ (N / B) := by
  refine Eventually.mono ?_ fun (N : ℕ) h => ⟨⌈(N : ℝ) ^ (1 + e)⌉₊, Nat.le_ceil _, h⟩
  growth

/-- The hinting circuits are built with the parameter `q`, where `q ^ 39` is about `N`. So their `q ^ 43` bits of security are
plenty, and their `q ^ 36` index bits are few. -/
theorem exists_root (q₀ ξ : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ q : ℕ, q₀ ≤ q ∧ q ≤ N ∧ N ≤ q ^ 40 ∧ (N : ℝ) ^ (21 / 20 : ℝ) ≤ (q : ℝ) ^ 43 ∧
    (q ^ 36 + 1 + 1) * (Nat.log 2 N ^ ξ) ^ 66 * (Nat.log 2 N ^ ξ) ^ 64 ≤ N := by
  refine Eventually.mono ?_ fun (N : ℕ) h => ⟨⌈(N : ℝ) ^ (1 / 39 : ℝ)⌉₊, h⟩
  growth

theorem eventually_pow_le (a : ℕ) : ∀ᶠ N : ℕ in atTop, N ^ a ≤ 2 ^ Nat.log 2 N ^ 2 := by
  filter_upwards [show ∀ᶠ N : ℕ in atTop, (Nat.log 2 N + 1) * (a + 1) ≤ Nat.log 2 N ^ 2 by growth] with N h
  calc N ^ a ≤ (2 ^ (Nat.log 2 N + 1)) ^ a := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two N).le a
    _ ≤ _ := (pow_mul ..).symm.trans_le (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ a.le_succ).trans h))

end Hinting

/-- **Step 1.** The hypothesis `uniformize` is the theorem on plain MinRank that the paper quotes as Theorem 8.9. -/
theorem minRankIsHard {C : ℕ} (uniformize : PlainMinRank.GeneratorReplacesPlantedSystems) (family : MaskFamily C)
    (pads : MatrixPads) : MinRankIsHard := by
  obtain ⟨ξ, e₀, pos, pads⟩ := pads
  obtain ⟨a, tree⟩ := exists_stretches family
  obtain ⟨q₀, built⟩ := eventually_atTop.1 ((tree.and (exists_hintingCircuits family)).and (eventually_gt_atTop 0))
  obtain ⟨e, he, below, tiny⟩ : ∃ e : ℝ, 0 < e ∧ e < e₀ ∧ e < 1 / 20 :=
    (exists_between (lt_min pos (by norm_num))).imp fun _ h => ⟨h.1, lt_min_iff.1 h.2⟩
  refine ⟨e, he, fun A => ?_⟩
  obtain ⟨B, C₀, hB, uniform⟩ := uniformize .classical 65 A 1 (by decide) one_pos
  have top : Tendsto (fun N : ℕ => 2 ^ N) atTop atTop := by growth
  have constants : ∀ᶠ N : ℕ in atTop, B + 2 ^ 38 * 65 ^ 4 ≤ Nat.log 2 N := by growth
  filter_upwards [exists_security he below tiny (2 * C₀ + 3 * A) hB, exists_root q₀ (ξ + 2), eventually_pow_le a, constants,
    top.eventually uniform, pads ((ξ + 2) * 74)]
    with N ⟨E, enough, affordable, modest, linear, rare⟩ ⟨q, hq, root, hN, plenty, polylog⟩ cost constants uniform pads
  obtain ⟨⟨⟨w, b, R, tree, -⟩, hints⟩, positive⟩ := built q hq
  -- The primitives have `4E` bits of security, of which the attacker's size and the reduction use up less than `3E`.
  have exp {i j : ℕ} (le : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos le
  have inv {i j : ℕ} (le : i ≤ j) : (1 : ℝ) / 2 ^ j ≤ 1 / 2 ^ i := one_div_pow_le_one_div_pow_of_le one_le_two le
  have log {i : ℕ} (le : i ≤ ξ + 2) : Nat.log 2 N ^ i ≤ Nat.log 2 N ^ (ξ + 2) := Nat.pow_le_pow_right (by omega) le
  have large : B + 2 ^ 38 * 65 ^ 4 ≤ Nat.log 2 N ^ (ξ + 2) := constants.trans (Nat.le_self_pow (by omega) _)
  have code : 6 * E ≤ q ^ 43 := by exact_mod_cast modest.trans plenty
  have longer : q ^ 43 ≤ q ^ 44 := Nat.pow_le_pow_right positive (by decide)
  replace linear : 2 * (N * C₀) + 3 * (A * N) + N + 3 ≤ E := le_of_eq_of_le (by ring) linear
  have error : (((2 ^ N) ^ C₀ * 2 ^ (2 * E + 2) : ℕ) + 1) * (1 / 2 ^ (4 * E)) ≤ (1 : ℝ) / 2 ^ (N * C₀ + E) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (lose_bits (i := N * C₀ + (2 * E + 2) + 1) (by omega))
    rw [← pow_mul, ← pow_add]
    exact_mod_cast Nat.succ_le_of_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  -- The three primitives.
  obtain ⟨dmin, smallest⟩ := exists_smallest large polylog
  have padsAndHints := smallest.hasPadsAndHints (Nat.le_of_add_left_le large) (Nat.succ_pos _)
    (fun l g gain hg hl => ⟨_, exp (Nat.mul_le_mul_right g (log (Nat.le_add_right ξ 2))),
      Hides.mono (pads l g (by rwa [pow_mul]) hg hl) (beyondPolynomial_le_inv (n := 5 * E) (by exact_mod_cast affordable))⟩)
    (by simpa only [pow_one] using lose_bits (i := 1) (j := 5 * E) (k := 4 * E) (by omega))
    (fun k pos short => ⟨_, inv (by omega), hints k pos (short.trans (exp hN))⟩) error
  have generator := tree.hasProgramGenerator (((Nat.pow_le_pow_left root a).trans cost).trans (exp (log (Nat.le_add_left 2 ξ))))
    (by omega) smallest.pos smallest.tree
    (le_trans (mul_le_mul_of_nonneg_left (by rw [← mul_assoc, ← pow_succ']; exact lose_bits (by omega)) (by positivity)) error)
  -- They make uniform instances hard.
  rw [Nat.log_pow one_lt_two] at uniform
  have hard := uniform _ _ _ _ _ _ _ (by positivity) (inv (by omega)) (by omega) (by omega) smallest.program padsAndHints generator
  intro m b K r v _ _ _ _ _ hm hb hK hv rank half words matrices
  exact Pseudorandom.mono (supportLearning_of_allShapes hard (by push_cast; rw [← pow_mul]; exact lose_bits le_rfl) (by omega)
    m b K r v hm hb hK hv rank half words matrices) (inv_le_beyondPolynomial enough)

end OneHardCode
