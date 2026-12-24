import CliqueToHypergraph.Tensor.WorstCase
import Shared.Complexity.Circuit.Numbers

/-!
# How a circuit reads and writes real numbers

Numerals represent their numbers, the success of a circuit is a measurable event, and a circuit of size `W` is free to
use fewer than `W` digits, as it is in Definition 1.2.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset MeasureTheory

variable {P n w W : ℕ}

/-- A number that is in range is written with an error of less than one unit in the last place. -/
theorem Numeral.abs_value_of_sub_lt {t : ℝ} (range : |t| < 2 ^ W) : |(Numeral.of W t).value - t| < 1 / 2 ^ W := by
  have unit : (0 : ℝ) < 2 ^ W := by positivity
  have nonneg : 0 ≤ |t| * 2 ^ W := by positivity
  have fits : ⌊|t| * 2 ^ W⌋₊ < 2 ^ (2 * W) := (Nat.floor_lt nonneg).2 <| by
    push_cast; rw [two_mul, pow_add]; exact mul_lt_mul_of_pos_right range unit
  have digits : (∑ j, if (Numeral.of W t).2 j then 2 ^ j.val / 2 ^ W else 0 : ℝ) = ⌊|t| * 2 ^ W⌋₊ / 2 ^ W := by
    conv_rhs => rw [← num_bin fits, num, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [Numeral.of, bin, binDigit]
    split_ifs with digit <;> simp [digit, show ZMod.val (1 : F2) = 1 from rfl]
  have below := (div_le_iff₀ unit).2 (Nat.floor_le nonneg)
  have above := (lt_div_iff₀ unit).2 (Nat.lt_floor_add_one (|t| * 2 ^ W))
  rw [add_div] at above
  rw [Numeral.value, digits]
  simp only [Numeral.of, decide_eq_true_eq]
  split_ifs with sign
  · have := abs_of_neg sign; exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have := abs_of_nonneg (not_lt.1 sign); exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The event in the definition of `PcaSolvable` is measurable. -/
theorem measurableSet_overlaps (strength : ℝ) (solve : Tensor P n (Numeral W) → Fin n → Numeral W) :
    MeasurableSet {(x, noise) : (Fin n → ℝ) × Tensor P n ℝ |
      Overlaps x fun v => (solve (fun I => .of W (spiked strength x noise I)) v).value} :=
  (Pca.measurable_finds (Pca.measurable_answer solve) strength).setOf

/-- Dropping digits, and padding with zeros, take no gates. -/
theorem Numeral.exists_crop_pad (fewer : w ≤ W) : ∃ (crop : Numeral W → Numeral w) (pad : Numeral w → Numeral W),
    IsProj crop ∧ IsProj pad ∧ (∀ t, crop (.of W t) = .of w t) ∧ ∀ b, (pad b).value = b.value := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le fewer
  let place : Fin (2 * w) ↪ Fin (2 * (w + d)) :=
    ⟨fun j => ⟨j + d, by omega⟩, fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))⟩
  have position (j) : (place j).val = j + d := rfl
  refine ⟨fun b => (b.1, fun j => b.2 (place j)), fun b => (b.1, Function.extend place b.2 fun _ => false), by fun_prop,
    IsProj.id.fst.prodMk (.extend place IsProj.id.snd (.const _)), fun t => Prod.ext rfl (funext fun j => ?_),
    fun b => congrArg ((if b.1 then -1 else 1 : ℝ) * ·) ?_⟩
  · simp only [Numeral.of, position]
    rw [← Nat.testBit_div_two_pow, ← Nat.floor_div_natCast]
    congr 2
    push_cast
    field_simp
    ring
  · have zero (k) (hk : k ∉ univ.map place) : Function.extend place b.2 (fun _ => false) k = false :=
      Function.extend_apply' _ _ _ (by simpa using hk)
    rw [← sum_subset (subset_univ (univ.map place)) fun k _ hk => by simp [zero k hk], sum_map]
    simp only [place.injective.extend_apply, position, pow_add, mul_div_mul_right _ _ (pow_ne_zero d (two_ne_zero' ℝ))]

/-- A solver of size `W` may read and write any number `w ≤ W` of digits. -/
theorem pcaSolvable_of_fewer_digits {strength p : ℝ} (fewer : w ≤ W)
    {solve : Tensor P n (Numeral w) → Fin n → Numeral w} (small : HasCirc solve W)
    (solves : p ≤ ((uniformSphere (Fin n)).prod (stdGaussian (Fin P → Fin n))).real
      {(x, noise) | Overlaps x fun v => (solve (fun I => .of w (spiked strength x noise I)) v).value}) :
    PcaSolvable P n strength W p := by
  obtain ⟨crop, pad, free, free', reads, writes⟩ := Numeral.exists_crop_pad fewer
  refine ⟨fun T v => pad (solve (fun I => crop (T I)) v), ?_, by simpa only [reads, writes] using solves⟩
  exact (IsProj.pi fun v => free'.comp (IsProj.apply (δ := fun _ : Fin n => Numeral w) v)).comp_circ
    (small.comp_proj (IsProj.pi fun I => free.comp (IsProj.apply (δ := fun _ => Numeral W) I)))

/-- Larger circuits solve at least as much. -/
theorem PcaSolvable.mono_size {strength p : ℝ} (h : PcaSolvable P n strength w p) (le : w ≤ W) :
    PcaSolvable P n strength W p :=
  let ⟨_, small, solves⟩ := h
  pcaSolvable_of_fewer_digits le (small.mono le) solves

end CliqueToHypergraph
