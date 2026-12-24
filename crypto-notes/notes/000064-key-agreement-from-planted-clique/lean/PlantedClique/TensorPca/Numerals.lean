import CliqueToHypergraph.Tensor.Digits
import PlantedClique.Definitions.Tensors
import Shared.Probability.Measure.Measurable

/-!
# Reading and writing real numbers

The circuits of the tensor PCA assumption read and write numbers in two's complement. This file connects them with the
easy real functions of the companion note 000188 (`EasyReal`). These are linear combinations, with any real coefficients, of a
few bits that have small circuits. They can be added, multiplied and compared exactly.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Finset

variable {X : Type} [Bits X] {s S W : ℕ} {y : ℝ}

/-- Each digit is the difference between two roundings of `x`, so the sum of the digits telescopes. -/
private theorem binary_expansion (x : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (if ⌊x / 2 ^ i⌋ % 2 = 1 then (2 : ℝ) ^ i else 0) = ⌊x⌋ - 2 ^ N * ⌊x / 2 ^ N⌋ := by
  let rounded (i : ℕ) : ℤ := 2 ^ i * ⌊x / 2 ^ i⌋
  have digit (i : ℕ) : rounded i - rounded (i + 1) = if ⌊x / 2 ^ i⌋ % 2 = 1 then 2 ^ i else 0 := by
    have half : ⌊x / 2 ^ (i + 1)⌋ = ⌊x / 2 ^ i⌋ / 2 := by
      simpa [pow_succ, div_div] using Int.floor_div_natCast (x / 2 ^ i) 2
    rw [← mul_boole, show (if ⌊x / 2 ^ i⌋ % 2 = 1 then 1 else 0) = ⌊x / 2 ^ i⌋ - 2 * ⌊x / 2 ^ (i + 1)⌋ by omega]
    ring
  have total := sum_range_sub' rounded N
  simp only [digit] at total
  simpa [rounded] using congr(($total : ℝ))

theorem value_eq (w : Numeral S) :
    value w = (∑ i, if w.2 i then (2 : ℝ) ^ i.val else 0) / 2 ^ S - if w.1 then 2 ^ S else 0 := by
  simp only [value, sum_div, ite_div, zero_div]

/-- A number in range is read to `S` places, rounding down. -/
theorem value_digits (h : |y| < 2 ^ S) : value (digits S y) = ⌊y * 2 ^ S⌋ / 2 ^ S := by
  have pos : (0 : ℝ) < 2 ^ S := by positivity
  have top : ⌊y * 2 ^ S / 2 ^ (2 * S)⌋ = if y < 0 then -1 else 0 := by
    obtain ⟨low, high⟩ := abs_lt.1 h
    rw [two_mul, pow_add, mul_div_mul_right _ _ pos.ne', Int.floor_eq_iff, le_div_iff₀ pos, div_lt_iff₀ pos]
    split_ifs <;> push_cast <;> constructor <;> linarith
  simp only [value_eq, digits, decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range fun i => if ⌊y * 2 ^ S / 2 ^ i⌋ % 2 = 1 then (2 : ℝ) ^ i else 0, binary_expansion, top,
    two_mul, pow_add]
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- So the error is at most one unit in the last place. -/
theorem abs_value_digits_sub_le (h : |y| < 2 ^ S) : |value (digits S y) - y| ≤ 1 / 2 ^ S := by
  have pos : (0 : ℝ) < 2 ^ S := by positivity
  rw [value_digits h, div_sub' pos.ne', abs_div, abs_of_pos pos]
  gcongr
  exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one (y * 2 ^ S)], by linarith [Int.floor_le (y * 2 ^ S)]⟩

/-- And an integer in range is read exactly. -/
theorem value_digits_intCast {n : ℤ} (range : |n| < 2 ^ S) : value (digits S n) = n := by
  rw [value_digits (by exact_mod_cast range), div_eq_iff (by positivity)]
  exact_mod_cast Int.floor_intCast (R := ℝ) (n * 2 ^ S)

@[fun_prop] theorem measurable_digits {α : Type} [MeasurableSpace α] (S : ℕ) {y : α → ℝ} (hy : Measurable y) :
    Measurable fun a => digits S (y a) :=
  .prodMk (by fun_prop) <| Measurable.of_eval fun _ =>
    .fun_comp (g := fun z : ℤ => decide (z % 2 = 1)) .of_discrete (by fun_prop)

/-- A circuit computes a measurable function, since it reads only finitely many digits. -/
theorem HasRealCirc.measurable {In Out : Type} [Fintype In] [Finite Out] {f : (In → ℝ) → Out → ℝ}
    (h : HasRealCirc f S) : Measurable f := by
  obtain ⟨A, -, computes⟩ := h
  rw [funext₂ computes]
  exact .fun_comp (g := fun w k => value (A w k)) .of_discrete (by fun_prop)

/-- A circuit can compute with a number that it has read. -/
theorem easyReal_value {w : X → Numeral W} (h : LocalCirc w s) :
    EasyReal (2 * W * (s + 1) + (s + 1)) fun x => value (w x) := by
  simpa only [Fintype.card_fin, value] using (EasyReal.sum univ fun i =>
    .indicator (.bit (localCirc_apply (IsProj.id.snd.comp_local h) i)) (2 ^ i.val / 2 ^ W)).sub
      (.indicator (.bit (IsProj.id.fst.comp_local h)) (2 ^ W))

/-- A circuit can write down the digits of an easy number. -/
theorem localCirc_digits (W : ℕ) {f : X → ℝ} (h : EasyReal s f) :
    LocalCirc (fun x => digits W (f x)) (17 * (s + 1 + 2) ^ 4 + (s + 1) * (34 * (s + 3) ^ 4 + 3)) :=
  localCirc_pair (h.lt (.const 0)).localCirc <| .pi fun i =>
    (((h.const_mul (2 ^ W)).congr fun _ => mul_comm _ _).div_const (2 ^ i.val)).odd_floor.localCirc

/-- Appending zeros to an integer takes no gates, and multiplies it by a power of two. -/
private theorem exists_shift {t d N : ℕ} (h : N = d + t) : ∃ shift : (Fin t → Bool) → Fin N → Bool, IsProj shift ∧
    ∀ w, (∑ i, if shift w i then (2 : ℝ) ^ i.val else 0) = 2 ^ d * ∑ i, if w i then (2 : ℝ) ^ i.val else 0 := by
  subst h
  exact ⟨Fin.append fun _ => false, (IsProj.const _).append .id, fun w => by simp [Fin.sum_univ_add, mul_sum, pow_add]⟩

/-- A circuit may read and write fewer digits than its size allows. Its output is then scaled by a constant. -/
theorem hasRealCirc_of_fewer_digits {In Out : Type} [Finite In] [Finite Out] {V : ℕ}
    {A : (In → Numeral V) → Out → Numeral W} (circ : HasCirc A S) (hV : V ≤ S) (hW : W ≤ S) :
    HasRealCirc (fun y k => 2 ^ (S - W) * value (A (fun i => digits V (y i)) k)) S := by
  obtain ⟨shift, free, shifted⟩ := exists_shift (N := 2 * S) (d := 2 * (S - W)) (t := 2 * W) (by omega)
  let read (w : Numeral S) : Numeral V := (w.1, fun i => w.2 ⟨i + (S - V), by omega⟩)
  have reads (y : ℝ) : read (digits S y) = digits V y := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hV
    simp only [read, digits, Nat.add_sub_cancel_left, pow_add, ← mul_assoc,
      mul_div_mul_right _ _ (pow_ne_zero d (two_ne_zero (α := ℝ)))]
  have write : IsProj fun (w : Out → Numeral W) k => (((w k).1, shift (w k).2) : Numeral S) :=
    .pi fun k => .prodMk (by fun_prop) (free.comp (by fun_prop))
  refine ⟨_, write.comp_circ (circ.comp_proj (f := fun (w : In → Numeral S) i => read (w i)) (by fun_prop)),
    fun y k => ?_⟩
  simp only [reads, value_eq, shifted]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hW
  rw [Nat.add_sub_cancel_left, two_mul d, pow_add, pow_add]
  split_ifs <;> field_simp
  ring

end PlantedClique
