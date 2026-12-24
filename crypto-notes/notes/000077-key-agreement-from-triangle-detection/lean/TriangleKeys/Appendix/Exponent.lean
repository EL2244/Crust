import TriangleKeys.Definitions.Bilinear
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.MatrixMultiplication

/-!
# The exponent of a rectangular product

The paper's `Π(G)` is the matrix product with the sides `⌈G ^ a⌉`, `⌈G ^ b⌉` and `⌈G ^ c⌉`. Here `G = 2 ^ g`. All that is
used about `ω(a, b, c)` follows from two facts. The rank of `Π(G)` is at least `G ^ ω` for every `G`, because an algorithm
for one size can be applied recursively. And if `w > ω`, then the rank is at most `G ^ w` for all large `G`.
-/

noncomputable section
namespace TriangleKeys
open Filter Real Shared

variable {a b c a' b' c' g g' w w' x y : ℝ}

namespace Appendix

/-- A side of length `2 ^ x`, rounded up. -/
def side (x : ℝ) : ℕ := ⌈(2 : ℝ) ^ x⌉₊

theorem le_side (x : ℝ) : (2 : ℝ) ^ x ≤ side x := Nat.le_ceil _

theorem side_le {n : ℕ} : side x ≤ n ↔ (2 : ℝ) ^ x ≤ n := Nat.ceil_le

theorem side_mono (le : x ≤ y) : side x ≤ side y := Nat.ceil_mono (rpow_le_rpow_of_exponent_le one_le_two le)

theorem side_add_le (x y : ℝ) : side (x + y) ≤ side x * side y := by
  rw [side_le, rpow_add two_pos, Nat.cast_mul]
  exact mul_le_mul (le_side x) (le_side y) (by positivity) (Nat.cast_nonneg _)

theorem side_mul_le (x : ℝ) (k : ℕ) : side (x * k) ≤ side x ^ k := by
  rw [side_le, rpow_mul_natCast zero_le_two, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (le_side x) k

/-- The rank of `Π(2 ^ g)`. -/
def shapeRank (a b c g : ℝ) : ℕ := matMulRank (ZMod 2) (side (a * g)) (side (b * g)) (side (c * g))

theorem shapeRank_mono (first : a * g ≤ a' * g') (second : b * g ≤ b' * g') (third : c * g ≤ c' * g') :
    (shapeRank a b c g : ℝ) ≤ shapeRank a' b' c' g' :=
  Nat.cast_le.2 (matMulRank_mono _ (side_mono first) (side_mono second) (side_mono third))

/-- The rank is at least the number of entries of the first matrix. -/
theorem entries_le_shapeRank : (2 : ℝ) ^ ((a + b) * g) ≤ shapeRank a b c g := by
  rw [← side_le, add_mul]
  exact (side_add_le ..).trans (mul_le_matMulRank _ _ _ (Nat.ceil_pos.2 (by positivity)))

theorem one_le_shapeRank : (1 : ℝ) ≤ shapeRank a b c g :=
  Nat.one_le_cast.2 (Nat.cast_pos.1 ((rpow_pos_of_pos two_pos _).trans_le entries_le_shapeRank))

/-- The set of which `ω(a, b, c)` is the infimum. -/
def admissible (a b c : ℝ) : Set ℝ := {w | ∃ C : ℝ, ∀ n : ℕ, 0 < n → shapeRank a b c (logb 2 n) ≤ C * (n : ℝ) ^ w}

theorem bilinearExponent_eq_sInf : bilinearExponent a b c = sInf (admissible a b c) := by
  refine congrArg sInf (Set.ext fun w => exists_congr fun C => forall₂_congr fun n pos => ?_)
  simp only [shapeRank, side, two_rpow_mul_logb (Nat.cast_pos.2 pos)]

variable (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
include ha hb hc

/-- Recursion on an algorithm for one size. -/
theorem logb_shapeRank_mem (pos : 0 < g) : logb 2 (shapeRank a b c g) / g ∈ admissible a b c := by
  have one : (1 : ℝ) ≤ shapeRank a b c g := one_le_shapeRank
  refine ⟨shapeRank a b c g, fun n size => ?_⟩
  let levels := ⌈logb 2 n / g⌉₊
  have enough : logb 2 n ≤ g * levels := (div_le_iff₀' pos).1 (Nat.le_ceil _)
  have sides {a : ℝ} (ha : 0 ≤ a) : side (a * logb 2 n) ≤ side (a * g) ^ levels :=
    (side_mono ((mul_le_mul_of_nonneg_left enough ha).trans (mul_assoc ..).ge)).trans (side_mul_le ..)
  calc (shapeRank a b c (logb 2 n) : ℝ) ≤ (shapeRank a b c g : ℝ) ^ (levels : ℝ) := by
        rw [rpow_natCast, ← Nat.cast_pow, Nat.cast_le]
        exact (matMulRank_mono _ (sides ha) (sides hb) (sides hc)).trans (matMulRank_pow_le ..)
    _ ≤ (shapeRank a b c g : ℝ) ^ (logb 2 n / g + 1) :=
        rpow_le_rpow_of_exponent_le one (Nat.ceil_lt_add_one (by positivity)).le
    _ = shapeRank a b c g * (n : ℝ) ^ (logb 2 (shapeRank a b c g) / g) := by
        rw [rpow_add_one (one_pos.trans_le one).ne', mul_comm, div_eq_mul_inv, div_eq_mul_inv, rpow_mul (Nat.cast_nonneg _),
          rpow_mul (Nat.cast_nonneg _), rpow_logb_comm (one_pos.trans_le one) (Nat.cast_pos.2 size)]

/-- A larger exponent absorbs the constant. -/
theorem eventually_shapeRank_le_of_mem (mem : w ∈ admissible a b c) (lt : w < w') :
    ∀ᶠ g in atTop, shapeRank a b c g ≤ (2 : ℝ) ^ (w' * g) := by
  obtain ⟨C, bound⟩ := mem
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((logb 2 C + |w|) / (w' - w))] with g nonneg large
  rw [div_le_iff₀ (sub_pos.2 lt)] at large
  have up := Nat.le_ceil g
  have rounding : w * (⌈g⌉₊ - g) ≤ |w| * 1 :=
    mul_le_mul (le_abs_self w) (by linarith [Nat.ceil_lt_add_one nonneg]) (sub_nonneg.2 up) (abs_nonneg w)
  specialize bound (2 ^ ⌈g⌉₊) (Nat.two_pow_pos _)
  rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow, ← rpow_natCast_mul zero_le_two] at bound
  calc (shapeRank a b c g : ℝ) ≤ shapeRank a b c ⌈g⌉₊ := by apply shapeRank_mono <;> gcongr
    _ ≤ (2 : ℝ) ^ logb 2 C * 2 ^ (⌈g⌉₊ * w) :=
        bound.trans (mul_le_mul_of_nonneg_right (le_rpow_logb one_lt_two C) (by positivity))
    _ ≤ 2 ^ (w' * g) := by
        rw [← rpow_add two_pos]
        exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)

theorem add_le_of_mem (w : ℝ) (mem : w ∈ admissible a b c) : a + b ≤ w := by
  refine le_of_forall_gt_imp_ge_of_dense fun w' lt => ?_
  obtain ⟨g, le, pos⟩ := ((eventually_shapeRank_le_of_mem ha hb hc mem lt).and (eventually_gt_atTop 0)).exists
  exact le_of_mul_le_mul_right ((rpow_le_rpow_left_iff one_lt_two).1 (entries_le_shapeRank.trans le)) pos

theorem _root_.TriangleKeys.add_le_bilinearExponent : a + b ≤ bilinearExponent a b c := by
  rw [bilinearExponent_eq_sInf]
  exact le_csInf ⟨_, logb_shapeRank_mem ha hb hc one_pos⟩ (add_le_of_mem ha hb hc)

theorem _root_.TriangleKeys.bilinearExponent_nonneg : 0 ≤ bilinearExponent a b c :=
  (add_nonneg ha hb).trans (add_le_bilinearExponent ha hb hc)

/-- The rank of `Π(G)` is at least `G ^ ω`. -/
theorem rpow_le_shapeRank (g : ℝ) : (2 : ℝ) ^ (bilinearExponent a b c * g) ≤ shapeRank a b c g := by
  rw [← le_logb_iff_rpow_le one_lt_two (one_pos.trans_le one_le_shapeRank)]
  rcases le_or_gt g 0 with nonpos | pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (bilinearExponent_nonneg ha hb hc) nonpos).trans (logb_two_natCast_nonneg _)
  rw [← le_div_iff₀ pos, bilinearExponent_eq_sInf]
  exact csInf_le ⟨_, add_le_of_mem ha hb hc⟩ (logb_shapeRank_mem ha hb hc pos)

/-- For `w > ω`, the rank of `Π(G)` is at most `G ^ w` for all large `G`. -/
theorem eventually_shapeRank_le (lt : bilinearExponent a b c < w) :
    ∀ᶠ g in atTop, shapeRank a b c g ≤ (2 : ℝ) ^ (w * g) := by
  rw [bilinearExponent_eq_sInf] at lt
  obtain ⟨_, mem, lt⟩ := exists_lt_of_csInf_lt ⟨_, logb_shapeRank_mem ha hb hc one_pos⟩ lt
  exact eventually_shapeRank_le_of_mem ha hb hc mem lt

end Appendix

/-! ## The facts of Section 7 -/

open Appendix

/-- `ω(1, 1, 1)` is the usual exponent of matrix multiplication. -/
theorem bilinearExponent_one : bilinearExponent 1 1 1 = matMulExponent (ZMod 2) := by
  refine congrArg sInf (Set.ext fun w => exists_congr fun C => forall₂_congr fun n _ => ?_)
  have whole : ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ = n := by simp
  exact iff_of_eq (congrArg (fun s => (matMulRank (ZMod 2) s s s : ℝ) ≤ C * (n : ℝ) ^ w) whole)

theorem bilinearExponent_rotate (a b c : ℝ) : bilinearExponent b c a = bilinearExponent a b c := by
  have same (g : ℝ) : shapeRank b c a g = shapeRank a b c g := matMulRank_rotate ..
  simp only [bilinearExponent_eq_sInf, admissible, same]

theorem bilinearExponent_swap (a b c : ℝ) : bilinearExponent c b a = bilinearExponent a b c := by
  have same (g : ℝ) : shapeRank c b a g = shapeRank a b c g := matMulRank_transpose ..
  simp only [bilinearExponent_eq_sInf, admissible, same]

/-- The exponent is nondecreasing and homogeneous. -/
theorem bilinearExponent_le_mul {t : ℝ} (pos : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (first : a ≤ t * a')
    (second : b ≤ t * b') (third : c ≤ t * c') : bilinearExponent a b c ≤ t * bilinearExponent a' b' c' := by
  have nonneg {a a' : ℝ} (ha : 0 ≤ a) (le : a ≤ t * a') : 0 ≤ a' := nonneg_of_mul_nonneg_right (ha.trans le) pos
  rw [← div_le_iff₀' pos]
  refine le_of_forall_gt_imp_ge_of_dense fun w lt => ?_
  obtain ⟨g, upper, large⟩ := ((eventually_shapeRank_le (nonneg ha first) (nonneg hb second) (nonneg hc third) lt).and
    (eventually_gt_atTop 0)).exists
  have sides {a a' : ℝ} (le : a ≤ t * a') : a * (g / t) ≤ a' * g :=
    (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq (by field_simp)
  have ranks := (rpow_le_shapeRank ha hb hc (g / t)).trans
    ((shapeRank_mono (sides first) (sides second) (sides third)).trans upper)
  exact le_of_mul_le_mul_right (le_of_eq_of_le (by ring) ((rpow_le_rpow_left_iff one_lt_two).1 ranks)) large

theorem bilinearExponent_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (first : a ≤ a') (second : b ≤ b') (third : c ≤ c') :
    bilinearExponent a b c ≤ bilinearExponent a' b' c' :=
  (bilinearExponent_le_mul one_pos ha hb hc (by rwa [one_mul]) (by rwa [one_mul]) (by rwa [one_mul])).trans_eq (one_mul _)

/-- Every exponent above `ω(a, b, c)` is reached by one finite identity, whose sides and rank are powers of two. -/
theorem exists_identity (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (lt : bilinearExponent a b c < w) :
    ∃ g α β γ ρ : ℕ, 0 < g ∧ a * g ≤ α ∧ b * g ≤ β ∧ c * g ≤ γ ∧ ρ ≤ w * g ∧
      matMulRank (ZMod 2) (2 ^ α) (2 ^ β) (2 ^ γ) ≤ 2 ^ ρ := by
  have nonneg : 0 ≤ w := (bilinearExponent_nonneg ha hb hc).trans lt.le
  obtain ⟨w', above, below⟩ := exists_between lt
  obtain ⟨g, ⟨rank, large⟩, pos⟩ := ((tendsto_natCast_atTop_atTop.eventually
    ((eventually_shapeRank_le ha hb hc above).and (eventually_ge_atTop (4 / (w - w'))))).and (eventually_gt_atTop 0)).exists
  rw [div_le_iff₀ (sub_pos.2 below)] at large
  refine ⟨g, ⌈a * g⌉₊, ⌈b * g⌉₊, ⌈c * g⌉₊, ⌊w * g⌋₊, pos, Nat.le_ceil _, Nat.le_ceil _, Nat.le_ceil _,
    Nat.floor_le (by positivity), ?_⟩
  -- Rounding at most doubles each side, which multiplies the rank by at most 8.
  have doubled {a : ℝ} (ha : 0 ≤ a) : 2 ^ ⌈a * g⌉₊ ≤ side (a * g) * 2 := by
    have le := rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one (mul_nonneg ha g.cast_nonneg)).le
    rw [rpow_natCast, rpow_add_one two_ne_zero] at le
    exact_mod_cast le.trans (mul_le_mul_of_nonneg_right (le_side _) zero_le_two)
  have room : shapeRank a b c g * (2 * 2 * 2) ≤ 2 ^ ⌊w * g⌋₊ := by
    have le : (2 : ℝ) ^ (w' * g + 1 + 1 + 1) ≤ 2 ^ (⌊w * g⌋₊ : ℝ) :=
      rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.lt_floor_add_one (w * g)])
    simp only [rpow_natCast, rpow_add_one two_ne_zero] at le
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    linarith
  exact (matMulRank_mono _ (doubled ha) (doubled hb) (doubled hc)).trans
    ((matMulRank_mul_le ..).trans ((Nat.mul_le_mul_left _ (matMulRank_le _ 2 2 2)).trans room))

end TriangleKeys
