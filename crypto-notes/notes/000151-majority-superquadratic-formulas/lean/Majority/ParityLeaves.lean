import Majority.ParityLeaves.Waves
import Majority.Background.Restrictions
import Shared.LinearAlgebra.Estimates

/-!
# Majority is still quadratic with parity leaves (Section 8.1)

A formula with m parity leaves has an approximation of spectral norm 2^O(√m), by the polynomial of small weight
(`SpectralNorm`). If a function of 2r variables jumps at the middle, then every approximation of it has spectral norm
2^Ω(r) (`Waves`). So m = Ω(r²). A jump at any other layer is a jump at the middle of a smaller cube.

The one departure from the paper is that the slow waves are filtered out in a finite cyclic group, which needs no
integrals (`Bernstein`). The constant c₂ comes out as 10⁻⁴⁴.
-/

namespace Majority
open Complexity Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {f : BoolFn ι} {k r : ℕ}

namespace ParityLeaves

theorem exists_ones_eq (h : k ≤ Fintype.card ι) : ∃ x : ι → Bool, ones x = k :=
  let ⟨x, hx⟩ := card_pos.1 ((Nat.choose_pos h).trans_eq (card_layer k).symm)
  ⟨x, (mem_filter.1 hx).2⟩

theorem one_le_Lxor {x y : ι → Bool} (h : f x ≠ f y) : 1 ≤ Lxor f := by
  obtain ⟨F, rfl, size⟩ := exists_smallest_parityFormula f
  refine size ▸ Nat.pos_of_ne_zero fun empty => h ?_
  obtain ⟨b, constant⟩ := F.exists_const_of_size_eq_zero empty
  simp only [evalParities, constant]

/-- Substituting variables and constants for the variables does not add parity leaves. -/
theorem Lxor_subfunction_le [Fintype κ] [DecidableEq κ] (f : BoolFn ι) {σ : (κ → Bool) → ι → Bool}
    (h : ∀ S, ∃ T b, ∀ y, parity S (σ y) = (parity T y == b)) : (Lxor fun y => f (σ y) : ℝ) ≤ Lxor f := by
  obtain ⟨F, rfl, size⟩ := exists_smallest_parityFormula f
  refine (isMeasure_Lxor.eval_le F (g := fun S y => parity S (σ y)) (k := 1) fun S => ?_).trans_eq (by rw [size, one_mul])
  obtain ⟨T, b, h⟩ := h S
  simp only [h]
  exact (isMeasure_Lxor.beq _ b).trans_le (by exact_mod_cast Lxor_parity T)

/-- The point that is `y` on the variables `Y`, 1 on the rest of `X`, and 0 elsewhere. -/
def embed (X Y : Finset ι) (y : Y → Bool) : ι → Bool := fun i => if h : i ∈ Y then y ⟨i, h⟩ else i ∈ X

omit [Fintype ι] in
theorem card_filter_embed {X Y : Finset ι} (disjoint : Disjoint X Y) (y : Y → Bool) (S : Finset ι) :
    #{i ∈ S | embed X Y y i} = #(S ∩ X) + #{j ∈ ({j : Y | j.1 ∈ S} : Finset Y) | y j} := by
  have outside := disjoint_left.1 disjoint
  rw [← card_image_of_injective (filter (y · = true) _) Subtype.val_injective, ← card_union_of_disjoint]
  · refine congrArg card (Finset.ext fun i => ?_)
    by_cases h : i ∈ Y <;> simp [embed, h] <;> grind
  · exact disjoint_left.2 fun i hi hj => (mem_image.1 hj).elim fun j e => outside (mem_inter.1 hi).2 (e.2 ▸ j.2)

end ParityLeaves

open ParityLeaves

/-- **Corollary 8.3,** for a jump at the middle. -/
theorem JumpsAt.sq_le_Lxor (jump : JumpsAt f r) (card : Fintype.card ι = 2 * r) : (r : ℝ) ^ 2 ≤ 10 ^ 44 * Lxor f := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨φ, close, upper⟩ := exists_small_spectralNorm f
  have lower := one_le_spectralNorm_of_jump card hr jump close
  have logs : 0 ≤ Real.log (24 * (2 * r + 1)) + 55 * √(Lxor f) * Real.log 2 + r * Real.log (1 - 1 / 10 ^ 10) := by
    have θ : (0 : ℝ) < (1 - 1 / 10 ^ 10) ^ r := pow_pos (by norm_num) r
    rw [← Real.log_rpow two_pos, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) θ.ne']
    exact Real.log_nonneg (lower.trans (mul_le_mul_of_nonneg_right (by gcongr) θ.le))
  have nonconstant : 1 ≤ √(Lxor f) := by
    obtain ⟨x, hx⟩ := exists_ones_eq (ι := ι) (k := r - 1) (by omega)
    obtain ⟨y, hy⟩ := exists_ones_eq (ι := ι) (k := r + 1) (by omega)
    exact Real.one_le_sqrt.2 (by exact_mod_cast one_le_Lxor (jump x y (by omega) hy))
  have linear : (r : ℝ) ≤ 10 ^ 22 * √(Lxor f) := by
    have pos : (0 : ℝ) ≤ 24 * (2 * r + 1) := by positivity
    linarith [Real.log_le_sqrt pos, Real.sq_sqrt pos, sq_nonneg (√(24 * (2 * r + 1)) - 10 ^ 12),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos two_pos) (Real.sqrt_nonneg (Lxor f)),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (x := 1 - 1 / 10 ^ 10) (by norm_num)) r.cast_nonneg]
  linarith [pow_le_pow_left₀ r.cast_nonneg linear 2, Real.sq_sqrt (Lxor f).cast_nonneg]

/-- The variables that a restriction sets to `b`. -/
def fixedTo (b : Bool) (ρ : Restriction ι) : Finset ι := {i | ρ i = some b}

/-- If a restriction leaves `r` layers on each side of the jump, then we can fix more variables until the jump is at the
middle of a cube of dimension 2r. -/
theorem JumpsAt.sq_le_Lxor_restrict (jump : JumpsAt f k) {ρ : Restriction ι} (below : #(fixedTo true ρ) + r ≤ k)
    (above : #(fixedTo false ρ) + r + k ≤ Fintype.card ι) : (r : ℝ) ^ 2 ≤ 10 ^ 44 * Lxor (f ↾ ρ) := by
  have all : #(free ρ) + #(fixedTo true ρ) + #(fixedTo false ρ) = Fintype.card ι := by
    simp only [free, fixedTo, card_filter, ← sum_add_distrib]
    rw [← card_univ, card_eq_sum_ones]
    exact sum_congr rfl fun i _ => by rcases h : ρ i with _ | _ | _ <;> simp
  obtain ⟨Y, hY, cardY⟩ := exists_subset_card_eq (s := free ρ) (n := 2 * r) (by omega)
  obtain ⟨X, hX, cardX⟩ := exists_subset_card_eq (s := free ρ \ Y) (n := k - r - #(fixedTo true ρ))
    (by rw [card_sdiff_of_subset hY]; omega)
  simp only [subset_iff, mem_sdiff, mem_free] at hX hY
  have fixed (i : ι) : i ∈ fixedTo true ρ ↔ ρ i = some true := by simp [fixedTo]
  have disjoint : Disjoint (X ∪ fixedTo true ρ) Y := disjoint_left.2 fun i => by rw [mem_union, fixed]; grind
  have consistent (y : Y → Bool) : ρ.fill (embed (X ∪ fixedTo true ρ) Y y) = embed (X ∪ fixedTo true ρ) Y y := by
    funext i
    rcases h : ρ i with _ | b
    · simp [Restriction.fill, h]
    · simp [Restriction.fill, embed, fixed, h, show i ∉ Y by grind, show i ∉ X by grind]
  have count (y : Y → Bool) : ones (embed (X ∪ fixedTo true ρ) Y y) + r = k + ones y := by
    rw [ones_eq_card, card_filter_embed disjoint, univ_inter,
      card_union_of_disjoint (disjoint_left.2 fun i => by rw [fixed]; grind),
      filter_true_of_mem (s := univ) fun _ _ => mem_univ _, ← ones_eq_card]
    omega
  have middle : JumpsAt (fun y : Y → Bool => (f ↾ ρ) (embed (X ∪ fixedTo true ρ) Y y)) r := fun x y hx hy => by
    simp only [Majority.restrict, consistent]
    exact jump _ _ (by have := count x; omega) (by have := count y; omega)
  refine (middle.sq_le_Lxor (by simpa using cardY)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine Lxor_subfunction_le _ fun S =>
    ⟨({j : Y | j.1 ∈ S} : Finset Y), decide (#(S ∩ (X ∪ fixedTo true ρ)) % 2 = 0), fun y => ?_⟩
  rw [parity_eq_decide, parity_eq_decide, card_filter_embed disjoint]
  grind

/-- **Corollary 8.3.** -/
theorem quadratic_with_parity_leaves : QuadraticWithParityLeaves := by
  refine ⟨1 / 10 ^ 44, by norm_num, fun n k f _ _ jump => ?_⟩
  have h : ((min k (n - k) : ℕ) : ℝ) ^ 2 ≤ 10 ^ 44 * Lxor f :=
    jump.sq_le_Lxor_restrict (ρ := fun _ => none) (by simp [fixedTo]) (by simp [fixedTo]; omega)
  dsimp only
  linarith

end Majority
