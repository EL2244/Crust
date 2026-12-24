import ShiftConjugacy.Arithmetic.Minima
import ShiftConjugacy.Arithmetic.Nilpotent
/-!
# Reduced frames

The Jordan–Zassenhaus theorem with a bound: a lattice over a semisimple order has a frame in which the order acts by
small matrices.

In a frame of successive minima the matrices are block triangular, with a new block at each large gap between the
lengths. The diagonal blocks are small. Averaging with a Casimir element removes the other blocks.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
open scoped Nat
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] {n n' : ℕ} {G : NormedLattice ι} {s : Weights ι}
  {α β : I → Matrix ι ι ℚ} {f : Frame ι}

/-- ∑ α_i ⊗ β_i is a Casimir element for the algebra that the α_i generate, which is therefore semisimple. As in
Maschke's theorem, it turns any linear map into one that respects the action. -/
structure IsCasimir (α β : I → Matrix ι ι ℚ) : Prop where
  sum_eq : ∑ i, α i * β i = 1
  slide : ∀ k (F : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ), ∑ i, F (α k * α i) * β i = (∑ i, F (α i) * β i) * α k

/-- In the frame `f`, the normed lattice is nearly a weighted one, and the operators are small. -/
structure Reduced (n : ℕ) (α : I → Matrix ι ι ℚ) (G : NormedLattice ι) (f : Frame ι) : Prop where
  near : ∃ s, Near n (weighted s) G f
  small : ∀ i, Small n (f.val * α i * f⁻¹.val)

omit [Fintype I] in
theorem Reduced.mono (h : Reduced n α G f) (le : n ≤ n') : Reduced n' α G f :=
  ⟨h.near.imp fun _ h => h.mono le, fun i => (h.small i).mono le⟩

section
variable (r : ι → ι → Prop) [DecidableRel r]

/-- The diagonal blocks of a matrix that is supported in the transitive relation `r`. -/
def diagonalBlocks : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ where
  toFun X := of fun j k => if r k j then X j k else 0
  map_add' X Y := by ext j k; by_cases h : r k j <;> simp [h]
  map_smul' c X := by ext j k; by_cases h : r k j <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
theorem diagonalBlocks_apply (X : Matrix ι ι ℚ) (j k : ι) : diagonalBlocks r X j k = if r k j then X j k else 0 := rfl

omit [DecidableEq ι] in
theorem diagonalBlocks_mul (trans : ∀ i j k, r i j → r j k → r i k) {X Y : Matrix ι ι ℚ} (hX : ∀ j k, X j k ≠ 0 → r j k)
    (hY : ∀ j k, Y j k ≠ 0 → r j k) : diagonalBlocks r (X * Y) = diagonalBlocks r X * diagonalBlocks r Y := by
  ext j k
  have term (l) : diagonalBlocks r X j l * diagonalBlocks r Y l k = if r k j then X j l * Y l k else 0 := by
    by_cases x : X j l = 0
    · simp [diagonalBlocks_apply, x]
    by_cases y : Y l k = 0
    · simp [diagonalBlocks_apply, y]
    have : r k j ↔ r l j ∧ r k l :=
      ⟨fun h => ⟨trans _ _ _ (hY l k y) h, trans _ _ _ h (hX j l x)⟩, fun h => trans _ _ _ h.2 h.1⟩
    by_cases h : r l j <;> simp [diagonalBlocks_apply, this, h]
  rw [Matrix.mul_apply, sum_congr rfl fun l _ => term l, diagonalBlocks_apply]
  split_ifs <;> simp [Matrix.mul_apply]

end

/-! ## On a weighted lattice -/

/-- Keep only the entries between basis vectors whose lengths are within a factor `K`. For a bounded map, the other
entries lead from a long vector to a much shorter one. -/
noncomputable def sameScale (s : Weights ι) (K : ℕ) : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ :=
  diagonalBlocks fun j k => s k ≤ K * s j

/-- The factor `K` sorts the lengths into scales, and a map bounded by `n` cannot go up from one to the next. -/
structure SeparatesScales (s : Weights ι) (n K : ℕ) : Prop where
  large : n ! * n < K
  trans : ∀ i j k, s i ≤ K * s j → s j ≤ K * s k → s i ≤ K * s k

section
variable {K d : ℕ} {X Y T : Matrix ι ι ℚ}

theorem Bounded.sameScale (h : Bounded n (weighted s) (weighted s) X) :
    Bounded n (weighted s) (weighted s) (sameScale s K X) :=
  h.erase fun _ _ => ite_eq_or_eq ..

/-- Within one scale, the entries of a bounded map are small. -/
theorem Bounded.small_sameScale (h : Bounded n (weighted s) (weighted s) X) (hd : Fintype.card ι ≤ d) :
    Small (d * (n * K) + n !) (Arithmetic.sameScale s K X) := by
  refine small_of_entries hd n.factorial_pos (fun j k => ?_) h.sameScale.entry_mem
  rw [Arithmetic.sameScale, diagonalBlocks_apply]
  split_ifs with same
  · exact h.abs_le_of_weight_le same
  · rw [abs_zero]; positivity

/-- The inverse of a unipotent matrix is a short geometric series, so it is bounded too. -/
theorem Bounded.exists_inverse (h : Bounded n G G T) (hd : Fintype.card ι ≤ d) (unipotent : IsNilpotent (1 - T)) :
    ∃ f : Frame ι, f.val = T ∧ Bounded (d * (1 + n) ^ d + 1) G G f⁻¹.val :=
  have zero := pow_eq_zero_of_card_le unipotent hd
  ⟨⟨T, ∑ t ∈ range d, (1 - T) ^ t, by simpa [zero] using mul_neg_geom_sum (1 - T) d,
      by simpa [zero] using geom_sum_mul_neg (1 - T) d⟩,
    rfl, Bounded.sum (card_range d).le fun t ht =>
      ((Bounded.one.sub h).pow t).mono (Nat.pow_le_pow_right (by omega) (mem_range.1 ht).le)⟩

namespace SeparatesScales
variable (scales : SeparatesScales s n K)
include scales

/-- Bounded maps are block triangular, so their diagonal blocks multiply. -/
theorem sameScale_mul (hX : Bounded n (weighted s) (weighted s) X) (hY : Bounded n (weighted s) (weighted s) Y) :
    sameScale s K (X * Y) = sameScale s K X * sameScale s K Y :=
  have triangular {X} (h : Bounded n (weighted s) (weighted s) X) (j k) (ne : X j k ≠ 0) : s k ≤ K * s j :=
    (h.weight_le ne).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 scales.large.le) (s.pos j).le)
  diagonalBlocks_mul _ (fun i j k h h' => scales.trans k j i h' h) (triangular hX) (triangular hY)

/-- **Maschke's average** T is unipotent, and conjugates each operator to its diagonal blocks. -/
theorem average (casimir : IsCasimir α β) (hα : ∀ i, Bounded n (weighted s) (weighted s) (α i))
    (hβ : ∀ i, Bounded n (weighted s) (weighted s) (β i)) (hT : T = ∑ i, sameScale s K (α i) * β i) :
    IsNilpotent (1 - T) ∧ ∀ k, T * α k = sameScale s K (α k) * T := by
  refine ⟨nilpotent_of_decreasing s fun j k ne => not_le.1 fun le => ne ?_, fun k => ?_⟩
  · have twice (X) : sameScale s K (sameScale s K X) = sameScale s K X := by
      ext; simp +contextual [sameScale, diagonalBlocks_apply]
    have unitriangular : sameScale s K (1 - T) = 0 := by
      rw [map_sub, sub_eq_zero, hT, ← casimir.sum_eq, map_sum, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [scales.sameScale_mul (hα i) (hβ i), scales.sameScale_mul (hα i).sameScale (hβ i), twice]
    have same : s j ≤ K * s k := le.trans (le_mul_of_one_le_left (s.pos k).le (Nat.one_le_cast.2 scales.large.pos))
    exact (ite_eq_left same).symm.trans (congrFun₂ unitriangular j k)
  · rw [hT, ← casimir.slide k (sameScale s K), Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [scales.sameScale_mul (hα k) (hα i), mul_assoc]

end SeparatesScales
end

def splitBound (n : ℕ) : ℕ :=
  (n * (n * n) + 1) + (n * (1 + (n * (n * n) + 1)) ^ n + 1) + (n * (n * (n ! * n + 1) ^ 2 ^ (n * n)) + n !)

/-- On a weighted lattice, the average is a reduced frame. -/
theorem exists_reduced_weighted (hι : Fintype.card ι ≤ n) (hI : Fintype.card I ≤ n) (casimir : IsCasimir α β)
    (hα : ∀ i, Bounded n (weighted s) (weighted s) (α i)) (hβ : ∀ i, Bounded n (weighted s) (weighted s) (β i)) :
    ∃ f, Reduced (splitBound n) α (weighted s) f := by
  obtain ⟨K, large, moderate, trans⟩ := exists_threshold hι (n ! * n).succ_pos s.pos
  obtain ⟨unipotent, conjugates⟩ := SeparatesScales.average ⟨large, trans⟩ casimir hα hβ rfl
  have bounded := Bounded.sum (T := univ) hI fun i _ => ((hα i).sameScale (K := K)).mul (hβ i)
  obtain ⟨T, hT, inverse⟩ := bounded.exists_inverse hι unipotent
  rw [← hT] at bounded conjugates
  unfold splitBound
  refine ⟨T, ⟨s, bounded.mono (by omega), inverse.mono (by omega)⟩, fun i => ?_⟩
  rw [conjugates, Units.mul_inv_cancel_right]
  exact ((hα i).small_sameScale hι).mono (le_add_left (by gcongr))

/-! ## On any normed lattice -/

theorem IsCasimir.conj (h : IsCasimir α β) (f : Frame ι) :
    IsCasimir (fun i => f.val * α i * f⁻¹.val) fun i => f.val * β i * f⁻¹.val where
  sum_eq := by
    simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc, Units.inv_mul_cancel_left, one_mul, Units.mul_inv] using
      congrArg (f.val * · * f⁻¹.val) h.sum_eq
  slide k F := by
    have := congrArg (· * f⁻¹.val)
      (h.slide k (LinearMap.mulRight ℚ f.val ∘ₗ F ∘ₗ LinearMap.mulRight ℚ f⁻¹.val ∘ₗ LinearMap.mulLeft ℚ f.val))
    simpa only [Finset.sum_mul, mul_assoc, Units.inv_mul_cancel_left, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply] using this

def reducedBound (n : ℕ) : ℕ := splitBound (minimaBound n * n * minimaBound n) * minimaBound n + n

/-- **A normed lattice on which a Casimir element is bounded has a reduced frame.** -/
theorem exists_reduced (hι : Fintype.card ι ≤ n) (hI : Fintype.card I ≤ n) (casimir : IsCasimir α β)
    (hG : Near n' standard G 1) (hα : ∀ i, Bounded n G G (α i)) (hβ : ∀ i, Bounded n G G (β i)) :
    ∃ f, Reduced (reducedBound n) α G f := by
  obtain ⟨s, f, near⟩ := exists_weighted_frame hι hG
  have le : n ≤ minimaBound n * n * minimaBound n :=
    (Nat.le_mul_of_pos_left _ near.forth.pos).trans (Nat.le_mul_of_pos_right _ near.forth.pos)
  obtain ⟨T, ⟨s', near'⟩, small⟩ := exists_reduced_weighted (hι.trans le) (hI.trans le) (casimir.conj f)
    (fun i => near.conj (hα i)) fun i => near.conj (hβ i)
  refine ⟨T * f, .mono ⟨⟨s', near'.trans near⟩, fun i => ?_⟩ (Nat.le_add_right ..)⟩
  simpa only [_root_.mul_inv_rev, Units.val_mul, mul_assoc] using
    (small i).mono (Nat.le_mul_of_pos_right _ near.forth.pos)

end ShiftConjugacy.Arithmetic
