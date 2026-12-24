import PolynomialFactoring.Mixing.Spectrum

/-!
# The matrix of signs

No class of pairs is its own transpose, so a class of points carries an invariant tournament. Its matrix of signs has
row sums zero, and is therefore quasirandom.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω : Type} [Fintype Ω] {M : Coloring Ω}

variable (M) in
/-- Number the classes of pairs, and let the sign of `(x, y)` say whether its class comes before that of `(y, x)`. -/
theorem exists_tournament : ∃ g : Ω → Ω → ℝ, (M.Invariant () fun p : Ω × Ω => g p.1 p.2) ∧ (∀ x y, g x y + g y x = 0) ∧
    ∀ x y, x ≠ y → |g x y| = 1 := by
  obtain ⟨label, labels⟩ : ∃ label : Ω → Ω → ℕ,
      ∀ x y x' y', label x y = label x' y' ↔ M.Same ((x, y), ()) ((x', y'), ()) :=
    ⟨fun x y => Fintype.equivFin _ (M.tp (x, y) ()), fun x y x' y' =>
      ⟨fun e => mem_tp.1 (((Fintype.equivFin _).injective (Fin.ext e)).symm ▸ M.self_mem_tp (x', y') ()),
        fun same => by simp only [tp_eq same]⟩⟩
  have : M.Invariant () fun p : Ω × Ω => label p.1 p.2 := fun _ _ same => (labels _ _ _ _).2 same
  refine ⟨fun x y => (if label x y < label y x then 1 else 0) - if label y x < label x y then 1 else 0,
    by invariant, fun x y => by ring, fun x y ne => ?_⟩
  have : label x y ≠ label y x := fun e =>
    ne (congrArg Prod.fst (((labels _ _ _ _).1 e).eq_of_determines (by determined)))
  rcases Nat.lt_or_gt_of_ne this with lt | lt <;> simp [lt, Nat.lt_asymm lt]

section
variable {g : Ω → Ω → ℝ} {o : Ω} (hg : M.Invariant () fun p : Ω × Ω => g p.1 p.2) (antisymm : ∀ x y, g x y + g y x = 0)
  (support : ∀ x y, x ∉ M.tp o () → g x y = 0)
include hg antisymm support

/-- The column sums of an invariant antisymmetric matrix on a class are equal and add up to zero. -/
theorem sum_column_eq_zero (u : Ω) : ∑ x, g x u = 0 := by
  have sums : M.Invariant () fun u => ∑ x, g x u := by invariant
  have outside (u : Ω) (h : u ∉ M.tp o ()) : ∑ x, g x u = 0 :=
    sum_eq_zero fun x _ => by linarith only [antisymm x u, support u x h]
  have total : ∑ u, ∑ x, g x u = 0 := by
    have both : ∑ u, ∑ x, (g x u + g u x) = 0 := by simp [antisymm]
    have swap : ∑ u, ∑ x, g u x = ∑ u, ∑ x, g x u := sum_comm
    simp only [sum_add_distrib] at both
    linarith only [both, swap]
  rw [sums.sum_eq_card_mul outside] at total
  rw [sums.eq_ite outside u, (mul_eq_zero.1 total).resolve_left (M.card_tp_pos o ()).ne', ite_self]

/-- Such a matrix is quasirandom if its entries are at most one. -/
theorem quasirandom_of_antisymm (deep : 2 * rounds Ω ≤ M.depth) (bounded : ∀ x y, |g x y| ≤ 1) : M.Quasirandom g where
  invariant := hg
  abs_le := bounded
  abs_comm x y := by rw [show g x y = -g y x by linarith only [antisymm x y], abs_neg]
  norm_le f small := by
    have norm := norm_le_of_balanced (b := ()) (f := fun u x => g x u) (o := o) deep (by invariant)
      (fun u x => support x u) (sum_column_eq_zero hg antisymm support) f
    have := M.size_pos
    have square {t : ℝ} (h : |t| ≤ 1) : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 h
    have trace := mul_le_mul (sum_le_size_mul fun u => sum_le_size_mul fun x => square (bounded x u))
      (sum_le_size_mul fun x => square (small x)) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [size_eq] at trace
    simp only [mul_comm (f _) (g _ _)]
    refine le_of_mul_le_mul_right ?_ (pow_pos M.grain_pos 20)
    linarith only [norm, trace, M.mul_grain_pow_le 180 181, pow_pos M.grain_pos 180]
end

/-- A large class of points carries a quasirandom matrix with a generic entry of size one. -/
theorem exists_quasirandom (deep : 2 * rounds Ω ≤ M.depth) {o : Ω} (one : M.rank o = 1) :
    ∃ g y u, M.Quasirandom g ∧ M.rank (y, u) = 2 ∧ |g y u| = 1 := by
  obtain ⟨sign, _, opposite, unit⟩ := M.exists_tournament
  obtain ⟨u, same, generic⟩ := M.exists_generic o () o
  have bounded (x y : Ω) : |sign x y| ≤ 1 := by
    rcases eq_or_ne x y with rfl | ne
    · simp [show sign x x = 0 by linarith only [opposite x x]]
    · exact (unit x y ne).le
  refine ⟨fun x y => matrixOn (M.tp o ()) sign x y, o, u, ?_, by ranks, ?_⟩ <;> simp only [matrixOn_apply]
  · exact quasirandom_of_antisymm (o := o) (by invariant) (fun x y => by split_ifs <;> simp [opposite])
      (fun x y outside => ite_eq_right outside) deep fun x y => by split_ifs <;> simp [bounded]
  · rw [ite_eq_left (M.self_mem_tp o ()), ite_eq_left (mem_tp.2 same)]
    exact unit o u (by rintro rfl; ranks)

end PolynomialFactoring.Coloring
