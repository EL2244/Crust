import TriangleKeys.Cost.Solving
import TriangleKeys.Models.LowerBounds
import TriangleKeys.Products.Cutting

/-!
# The exponents `ω` and `ω'` (Section 9.2)

These are defined by algorithms that have error 1/3 and multiply matrices of one form. Here they are compared with the
costs of square and flat shapes, in both directions.
-/

noncomputable section
namespace TriangleKeys
set_option synthInstance.maxSize 1024

variable {m : Model} {r : ℕ → ℕ} {a σ w : ℝ}

/-- The exponents at which an `r s × s` matrix can be multiplied by an `s × s` matrix. Both `ω` and `ω'` are the infimum of
such a set. -/
private abbrev attained (m : Model) (r : ℕ → ℕ) : Set ℝ := {w | Solvable m w fun s => matrixProduct (r s) s}

/-- The schoolbook algorithm attains some exponent. -/
private theorem attained_nonempty (m : Model) (r : ℕ → ℕ) [Param r a] : (attained m r).Nonempty :=
  have schoolbook : HasProduct m (a + 2) (fun s => Fin (r s)) (fun s => Fin s) fun s => Fin s :=
    .congr .of_local fun _ p => funext₂ (product_apply p)
  ⟨a + 3, Computes.solvable schoolbook (by linarith)⟩

private theorem sInf_attained_le [Param r a] (lower : ∀ w ∈ attained m r, 2 ≤ w) (h : Multiplies m a 1 1 w) :
    sInf (attained m r) ≤ w :=
  have computes : Computes m w fun s => matrixProduct (r s) s :=
    h.hasProduct (I := fun s => Fin (r s)) (J := fun s => Fin s) (L := fun s => Fin s) .fin .fin .fin
  le_of_forall_gt_imp_ge_of_dense fun _ lt => csInf_le ⟨2, lower⟩ (computes.solvable lt)

/-- Reduce the error of a nearly optimal algorithm, and run it at `s = n ^ q` for a rational `q` just above `σ`. -/
private theorem exists_size [Param r a] (le : a ≤ 1) (lower : ∀ w ∈ attained m r, 2 ≤ w) (pos : 0 < σ)
    (lt : σ * sInf (attained m r) < w) : ∃ q : ℚ, 0 ≤ q ∧ σ ≤ q ∧ HasProduct m w
      (fun n => Fin (r (2 ^ bitsFor q n))) (fun n => Fin (2 ^ bitsFor q n)) fun n => Fin (2 ^ bitsFor q n) := by
  obtain ⟨v, solvable, good⟩ := exists_lt_of_csInf_lt (attained_nonempty m r) ((lt_div_iff₀' pos).2 lt)
  have two := lower v solvable
  obtain ⟨q, above, below⟩ := exists_rat_btwn ((lt_div_iff₀ (two_pos.trans_le two)).2 ((lt_div_iff₀' pos).1 good))
  have hq : 0 ≤ q := by exact_mod_cast (pos.trans above).le
  have computes : Computes m v fun s => matrixProduct (r s) s := Solvable.computes solvable
  have resized := computes.resize (width_bitsFor hq).count
    ⟨q, pos.trans above, .of_forall (by simpa using rpow_le_two_pow_bitsFor q)⟩
  exact ⟨q, hq, above.le, resized.mono ((lt_div_iff₀ (two_pos.trans_le two)).1 below).le⟩

/-! ## Square products -/

theorem two_le_ω (m : Model) : 2 ≤ ω m := le_csInf (attained_nonempty m fun s => s) fun _ => two_le_of_solvable_square

theorem Multiplies.ω_le (h : Multiplies m 1 1 1 w) : ω m ≤ w :=
  sInf_attained_le (r := fun s => s) (fun _ => two_le_of_solvable_square) h

theorem Multiplies.square (pos : 0 < σ) (lt : σ * ω m < w) : Multiplies m σ σ σ w :=
  let ⟨_, hq, le, product⟩ := exists_size (r := fun s => s) le_rfl (fun _ => two_le_of_solvable_square) pos lt
  (product.multiplies (.power hq) (.power hq) (.power hq)).shrink ⟨pos.le, pos.le, pos.le⟩ ⟨le, le, le⟩

/-! ## Flat products -/

theorem two_le_ω' (m : Model) : 2 ≤ ω' m := le_csInf (attained_nonempty m fun s => ⌈√s⌉₊) fun _ => two_le_of_solvable_flat

theorem Multiplies.ω'_le (h : Multiplies m (1 / 2) 1 1 w) : ω' m ≤ w :=
  sInf_attained_le (r := fun s => ⌈√s⌉₊) (fun _ => two_le_of_solvable_flat) h

theorem Multiplies.flat (pos : 0 < σ) (lt : σ * ω' m < w) : Multiplies m (σ / 2) σ σ w := by
  obtain ⟨q, hq, le, product⟩ := exists_size (r := fun s => ⌈√s⌉₊) (by norm_num) (fun _ => two_le_of_solvable_flat) pos lt
  have := width_bitsFor hq
  have rows : Side (fun n => Fin ⌈√(2 ^ bitsFor q n : ℕ)⌉₊) (q / 2) := by
    refine ⟨.fin, by simp, fun n => ?_⟩
    rw [Nat.card_fin, div_eq_mul_one_div, Real.rpow_mul n.cast_nonneg, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt (by simpa using rpow_le_two_pow_bitsFor q n)).trans (Nat.le_ceil _)
  exact (product.multiplies rows (.power hq) (.power hq)).shrink (by exponents) (by exponents)

end TriangleKeys
