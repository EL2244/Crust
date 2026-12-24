import RankBarrier.Circuits.Halving
import RankBarrier.Circuits.OneProduct

/-!
# Formulas attain a third of the rank

The recursion on single forms. Each halving of the degree adds up `5 (2n + 6)` products, and so multiplies the number of
leaves by `20n + 60`.
-/

namespace RankBarrier

open MvPolynomial

variable {F σ : Type} [Field F] {n d d' : ℕ}

namespace HasFormula

variable {s s' k : ℝ} {f g : MvPolynomial σ F}

theorem mono (h : HasFormula d s f) (le : s ≤ s') : HasFormula d s' f := h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem var (i : σ) : HasFormula 1 1 (X i : MvPolynomial σ F) := ⟨.var i, Nat.cast_one.le, .var i, rfl⟩

theorem smul (c : F) : HasFormula d s f → HasFormula d s (c • f) := by
  rintro ⟨φ, size, degree, rfl⟩
  exact ⟨.smul c φ, size, degree.smul c, rfl⟩

theorem add : HasFormula d s f → HasFormula d s' g → HasFormula d (s + s') (f + g) := by
  rintro ⟨φ, size, degree, rfl⟩ ⟨ψ, size', degree', rfl⟩
  exact ⟨.add φ ψ, (Nat.cast_add _ _).trans_le (add_le_add size size'), degree.add degree', rfl⟩

theorem mul : HasFormula d s f → HasFormula d' s' g → HasFormula (d + d') (s + s') (f * g) := by
  rintro ⟨φ, size, degree, rfl⟩ ⟨ψ, size', degree', rfl⟩
  exact ⟨.mul φ ψ, (Nat.cast_add _ _).trans_le (add_le_add size size'), degree.mul degree', rfl⟩

theorem sums {Y : Set (MvPolynomial σ F)} (hk : 1 ≤ k) (zero : 0 ∈ Y) (h : ∀ y ∈ Y, HasFormula d s y)
    (hf : f ∈ sums k Y) : HasFormula d (k * s) f := by
  have hs : 0 ≤ s := (h 0 zero).elim fun φ h => φ.leaves.cast_nonneg.trans h.1
  obtain ⟨j, hj, rfl | formula⟩ := sums_induction (P := fun j f => f = 0 ∨ HasFormula d (j * s) f)
      (zero_le_one.trans hk) (.inl rfl) (by
    rintro j f y hy (rfl | ih) <;> right
    · simpa [add_mul] using (h y hy).mono (le_add_of_nonneg_left (mul_nonneg j.cast_nonneg hs))
    · simpa [add_mul, add_comm s] using (h y hy).add ih) hf
  exacts [(h 0 zero).mono (le_mul_of_one_le_left hs hk), formula.mono (mul_le_mul_of_nonneg_right hj hs)]

/-- A linear form has a formula with `n` leaves. -/
theorem linear (hn : 1 ≤ n) {f : MvPolynomial (Fin n) F} (h : f ∈ forms n 1 F) : HasFormula 1 n f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (homogeneousSubmodule_one_eq_span_X.le h)
  refine (sums (Y := {y | HasFormula 1 1 y}) (Nat.one_le_cast.2 hn) ?_ (fun _ h => h) ?_).mono (mul_one _).le
  · simpa using (var (⟨0, hn⟩ : Fin n)).smul (0 : F)
  · rw [RankBarrier.sums, Nat.floor_natCast, Set.mem_nsmul_iff_sum]
    exact ⟨_, fun i => .inr ((var i).smul (c i)), rfl⟩

end HasFormula

/-- The outputs of the recursion on single forms. -/
def formulaCone (n d : ℕ) (F : Type) [Field F] : Set (MvPolynomial (Fin n) F) :=
  halvingCone (5 * (2 * n + 6)) (LinearMap.mul F _) (homogeneousSubmodule (Fin n) F 1) d

theorem formulaCone_subset (hd : 1 ≤ d) : formulaCone n d F ⊆ forms n d F :=
  halvingCone_subset (homogeneousSubmodule (Fin n) F) (fun _ _ _ hf _ hg => IsHomogeneous.mul hf hg) hd

theorem rankRatio_formulaCone [Infinite F] (hd : 1 ≤ d) : RankRatioLE F (formulaCone n d F) (forms n d F) 3 :=
  rankRatio_halvingCone (homogeneousSubmodule (Fin n) F) (by omega)
    (fun _ he => (rankRatio_form_products F n he).mono subset_rfl subset_rfl (by simp)) hd

theorem hasFormula_of_mem_formulaCone (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∀ f ∈ formulaCone n d F, HasFormula d (n * (20 * n + 60) ^ Nat.clog 2 d) f := by
  refine halving_depth_induction (P := fun i e => ∀ f ∈ formulaCone n e F, HasFormula e (n * (20 * n + 60) ^ i) f)
    (fun i f hf => ?_) (fun i e he ih ih' f hf => ?_) hd
  · rw [formulaCone, halvingCone_one] at hf
    exact (HasFormula.linear hn hf).mono <|
      le_mul_of_one_le_right n.cast_nonneg (one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)]))
  · rw [formulaCone, halvingCone_of_two_le he] at hf
    rw [← Nat.add_sub_cancel' (e.div_le_self 2)]
    exact (HasFormula.sums (Nat.one_le_cast.2 (by omega))
      (Set.mem_image2.2 ⟨0, zero_mem_halvingCone, 0, zero_mem_halvingCone, mul_zero 0⟩)
      (Set.forall_mem_image2.2 fun g hg h hh => (ih g hg).mul (ih' h hh)) hf).mono (le_of_eq (by push_cast; ring))

end RankBarrier
