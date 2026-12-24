import AESIndependence.Word.Extension
import AESIndependence.Word.ProjectiveLine

/-!
# Inversion on few inputs

On the tuples without an entry zero, inversion is the flip of the projective line, which shrinks by `1 / √q` between two
keys. After a key, the other tuples carry at most a fraction `t / q` of the squared length.
-/

noncomputable section
namespace AESIndependence.Word
open Equiv Finset
open scoped RealInnerProductSpace

variable {F : Type} [Fintype F] {t : ℕ} {f : TupleSpace F t}

/-- A function on tuples of field elements, extended by zero to the tuples of points of the line. -/
abbrev onLineTuples (f : TupleSpace F t) : TupleSpace (Option F) t := extendByZero (fun x i => some (x i)) f

theorem map_onLineTuples (g : Perm F) (f : TupleSpace F t) :
    tuples (Option F) t (toLine g) (onLineTuples f) = onLineTuples (tuples F t g f) :=
  map_extendByZero (fun _ _ => rfl) g f

variable [Field F] [DecidableEq F]

/-- The part of a function that lies on the tuples with an entry zero. -/
def atZero (f : TupleSpace F t) : TupleSpace F t := .toLp 2 fun x => if ∃ i, x i = 0 then f x else 0

theorem norm_atZero_le (hf : (tuples F t).Fixed (translations F) f) :
    ‖atZero f‖ ≤ √(t / Fintype.card F : ℝ) * ‖f‖ := by
  have entry (i : Fin t) : ∑ x : Fin t → F, (if x i = 0 then f x ^ 2 else 0) = ‖f‖ ^ 2 / Fintype.card F := by
    have same (u : F) : ∑ x : Fin t → F, (if x i = 0 then f x ^ 2 else 0) = ∑ x, if x i = u then f x ^ 2 else 0 :=
      Fintype.sum_equiv (Equiv.addRight fun _ => u) _ _ fun x => by
        have : f (x + fun _ => u) = f x := congrArg (· x) (hf _ (inv_mem (addKey_mem u)))
        simp [this]
    have total := sum_congr (s₁ := univ) rfl fun u _ => same u
    rw [sum_const, sum_comm] at total
    rw [eq_div_iff cast_card_pos.ne', EuclideanSpace.real_norm_sq_eq, mul_comm]
    simpa using total
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc ‖atZero f‖ ^ 2 ≤ ∑ x : Fin t → F, ∑ i, if x i = 0 then f x ^ 2 else 0 := by
        refine (EuclideanSpace.real_norm_sq_eq _).trans_le (sum_le_sum fun x _ => ?_)
        have nonneg (i) (_ : i ∈ univ) : 0 ≤ if x i = 0 then f x ^ 2 else 0 := by split_ifs <;> positivity
        by_cases h : ∃ i, x i = 0
        · obtain ⟨i, hi⟩ := id h
          exact le_trans (by simp only [atZero, ite_eq_left h, ite_eq_left hi, le_rfl]) (single_le_sum nonneg (mem_univ i))
        · exact le_trans (by simp [atZero, h]) (sum_nonneg nonneg)
    _ = _ := by
        rw [sum_comm, mul_pow, Real.sq_sqrt (by positivity)]
        simp only [entry, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Inversion is the flip, except on the tuples with an entry zero. -/
theorem inner_inversion (g f : TupleSpace F t) : ⟪g, tuples F t (inversion F) f⟫ =
    ⟪onLineTuples g, tuples (Option F) t (lineFlip F)⁻¹ (onLineTuples f)⟫ +
      ⟪atZero g, tuples F t (inversion F) (atZero f)⟫ := by
  rw [inner_extendByZero]
  simp only [inner_eq_sum, ← sum_add_distrib, restrict_apply, tuples_apply, inv_inv, lineFlip_some]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := id h
    rw [extendByZero_eq_zero f fun y e => by simpa [hi] using congrFun e i]
    simp [atZero, h]
  · simp only [not_exists.1 h, ite_false]
    rw [extendByZero_apply (e := fun (x : Fin t → F) i => some (x i)) (Option.some_injective F).comp_left f]
    simp [atZero, h]

variable [CharP F 2]

/-- **Lemma 10.1(b)**, for every function that the Möbius transformations average to zero. -/
theorem norm_avg_inversion_le (hT : (tuples F t).Fixed (translations F) f)
    (hG : (tuples (Option F) t).avg (line F).group (onLineTuples f) = 0) :
    ‖(tuples F t).avg (translations F) (tuples F t (inversion F) f)‖ ≤
      ((√(Fintype.card F : ℝ))⁻¹ + t / Fintype.card F) * ‖f‖ := by
  have fixed {f : TupleSpace F t} (hf : (tuples F t).Fixed (translations F) f) :
      (tuples (Option F) t).Fixed (line F).shifts (onLineTuples f) := by
    rintro _ ⟨u, rfl⟩
    rw [line_shift, map_onLineTuples, hf _ (addKey_mem u)]
  have length (f : TupleSpace F t) : ‖onLineTuples f‖ = ‖f‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), inner_extendByZero,
      restrict_extendByZero (e := fun (x : Fin t → F) i => some (x i)) (Option.some_injective F).comp_left,
      ← norm_eq_sqrt_re_inner]
  have split := ((tuples F t).isProjection (translations F)).inner_self (tuples F t (inversion F) f)
  have hg := (tuples F t).fixed_avg (translations F) (tuples F t (inversion F) f)
  generalize (tuples F t).avg (translations F) (tuples F t (inversion F) f) = g at split hg ⊢
  rw [real_inner_comm, inner_inversion] at split
  have main : ⟪onLineTuples g, tuples (Option F) t (lineFlip F)⁻¹ (onLineTuples f)⟫ ≤
      (√(Fintype.card F : ℝ))⁻¹ * ‖f‖ * ‖g‖ := by
    rw [real_inner_comm, ← (fixed hg).inner_avg, ← length f, ← length g, ← line_flip, Moebius.flip_inv]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((line F).norm_avg_flip_le (fixed hT) hG) (norm_nonneg _))
  have rest : ⟪atZero g, tuples F t (inversion F) (atZero f)⟫ ≤ t / Fintype.card F * (‖g‖ * ‖f‖) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [OrthRep.norm_map, ← Real.mul_self_sqrt (show 0 ≤ (t / Fintype.card F : ℝ) by positivity), mul_mul_mul_comm]
    exact mul_le_mul (norm_atZero_le hg) (norm_atZero_le hT) (norm_nonneg _) (by positivity)
  obtain zero | pos := (norm_nonneg g).eq_or_lt
  · rw [← zero]; positivity
  · exact le_of_mul_le_mul_right (by linarith) pos

/-- What the scalings average to zero, the Möbius transformations do too. -/
theorem avg_moebius_of_scalings (hD : (tuples F t).avg (scalings F) f = 0) :
    (tuples (Option F) t).avg (line F).group (onLineTuples f) = 0 := by
  refine (OrthRep.avg_eq_zero_iff _).2 fun v hv =>
    (inner_extendByZero f v).trans ((OrthRep.avg_eq_zero_iff _).1 hD _ ?_)
  rintro _ ⟨c, rfl⟩
  exact congrArg (restrict fun (x : Fin t → F) i => some (x i)) (hv _ (toLine_scale_mem c))

/-- On three points, the Möbius transformations are as good as all permutations. -/
theorem avg_moebius_of_three (ht : t ≤ 3) {U : Subgroup (Perm F)} (hU : (tuples F t).avg U f = 0) :
    (tuples (Option F) t).avg (line F).group (onLineTuples f) = 0 := by
  refine (OrthRep.avg_eq_zero_iff _).2 fun v hv => (inner_extendByZero f v).trans
    ((OrthRep.avg_eq_zero_iff _).1 hU _ fun π _ => PiLp.ext fun x => ?_)
  obtain ⟨g, hg, agree⟩ := exists_agree (toLine π⁻¹) (s := univ.image fun i => some (x i))
    (card_image_le.trans (by simpa))
  refine Eq.trans ?_ (congrArg (· fun i => some (x i)) (hv _ (inv_mem hg)))
  exact congrArg v.ofLp (funext fun i => (agree _ (mem_image_of_mem _ (mem_univ i))).symm)

end AESIndependence.Word
