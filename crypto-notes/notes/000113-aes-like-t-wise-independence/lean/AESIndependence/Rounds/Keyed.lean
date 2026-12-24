import AESIndependence.Angles.Damping
import AESIndependence.Angles.Embedding
import AESIndependence.Rounds.Mixes
import Shared.Algebra.Groups.Alternating

/-! # Rules for the transition operator -/

noncomputable section
namespace AESIndependence
open Equiv
open Subgroup (normalizer)
open scoped RealInnerProductSpace

variable {V E E' : Type} [AddCommGroup V] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {gs : List (Perm V)} {U : Subgroup (Perm V)} {L L' S : Perm V}

omit [AddCommGroup V] in
theorem normalizes_alternating [DecidableEq V] (g : Perm V) : g ∈ normalizer (alternatingGroup V) :=
  Subgroup.le_normalizer_of_normal (Subgroup.mem_top g)

namespace OrthRep

variable (ρ : OrthRep (Perm V) E)

theorem avg_translations (f : E) : ρ.avg (translations V) f = (Fintype.card V : ℝ)⁻¹ • ∑ u, ρ (addKey u) f := by
  refine ρ.avg_eq_mean addKey addKey_mem ?_
  rintro _ ⟨v, rfl⟩
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.addLeft v) _ _ fun u => by simp [addKey_add, mul_apply]

theorem keyed_single (S : Perm V) (f : E) :
    ρ.keyed [S] f = ρ.avg (translations V) (ρ S (ρ.avg (translations V) f)) := rfl

theorem fixed_keyed (gs : List (Perm V)) (f : E) : ρ.Fixed (translations V) (ρ.keyed gs f) := by
  induction gs generalizing f with
  | nil => exact ρ.fixed_avg _ f
  | cons g gs ih => exact ih _

/-- A second key straight after the first has no effect. -/
theorem keyed_avg (gs : List (Perm V)) (f : E) : ρ.keyed gs (ρ.avg (translations V) f) = ρ.keyed gs f := by
  cases gs <;> simp [keyed_nil, keyed_cons]

theorem keyed_append (gs hs : List (Perm V)) (f : E) : ρ.keyed (gs ++ hs) f = ρ.keyed hs (ρ.keyed gs f) := by
  induction gs generalizing f with
  | nil => exact (ρ.keyed_avg hs f).symm
  | cons g gs ih => exact ih _

theorem keyed_pair (g h : Perm V) (f : E) : ρ.keyed [g, h] f = ρ.keyed [h] (ρ.keyed [g] f) := ρ.keyed_append [g] [h] f

theorem norm_keyed_le (gs : List (Perm V)) (f : E) : ‖ρ.keyed gs f‖ ≤ ‖f‖ := by
  induction gs generalizing f with
  | nil => exact (ρ.isProjection _).norm_le f
  | cons g gs ih => exact (ih _).trans ((ρ.norm_map g _).trans_le ((ρ.isProjection _).norm_le f))

/-- The adjoint of `P S P` is `P S⁻¹ P`. -/
theorem inner_keyed (S : Perm V) (f w : E) : ⟪ρ.keyed [S] f, w⟫ = ⟪f, ρ.keyed [S⁻¹] w⟫ := by
  rw [keyed_single, keyed_single, (ρ.isProjection _).isSymmetric, inner_map_left, (ρ.isProjection _).isSymmetric]

/-- A key slides past an affine map that comes before it. -/
theorem keyed_mul_left (hL : L ∈ normalizer (translations V)) (S : Perm V) (f : E) :
    ρ.keyed [L * S] f = ρ L (ρ.keyed [S] f) := by
  rw [keyed_single, keyed_single, mul_apply, ρ.avg_map_comm hL]

/-- A key slides past an affine map that comes after it. -/
theorem keyed_mul_right (hL : L ∈ normalizer (translations V)) (S : Perm V) (f : E) :
    ρ.keyed [S * L] f = ρ.keyed [S] (ρ L f) := by
  rw [keyed_single, keyed_single, mul_apply, ρ.avg_map_comm hL]

theorem avg_keyed (hT : translations V ≤ normalizer U) (hgs : ∀ g ∈ gs, g ∈ normalizer U) (f : E) :
    ρ.avg U (ρ.keyed gs f) = ρ.keyed gs (ρ.avg U f) := by
  induction gs generalizing f with
  | nil => exact ρ.avg_comm hT f
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := List.forall_mem_cons.1 hgs
    rw [keyed_cons, keyed_cons, ih hgs, ρ.avg_map_comm hg, ρ.avg_comm hT]

theorem avg_alternating_keyed [DecidableEq V] (gs : List (Perm V)) (f : E) :
    ρ.avg (alternatingGroup V) (ρ.keyed gs f) = ρ.keyed gs (ρ.avg (alternatingGroup V) f) :=
  ρ.avg_keyed (fun g _ => normalizes_alternating g) (fun g _ => normalizes_alternating g) f

variable {ρ} in
theorem Intertwines.keyed {σ : OrthRep (Perm V) E'} {φ : E →ₗ[ℝ] E'} (h : Intertwines ρ σ φ) (gs : List (Perm V))
    (f : E) : φ (ρ.keyed gs f) = σ.keyed gs (φ f) := by
  induction gs generalizing f with
  | nil => exact h.avg _ f
  | cons g gs ih => rw [keyed_cons, keyed_cons, ih, h.isIntertwining, h.avg]

end OrthRep

namespace Mixes

variable {t : ℕ} {α β : ℝ}

theorem damps (h : Mixes gs t U α) : Damps ((tuples V t).keyed gs) ((tuples V t).avg U) α := h

theorem mono (h : Mixes gs t U α) (hα : 0 ≤ α) (hαβ : α ≤ β) : Mixes gs t U β :=
  h.damps.mono (OrthRep.isProjection _ U) (pow_le_pow_left₀ hα hαβ 2)

/-- The inequality holds as well in every representation that is made of functions on `t`-tuples. -/
theorem embedded (h : Mixes gs t U α) {ρ : OrthRep (Perm V) E} (hρ : ρ.EmbedsIn (tuples V t)) :
    Damps (ρ.keyed gs) (ρ.avg U) α :=
  hρ.transfer (fun _ hφ => hφ.keyed gs) (fun _ hφ => hφ.avg U) h

/-- If the keys and the permutations normalise `U`, then `α` is simply a bound on the norm on the kernel of `P_U`. -/
theorem of_kernel (hT : translations V ≤ normalizer U) (hgs : ∀ g ∈ gs, g ∈ normalizer U)
    (h : ∀ f, (tuples V t).avg U f = 0 → ‖(tuples V t).keyed gs f‖ ^ 2 ≤ α ^ 2 * ‖f‖ ^ 2) : Mixes gs t U α :=
  Damps.of_kernel (OrthRep.isProjection _ U) (OrthRep.avg_keyed _ hT hgs) (OrthRep.norm_keyed_le _ gs) h

variable [DecidableEq V]

theorem of_kernel_alternating
    (h : ∀ f, (tuples V t).avg (alternatingGroup V) f = 0 → ‖(tuples V t).keyed gs f‖ ^ 2 ≤ α ^ 2 * ‖f‖ ^ 2) :
    Mixes gs t (alternatingGroup V) α :=
  of_kernel (fun g _ => normalizes_alternating g) (fun g _ => normalizes_alternating g) h

/-- The inverse of an S-box mixes as well as the S-box does. -/
theorem inv (h : Mixes [S] t (alternatingGroup V) α) : Mixes [S⁻¹] t (alternatingGroup V) α := by
  refine of_kernel_alternating fun f hf => not_lt.1 fun large => ?_
  have back := h.damps.sq_norm_le (f := (tuples V t).keyed [S⁻¹] f)
    (by rw [OrthRep.avg_alternating_keyed, hf, map_zero])
  have schwarz := (sq_inner_le _ f).trans (mul_le_mul_of_nonneg_right back (sq_nonneg _))
  rw [OrthRep.inner_keyed, real_inner_self_eq_norm_sq] at schwarz
  linarith [mul_lt_mul_of_pos_right large (lt_of_le_of_lt (by positivity) large)]

/-- Affine maps on the two sides of an S-box make no difference to the keys. -/
theorem affine (h : Mixes [S] t (alternatingGroup V) α) (hL : L ∈ normalizer (translations V))
    (hL' : L' ∈ normalizer (translations V)) : Mixes [L * S * L'] t (alternatingGroup V) α := fun f => by
  simpa only [OrthRep.keyed_mul_right _ hL', OrthRep.keyed_mul_left _ hL, OrthRep.norm_map,
    OrthRep.avg_map_comm _ (normalizes_alternating L')] using h (tuples V t L' f)

end Mixes
end AESIndependence
