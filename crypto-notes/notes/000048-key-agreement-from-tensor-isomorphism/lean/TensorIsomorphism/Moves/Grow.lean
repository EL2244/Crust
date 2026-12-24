import TensorIsomorphism.Moves.LastColumns
import TensorIsomorphism.Moves.Slices

/-!
# Row, Col and Variable enlarge the slices

Here `split` separates an enlarged slice into its old part and its `b` new entries. In the child, the new entries form
the last `b` columns of the mixing matrix, and the old parts are uniform and independent of it. So the child is a
uniform list, conditioned on its new entries having full rank.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix
open scoped Matrix.Module

namespace Grow
variable {F : GF} {k b : ℕ} {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
  [Finite V] [Inhabited V] [Bits V] [Coded V] (split : V' ≃ₗ[F] V × (Fin b → F))

/-- The move that belongs to `split`. -/
abbrev move : ListMove F k V (k + b) V' := grow fun x c => split.symm (x, c)

/-! ## The correct child -/

/-- **Bob's sum gains only zeros.** -/
theorem steers {P : V → Prop} {P' : V' → Prop} (keeps : ∀ E, P E → P' (split.symm (E, 0))) :
    (move (k := k) split).Steers (SumHas P) (SumHas P') := by
  rintro x w ⟨new, R⟩ live
  obtain ⟨nonzero, sum⟩ := live.map (split.symm.toLinearMap ∘ₗ LinearMap.inl F _ _) keeps
  refine SumHas.mix (w := Fin.append w 0) ⟨fun zero => nonzero (funext fun i => ?_), ?_⟩ R
  · simpa using congrFun zero (Fin.castAdd b i)
  · simpa [Fin.sum_univ_add] using sum

/-! ## The preimage sampler -/

/-- The list with the old parts `z` and the new entries `B`. -/
def glue (B : Mat F (k + b) b) (z : Fin (k + b) → V) : Fin (k + b) → V' := fun i => split.symm (z i, B i)

theorem child_eq (x : Fin k → V) (new : Fin b → V) (R : GLn F (k + b)) :
    (move split).child () x (new, R) = glue split (lastColumns R) (R • Fin.append x new) := by
  show R • Fin.append (fun i => split.symm (x i, 0)) (fun j => split.symm (new j, Pi.single j 1)) = _
  refine funext fun i => split.injective (Prod.ext ?_ (funext fun j => ?_))
  · simp [glue, Units.smul_def, Fin.sum_univ_add, Prod.fst_sum]
  · simp [glue, Units.smul_def, Fin.sum_univ_add, Prod.snd_sum, Pi.single_apply, lastColumns]

/-- The parent and the coins with the mixing matrix `R` that lead to the old parts `z`. -/
def unmix (R : GLn F (k + b)) (z : Fin (k + b) → V) : (Fin k → V) × (Fin b → V) × GLn F (k + b) :=
  (fun i => (R⁻¹ • z) (Fin.castAdd b i), fun j => (R⁻¹ • z) (Fin.natAdd k j), R)

/-- The preimage sampler, whose seed is a uniform invertible matrix. -/
def parent (R : GLn F (k + b)) (x : Fin (k + b) → V') : (Fin k → V) × (Fin b → V) × GLn F (k + b) :=
  unmix (withColumns R (of fun i => (split (x i)).2)) fun i => (split (x i)).1

omit [Finite V] [Inhabited V] [Bits V] [Coded V] in
theorem mix_unmix (R : GLn F (k + b)) (z : Fin (k + b) → V) :
    R • Fin.append (unmix R z).1 (unmix R z).2.1 = z :=
  (congrArg _ Fin.append_castAdd_natAdd).trans (smul_inv_smul R z)

/-- The sampler is exact, unless the new entries fail to have full rank. -/
theorem parent_accurate [Finite V'] :
    Close (1 / F.q ^ k) ((unif (Fin (k + b) → V')).bind fun x => law fun R => (parent split R x, x))
      ((unif (Fin k → V)).bind fun y => law fun ρ : (Fin b → V) × GLn F (k + b) =>
        ((y, ρ), (move split).child () y ρ)) := by
  have glues : (law fun p : Mat F (k + b) b × (Fin (k + b) → V) => glue split p.1 p.2) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2
      ⟨fun x => (of fun i => (split (x i)).2, fun i => (split (x i)).1),
        fun p => by simp only [glue, split.apply_symm_apply]; rfl,
        fun x => funext fun i => split.symm_apply_apply (x i)⟩)
  have unmixes : (law fun p : GLn F (k + b) × (Fin (k + b) → V) => unmix p.1 p.2) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun y => (y.2.2, y.2.2 • Fin.append y.1 y.2.1),
      fun p => Prod.ext rfl (mix_unmix p.1 p.2), fun y => by
        simp only [unmix, inv_smul_smul, Fin.append_left, Fin.append_right]⟩)
  have close := (close_withColumns (F := F) (k := k) (b := b)).bind_left fun p => law fun z =>
    (unmix p.1 z, glue split p.2 z)
  refine (((Close.of_eq ?_ le_rfl).trans close).trans (.of_eq ?_ le_rfl)).mono (by rw [zero_add, add_zero])
  · ext φ
    rw [← glues]
    simp only [Law.ex_bind, ex_law, ex_unif_pair]
    refine Law.ex_congr _ fun B => (Law.ex_comm ..).trans ?_
    simp only [parent, glue, split.apply_symm_apply]
    rfl
  · refine Eq.trans ?_
      (law_prod fun y : (Fin k → V) × (Fin b → V) × GLn F (k + b) => (y, (move split).child () y.1 y.2))
    rw [← law_comp unmixes, law_prod, law_bind]
    refine (unif _).bind_congr fun R => law_congr fun z => congrArg (Prod.mk (unmix R z)) ?_
    exact ((child_eq split _ _ R).trans (congrArg _ (mix_unmix R z))).symm

end Grow

/-! ## Polynomial time -/

variable {α : Type} [Coded α] {F : α → GF} {k b : α → ℕ}
variable {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (F a) (V a)] [∀ a, Finite (V a)]
  [∀ a, Inhabited (V a)] [∀ a, Coded (V a)] [∀ a, Bits (V a)]
variable {V' : α → Type} [∀ a, AddCommGroup (V' a)] [∀ a, Module (F a) (V' a)] [∀ a, Finite (V' a)]
  [∀ a, Inhabited (V' a)] [∀ a, Coded (V' a)] [∀ a, Bits (V' a)]

theorem Grow.feasible (split : ∀ a, V' a ≃ₗ[F a] V a × (Fin (b a) → F a)) (hV : Slices F V) (hV' : Slices F V')
    (hk : PTime enc k) (hb : PTime enc b) (splits : PTime (ext enc V') fun p => split p.1 p.2)
    (joins : PTime (ext enc fun a => V a × (Fin (b a) → F a)) fun p => (split p.1).symm p.2) :
    Move.Feasible (fun a => Grow.move (k := k a) (split a)) fun a => 1 / (F a).q ^ k a := by
  have ⟨_, _, _, _, _, _⟩ := hV
  have ⟨_, _, _, _, _, _⟩ := hV'
  have := hV.add.bounded
  have mixing := hV.mix (k := fun a => k a + b a) (by polytime)
  have mixing' := hV'.mix (k := fun a => k a + b a) (by polytime)
  have mixers : Written fun a => GLn (F a) (k a + b a) := ⟨inferInstance, by polytime⟩
  refine .of_sampler (Seed := fun a => GLn (F a) (k a + b a)) (fun a _ => Grow.parent (split a))
    (fun a _ => Grow.parent_accurate (split a)) ?_ (by efficiently)
    ⟨?_, ?_, (hV.written.arrow (.fin hb)).prod mixers, ?_, ?_, ?_, ?_⟩
    (hV.written.arrow (.fin hk)) (hV'.written.arrow (by polytime))
  all_goals dsimp +instances only [Grow.move, grow]; efficiently

end TensorIsomorphism
