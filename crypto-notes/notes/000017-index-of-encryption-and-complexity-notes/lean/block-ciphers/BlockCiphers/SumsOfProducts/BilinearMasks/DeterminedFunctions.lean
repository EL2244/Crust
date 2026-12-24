import Mathlib
import Foundations.Math.F2
import Foundations.Extra

/-! `Det S` is the algebra of functions whose value at a point is fixed by the values there of the functions in `S`.
For finite `T`, a function determined by `S` and `T` together is a sum of products of a function determined by `S`
and one determined by `T` (`det_union`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

variable {Ω ι : Type}

/-- The functions whose value at a point depends only on the values of the members of `S`. -/
def Det (S : Set (Ω → F2)) : Subalgebra F2 (Ω → F2) where
  carrier := {f | ∀ x x', (∀ g ∈ S, g x = g x') → f x = f x'}
  mul_mem' := fun hf hg x x' h => by simp only [Pi.mul_apply, hf x x' h, hg x x' h]
  add_mem' := fun hf hg x x' h => by simp only [Pi.add_apply, hf x x' h, hg x x' h]
  algebraMap_mem' := fun _ _ _ _ => rfl
  one_mem' := fun _ _ _ => rfl
  zero_mem' := fun _ _ _ => rfl

theorem subset_det (S : Set (Ω → F2)) : S ⊆ Det S := fun g hg _ _ h => h g hg

theorem span_le_det (S : Set (Ω → F2)) : Submodule.span F2 S ≤ (Det S).toSubmodule :=
  Submodule.span_le.2 (subset_det S)

theorem det_le_det {S T : Set (Ω → F2)} (h : S ⊆ Det T) : Det S ≤ Det T :=
  fun _ hf x x' hx => hf x x' fun _ hg => h hg x x' hx

theorem det_mono {S T : Set (Ω → F2)} (h : S ⊆ T) : Det S ≤ Det T :=
  det_le_det (h.trans (subset_det T))

theorem mem_det_range {u : ι → Ω → F2} {f : Ω → F2} :
    f ∈ Det (Set.range u) ↔ ∃ Φ : (ι → F2) → F2, ∀ x, f x = Φ fun i => u i x := by
  constructor
  · intro hf
    obtain ⟨Φ, hΦ⟩ := (Function.factorsThrough_iff (f := fun x i => u i x) f).1 fun x y h =>
      hf x y (Set.forall_mem_range.2 (congrFun h))
    exact ⟨Φ, congrFun hΦ⟩
  · rintro ⟨Φ, hΦ⟩ x y h
    rw [hΦ, hΦ]
    exact congrArg Φ (funext fun i => h _ ⟨i, rfl⟩)

theorem comp_mem_det {S : Set (Ω → F2)} {u : ι → Ω → F2} (hu : ∀ i, u i ∈ Det S) (Φ : (ι → F2) → F2) :
    (fun x => Φ fun i => u i x) ∈ Det S := fun x y h => congrArg Φ (funext fun i => hu i x y h)

/-- For finite `T`, a function determined by `S` and `T` together is a sum of products of a function determined
by `S` and one determined by `T`. -/
theorem det_union {S T : Set (Ω → F2)} (hT : T.Finite) :
    (Det (S ∪ T)).toSubmodule = (Det S).toSubmodule * (Det T).toSubmodule := by
  classical
  refine le_antisymm (fun f hf => ?_) (Submodule.mul_le.2 fun f hf g hg =>
    (Det (S ∪ T)).mul_mem (det_mono Set.subset_union_left hf) (det_mono Set.subset_union_right hg))
  have := hT.fintype
  -- the value of `f` at a point that agrees with `x` on `S` and takes the values `a` on `T`
  let F (a : T → F2) (x : Ω) : F2 :=
    if ∃ y, (∀ g ∈ S, g y = g x) ∧ (fun g : T => g.1 y) = a ∧ f y = 1 then 1 else 0
  have hF (x : Ω) : f x = F (fun g => g.1 x) x := by
    refine (F2.eq_ite (f x)).trans (if_congr ⟨fun h => ⟨x, fun _ _ => rfl, rfl, h⟩, ?_⟩ rfl rfl)
    rintro ⟨y, hS, hy, h⟩
    rw [← h]
    refine hf x y ?_
    rintro g (hg | hg)
    · exact (hS g hg).symm
    · exact (congrFun hy ⟨g, hg⟩).symm
  have hsum : f = ∑ a : T → F2, F a * fun x => if (fun g : T => g.1 x) = a then 1 else 0 := by
    ext x
    simp [Finset.sum_apply, hF x]
  rw [hsum]
  refine Submodule.sum_mem _ fun a _ => Submodule.mul_mem_mul (fun x y h => ?_) (fun x y h => ?_)
  · refine if_congr (exists_congr fun z => and_congr_left fun _ => forall₂_congr fun g hg => ?_) rfl rfl
    rw [h g hg]
  · have hxy : (fun g : T => g.1 x) = fun g : T => g.1 y := funext fun g => h g.1 g.2
    simp only [hxy]

end Pke.NormalForm
