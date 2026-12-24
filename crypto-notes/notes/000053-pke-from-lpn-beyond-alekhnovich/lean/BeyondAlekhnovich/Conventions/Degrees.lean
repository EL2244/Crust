import BeyondAlekhnovich.Conventions.Families
import BeyondAlekhnovich.Conventions.Sums
import Shared.Complexity.Bits.DegreeSmul

/-!
# Recognizing maps of low degree

These lemmas are all that is needed to see that a reduction is efficient.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

variable {α ι κ J R C V : Type} [Bits α] [AddCommGroup V] [Module F2 V] {d e k : ℕ}

theorem degLE_apply [Finite ι] {f : α → ι → V} (h : DegLE f d) (i : ι) : DegLE (fun x => f x i) d := degLE_pi.1 h i

theorem degLE_entry [Finite J] [Finite R] [Finite C] {f : α → Fam J R C} (h : DegLE f d) (j : J) (r : R) (c : C) :
    DegLE (fun x => f x j r c) d := degLE_apply (degLE_apply (degLE_apply h j) r) c

theorem degLE_family [Finite J] [Finite R] [Finite C] {f : α → Fam J R C} (h : ∀ j r c, DegLE (fun x => f x j r c) d) :
    DegLE f d := degLE_pi.2 fun j => degLE_pi.2 fun r => degLE_pi.2 (h j r)

theorem degLE_sum_mul [Fintype ι] {f g : ι → α → F2} (hf : ∀ i, DegLE (f i) d) (hg : ∀ i, DegLE (g i) e) (le : d + e ≤ k) :
    DegLE (fun x => ∑ i, f i x * g i x) k :=
  DegLE.sum _ fun i _ => ((hf i).mul (hg i)).mono le

theorem degLE_prod {f : Fin d → α → F2} (h : ∀ t, DegLE (f t) 1) : DegLE (fun x => ∏ t, f t x) d :=
  (DegLE.prod Finset.univ fun t _ => h t).mono (by simp)

theorem degLE_combine [Fintype κ] {A : α → κ → V} (h : DegLE A d) (s : κ → F2) : DegLE (fun x => combine (A x) s) d :=
  h.linearMap ((Fintype.bilinearCombination F2 F2).flip s)

theorem degLE_combinations [Finite ι] [Fintype κ] {A : α → κ → V} (h : DegLE A d) (H : ι → κ → F2) :
    DegLE (fun x => (Fintype.linearCombination F2 (A x)).compLeft ι H) d :=
  degLE_pi.2 fun i => degLE_combine h (H i)

end BeyondAlekhnovich
