import AESIndependence.AnySBox.Covers
import AESIndependence.Blocks.Generation

/-!
# Adding the other words to some words

`across F I` consists of the linear maps from the words outside `I` to the words in `I`. The paper's `Z₊` adds such a
map for `I = {o}`, and its `Z₋` does so for the complement of `{o}`. Together the two generate all linear maps of the
column.
-/

noncomputable section
namespace AESIndependence.AnySBox
open Equiv
open Subgroup (normalizer)

variable {ι F : Type} [Field F] {I : Set ι}

variable (F) in
/-- The columns that are zero outside the words `I`. -/
def supported (I : Set ι) : Set (ι → F) := {x | ∀ j ∉ I, x j = 0}

variable (F) in
/-- The linear maps from the words outside `I` to the words in `I`. -/
def across (I : Set ι) : Set ((ι → F) → ι → F) := {h | (∀ x y, h (x + y) = h x + h y) ∧ IsShear (supported F I) h}

theorem adding_across_le : adding (across F I) ≤ linearGroup (ι → F) := adding_le fun h hh g e x y => by
  rw [e, e, e, hh.1, add_add_add_comm]

theorem wordwise_normalizes : wordwise ι F ≤ normalizer (adding (across F I)) := by
  have keeps {k} (hk : k ∈ wordwise ι F) {u} (hu : u ∈ supported F I) : k u ∈ supported F I := fun j hj => by
    obtain ⟨g, hg, rfl⟩ := mem_each.1 hk
    rw [layer_apply, hu j hj, linear_zero (hg j)]
  refine le_normalizer_of_conj fun g hg k hk =>
    adding_le (B := across F I) (X := after k (adding (across F I))) (fun h ⟨add, range, ignores⟩ g e => ?_) hg
  have linear := mem_linearGroup.1 (wordwise_le_linearGroup hk)
  have linear' := mem_linearGroup.1 (wordwise_le_linearGroup (inv_mem hk))
  refine mem_after.2 (mem_adding (h := fun x => k (h (k⁻¹ x))) ⟨?_, fun _ => keeps hk (range _), fun x u hu => ?_⟩ ?_)
  · simp only [linear, linear', add, implies_true]
  · simp only [linear', ignores _ _ (keeps (inv_mem hk) hu)]
  · simp [e, linear]

variable [DecidableEq ι]

theorem single_mem_supported {i : ι} (hi : i ∈ I) (w : F) : Pi.single i w ∈ supported F I :=
  fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _

variable [Fintype ι] [Fintype F] [Module (ZMod 2) F]

/-- A character that is not trivial on these maps is not trivial on one that adds one bit of one word to one word. -/
theorem exists_rank_one {χ : Character ((ι → F) → ι → F)} {h : (ι → F) → ι → F} (hh : h ∈ across F I) (ne : χ h ≠ 0) :
    ∃ i ∈ I, ∃ j ∉ I, ∃ (α : Character F) (w : F), χ (fun x => α (x j) • Pi.single i w) ≠ 0 := by
  let ε := Module.finBasis (ZMod 2) F
  obtain ⟨h, rfl⟩ : ∃ h' : (ι → F) →+ ι → F, ⇑h' = h := ⟨.mk' h hh.1, rfl⟩
  have sum : ⇑h = ∑ j, ∑ l, ∑ i, fun x => ε.repr (x j) l • (Pi.single i (h (Pi.single j (ε l)) i) : ι → F) := by
    funext x
    simp only [Finset.sum_apply, ← Finset.smul_sum, Finset.univ_sum_single, ← ZMod.map_smul h, ← map_sum]
    refine congrArg h ((Finset.univ_sum_single x).symm.trans (Finset.sum_congr rfl fun j _ => ?_))
    simpa only [map_sum, ZMod.map_smul, Block.word_incl] using
      congrArg (Block.word F j).incl (ε.sum_repr (x j)).symm
  by_contra! trivial
  refine ne ?_
  rw [sum]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i _ => ?_
  by_cases zero : h (Pi.single j (ε l)) i = 0
  · simp only [zero, Pi.single_zero, smul_zero]
    exact χ.map_zero
  refine trivial i (by_contra fun hi => zero (hh.2.1 _ i hi)) j (fun hj => zero ?_) (ε.coord l).toAddMonoidHom _
  simpa using congrFun (hh.2.2 0 _ (single_mem_supported hj (ε l))) i

/-- `Z₊` and `Z₋` generate the linear group of the column. -/
theorem linearGroup_le_across [Nontrivial ι] (o : ι) :
    linearGroup (ι → F) ≤ adding (across F {o}) ⊔ adding (across F {o}ᶜ) := by
  have inside {I : Set ι} {i j : ι} (hi : i ∈ I) (hj : j ∉ I) :
      linearShears (.word F i) (.word F j) ≤ adding (across F I) := fun g ⟨f, ⟨A, hf⟩, _, e⟩ =>
    mem_adding (h := fun x => (Block.word F i).incl (f x))
      ⟨by simp only [hf, map_add, implies_true], fun _ => single_mem_supported hi _,
        fun x u hu => by simp [hf, hu j hj]⟩ e
  let Arc (i j : ι) := i ≠ j ∧ linearShears (.word F i) (.word F j) ≤ adding (across F {o}) ⊔ adding (across F {o}ᶜ)
  have up {j} (hj : j ≠ o) : Arc o j := ⟨hj.symm, (inside (I := {o}) rfl hj).trans le_sup_left⟩
  have down {i} (hi : i ≠ o) : Arc i o := ⟨hi, (inside (I := {o}ᶜ) hi (not_not.2 rfl)).trans le_sup_right⟩
  refine linearGroup_le_of_words fun i j => ?_
  obtain ⟨k, hk⟩ := exists_ne o
  have first : Relation.TransGen Arc i o := by
    obtain rfl | hi := eq_or_ne i o
    exacts [.tail (.single (up hk)) (down hk), .single (down hi)]
  obtain rfl | hj := eq_or_ne j o
  exacts [first, first.tail (up hj)]

end AESIndependence.AnySBox
