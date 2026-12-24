import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.RealizationOfSharing
import Foundations.PolyTime.Calculus.Basic

/-! # Names for the realizations

Three XORs shows that a split mask and a sharing have realizations. To compute with them we need them by name. The
formulas, and the reasons why they lie in the right spaces, are those of Three XORs. -/

open scoped Classical

noncomputable section
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors MvPolynomial
open Unif (Coded)

variable {X Cl Name Col Mask Sy J Cp : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask]
  [Fintype Sy] [Fintype J] {T : PadTree X} {κ : DrawRole → Cl} {A : Set Cl}

/-- The mask that consists of two generators of rows f, whose own masks M are split masks again. -/
def stepMask [Inhabited Cp] {a : Twin T Name Col Mask} {D : DrawChild Name Col Mask → Draw X Cl Sy J Cp} (good : a.Good)
    (fit : a.Fit D A) (inj : Function.Injective κ) (new : Disjoint A (.range κ)) (f : a.Keyed)
    (M : ∀ c, (D c).Maps 0 1) : (Draw.step a κ A D).Maps 0 1 := by
  have masks {N} {S : Symbols X N Cl} {v} (hv : S.Stands (Draw.step a κ A D).sym v) (k : Twin.Key f M) (c) :
      Twin.masks k v c ∈ ⨆ i, S.Mon ((D c).maskF i) ((D c).maskG i) (Distinct₁ A 2) :=
    iSup_mono (fun i => Symbols.Mon_mono subset_rfl subset_rfl (Distinct₁.mono (fit.cls c) le_rfl))
      ((M c).mask_mem (fun ν => hv (.inr (c, ν))) (k.2 c))
  have apart {A'} (dis : Disjoint (A ∪ .range κ) A') (c) : Disjoint (D c).cls (Twin.cofCls κ A' c.1) := by
    refine .mono_left (fit.cls c) ?_
    rcases c with ⟨_ | ⟨e, y⟩, m⟩
    exacts [dis.mono_left Set.subset_union_left, new.mono_right (Set.singleton_subset_iff.2 (Set.mem_range_self _))]
  have below {A'} (c) : (D c).cls ∪ Twin.cofCls κ A' c.1 ⊆ A ∪ .range κ ∪ A' := by
    refine Set.union_subset ((fit.cls c).trans (Set.subset_union_left.trans Set.subset_union_left)) ?_
    rcases c with ⟨_ | ⟨e, y⟩, m⟩
    exacts [Set.subset_union_right, Set.singleton_subset_iff.2 (.inl (.inr ⟨_, rfl⟩))]
  have cof {N} {S : Symbols X N Cl} {v} (hv : S.Stands (Draw.step a κ A D).sym v) {A' b}
      (hb : b ∈ S.Mon a.cof ∅ (Distinct A' 1)) (k : Twin.Key f M) (c) :
      Twin.cofactor k.1 (fun o => v (.inl o)) b c.1 ∈ S.Mon (D c).cof ∅ (Distinct (Twin.cofCls κ A' c.1) 1) :=
    Symbols.Mon_mono (fit.cof c) (Finset.union_subset_union_left (fit.cof c)) subset_rfl
      (Twin.cofactor_mem k.1 (fun o => hv (.inl o)) hb c.1)
  refine {
    K := Twin.Key f M
    mask k := Twin.mask k MvPolynomial.X
    fst k := Twin.fst k (fun ν => MvPolynomial.X (some ν)) (MvPolynomial.X none)
    snd := Twin.snd
    snd_mem k j := j.casesOn (fun x => (f x.1).second_mem _ x.2) fun x => (M x.1).snd_mem _ x.2
    mask_mem hv k := ?_
    fst_mem hv A' b dis hb k j := ?_
    rest_mem := fun {N S v} hv A' b dis hb k => ?_
    hides _ := ⟨Unit, inferInstance, inferInstance, 0, fun _ _ => ⟨zero_mem _, zero_mem _⟩,
      fun _ _ _ _ => close_one _ _ _⟩ }
  · simp only [Twin.map_mask, aeval_X]
    exact iSup_mono (fun c => Symbols.Mon_mono subset_rfl subset_rfl (Distinct₁.mono (by
        rintro _ ((h | ⟨ρ, -, rfl⟩) | h)
        exacts [.inl h, .inr ⟨ρ, rfl⟩, h.elim]) le_rfl))
      (Twin.row_mem k.1 good inj (A' := ∅) (fun o => hv (.inl o)) id (zero_mem _) (masks hv k) none)
  · simp only [Twin.map_fst, aeval_X, Option.elim'_some, Option.elim'_none]
    rcases j with x | ⟨c, j⟩
    · exact Twin.first_mem k.1 good inj (fun o => hv (.inl o)) dis hb (masks hv k) x
    · refine SetLike.le_def.1 (iSup_le fun i => le_iSup_of_le (.inr (none, i)) ?_)
        ((M c).fst_mem (fun ν => hv (.inr (c, ν))) (apart dis c) (cof hv hb k c) (k.2 c) j)
      exact Symbols.Mon_mono subset_rfl subset_rfl (Distinct₁.mono (below c) le_rfl)
  · simp only [Twin.map_mask, Twin.map_fst, aeval_X, Option.elim'_some, Option.elim'_none]
    refine (Twin.mask_mul k v b).symm ▸ (?_ : _ ∈ _)
    refine add_mem (sum_mem fun e _ => sum_mem fun w _ => ?_) (sum_mem fun c _ => ?_)
    · rw [Finset.mul_sum]
      refine sum_mem fun l _ => Symbols.span_le_span ?_
        (Twin.row_mul_mem k.1 good inj new (fun o => hv (.inl o)) dis hb (masks hv k) e w l)
      exact fun F G t ⟨⟨c, e₁⟩, ht⟩ => ⟨F, G, ⟨.inl ⟨e, w, l, c, e₁⟩, ht⟩, subset_rfl, subset_rfl⟩
    · refine Symbols.span_le_span ?_
        ((M c).rest_mem (fun ν => hv (.inr (c, ν))) (apart dis c) (cof hv hb k c) (k.2 c))
      exact fun F G t ⟨e, ht⟩ => ⟨F, G, ⟨.inr ⟨c, e⟩, Distinct₁.mono (below c) le_rfl ht⟩, subset_rfl, subset_rfl⟩

instance [Inhabited Cp] {a : Twin T Name Col Mask} {D : DrawChild Name Col Mask → Draw X Cl Sy J Cp} (good : a.Good)
    (fit : a.Fit D A) (inj : Function.Injective κ) (new) (f : a.Keyed) (M : ∀ c, (D c).Maps 0 1)
    [coded : Coded (Twin.Key f M)] : Coded (stepMask good fit inj new f M).K := coded

open Top in
/-- The sharing that consists of the rows and the split masks P. -/
def topSharing {O I I' : Type} [Fintype O] [Fintype I] [Fintype I'] {a : Top T O I I' Name Col Mask}
    {D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp} (kind : Name ⊕ Col × T.Node → Fin 3) (good : a.Good)
    (fit : a.Fit D A) (inj : Function.Injective κ) (P : a.Parts D 0 1) : (a.share D κ A kind).Maps 0 1 := by
  refine { K := P.Key, pad _ k := Parts.pad k MvPolynomial.X, mul _ k := Parts.mul k MvPolynomial.X kind
           mask _ k := Parts.masks k MvPolynomial.X kind, cof _ k := Parts.cof k kind
           fst _ k := Parts.fst k MvPolynomial.X, snd _ k := Parts.snd k
           snd_mem o k j := (P.M o j.1).snd_mem _ _, pad_mem hv k := ?_, mul_mem hv k l := ?_, mask_mem hv k l := ?_
           fst_mem hv k j := ?_, rest_mem hv _ _ _ _ _ _ hx hy k o := ?_
           hides _ := ⟨Unit, inferInstance, inferInstance, 0, fun _ _ _ => ⟨zero_mem _, zero_mem _⟩,
             fun _ _ _ _ _ _ => close_one _ _ _⟩ } <;>
    simp only [Parts.map_pad, Parts.map_mul, Parts.map_masks, Parts.map_fst, aeval_X]
  exacts [Parts.pad_mem k hv good inj, Parts.mul_mem k hv good l, Parts.masks_mem k hv fit l, Parts.fst_mem k hv fit j,
    Parts.rest_mem good fit inj hv hx hy k o]

instance {O I I' : Type} [Fintype O] [Fintype I] [Fintype I'] {a : Top T O I I' Name Col Mask}
    {D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp} (kind) (good : a.Good) (fit : a.Fit D A)
    (inj : Function.Injective κ) (P : a.Parts D 0 1) (o : O) [coded : Coded (P.Key o)] :
    Coded ((topSharing kind good fit inj P).K o) := coded

end NoAdvice.Shifts
