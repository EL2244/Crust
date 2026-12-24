import PartitionRank.Multilinear.Basic

/-!
# Multiaffine maps and their leading parts

A map that is affine in each of the arguments in `S` is a sum of multilinear maps, one for each subset of `S`. The term
for `S` itself is its leading part, which the paper calls the `d`-linear part.
-/

namespace PartitionRank

variable {ι α : Type} [DecidableEq ι] {K : Type} [Field K]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {S T : Finset ι} {A B F G : (∀ i, V i) → K}

/-- Sums of multilinear forms, each in a set of arguments that satisfies `p`. -/
inductive HasTermsIn (p : Finset ι → Prop) : ((∀ i, V i) → K) → Prop
  | zero : HasTermsIn p 0
  | term {S f} : p S → IsMultilinearIn K S f → HasTermsIn p f
  | add {f g} : HasTermsIn p f → HasTermsIn p g → HasTermsIn p (f + g)

namespace HasTermsIn

variable {p q r : Finset ι → Prop}

theorem mul (hA : HasTermsIn p A) (hB : HasTermsIn q B) (h : ∀ S T, p S → q T → Disjoint S T ∧ r (S ∪ T)) :
    HasTermsIn r (A * B) := by
  induction hA with
  | zero => simpa using zero
  | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
  | term hS hf =>
    induction hB with
    | zero => simpa using zero
    | add _ _ ih ih' => simpa [mul_add] using ih.add ih'
    | term hT hg => exact term (h _ _ hS hT).2 (hf.mul hg (h _ _ hS hT).1)

/-- Collecting the terms that have the same arguments. -/
theorem exists_eq_sum [Fintype ι] (hA : HasTermsIn p A) :
    ∃ f : Finset ι → (∀ i, V i) → K, (∀ S, IsMultilinearIn K S (f S)) ∧ (∀ S, ¬p S → f S = 0) ∧ A = ∑ S, f S := by
  induction hA with
  | zero => exact ⟨0, fun _ => .zero, by simp⟩
  | @term S f hS hf =>
    refine ⟨fun T => if T = S then f else 0, fun T => ?_, by grind, by simp⟩
    by_cases h : T = S
    · simpa [h] using hf
    · simp only [h, ite_false]; exact .zero
  | add _ _ ih ih' =>
    obtain ⟨f, hf, f0, rfl⟩ := ih
    obtain ⟨g, hg, g0, rfl⟩ := ih'
    exact ⟨fun S => f S + g S, fun S => (hf S).add (hg S), fun S h => by simp [f0 S h, g0 S h],
      Finset.sum_add_distrib.symm⟩

end HasTermsIn

/-- `A` is multiaffine in the arguments in `S`, and its leading part is `F`. -/
structure HasLeadingPart (S : Finset ι) (A F : (∀ i, V i) → K) : Prop where
  multilinear : IsMultilinearIn K S F
  lower : HasTermsIn (· ⊂ S) (A - F)

theorem IsMultilinearIn.hasLeadingPart (h : IsMultilinearIn K S F) : HasLeadingPart S F F :=
  ⟨h, by simpa using .zero⟩

namespace HasLeadingPart

theorem const (h : S.Nonempty) (c : K) : HasLeadingPart S (fun _ : ∀ i, V i => c) fun _ => 0 :=
  ⟨.zero, .term (S := ∅) h.empty_ssubset (.const (c - 0))⟩

theorem add (hA : HasLeadingPart S A F) (hB : HasLeadingPart S B G) :
    HasLeadingPart S (fun x => A x + B x) fun x => F x + G x :=
  ⟨hA.multilinear.add hB.multilinear, (sub_add_sub_comm A F B G ▸ hA.lower.add hB.lower :)⟩

theorem sum {s : Finset α} {A F : α → (∀ i, V i) → K} (h : ∀ a ∈ s, HasLeadingPart S (A a) (F a)) :
    HasLeadingPart S (fun x => ∑ a ∈ s, A a x) fun x => ∑ a ∈ s, F a x := by
  induction s using Finset.cons_induction with
  | empty => exact IsMultilinearIn.zero.hasLeadingPart
  | cons a s _ ih => simpa only [Finset.sum_cons] using (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem mul (hA : HasLeadingPart S A F) (hB : HasLeadingPart T B G) (h : Disjoint S T) :
    HasLeadingPart (S ∪ T) (fun x => A x * B x) fun x => F x * G x := by
  refine ⟨hA.multilinear.mul hB.multilinear h, ?_⟩
  have smaller {S' T'} (hS : S' ⊆ S) (hT : T' ⊆ T) (ne : S' ≠ S ∨ T' ≠ T) : Disjoint S' T' ∧ S' ∪ T' ⊂ S ∪ T := by
    refine ⟨h.mono hS hT, Finset.ssubset_iff_subset_ne.2 ⟨Finset.union_subset_union hS hT, ?_⟩⟩
    simp only [Finset.disjoint_left, Finset.subset_iff, Ne, Finset.ext_iff, Finset.mem_union] at *
    grind
  have hF : HasTermsIn (· ⊆ S) F := .term (Finset.Subset.refl S) hA.multilinear
  have hG : HasTermsIn (· ⊆ T) G := .term (Finset.Subset.refl T) hB.multilinear
  show HasTermsIn _ (A * B - F * G)
  rw [show A * B - F * G = (A - F) * G + F * (B - G) + (A - F) * (B - G) by ring]
  exact ((hA.lower.mul hG fun _ _ hS hT => smaller hS.subset hT (.inl hS.ne)).add
    (hF.mul hB.lower fun _ _ hS hT => smaller hS hT.subset (.inr hT.ne))).add
    (hA.lower.mul hB.lower fun _ _ hS hT => smaller hS.subset hT.subset (.inl hS.ne))

end HasLeadingPart

end PartitionRank
