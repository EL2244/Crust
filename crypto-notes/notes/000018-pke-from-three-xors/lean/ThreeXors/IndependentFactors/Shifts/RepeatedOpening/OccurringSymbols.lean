import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.ExpansionInDescendants
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.SplitMasksAndSharings

/-! # What a polynomial reads

The hybrids need to know which keys a polynomial depends on. This file follows the symbols that it reads through a
substitution, through the expansion of Lemma 23.11, and into the aggregates of a sharing. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial

/-- A constant reads no symbols. -/
theorem C_mem_supported {R N : Type} [CommSemiring R] {A : Set N} (a : R) : C a ∈ supported R A :=
  (supported R A).algebraMap_mem a

/-- After a substitution, a polynomial reads only what was substituted for the symbols that it read. -/
theorem aeval_mem_supported {R N N' : Type} [CommSemiring R] {A : Set N} {B : Set N'} {φ : N → MvPolynomial N' R}
    (h : ∀ ν ∈ A, φ ν ∈ supported R B) {f : MvPolynomial N R} (hf : f ∈ supported R A) : aeval φ f ∈ supported R B := by
  refine (Algebra.adjoin_le (S := (supported R B).comap (aeval φ)) ?_ : supported R A ≤ _) hf
  rintro _ ⟨ν, hν, rfl⟩
  simpa using h ν hν

/-- If everything that is substituted reads only `B`, then so does the result. -/
theorem aeval_mem_supported_of_forall {R N N' : Type} [CommSemiring R] {B : Set N'} {φ : N → MvPolynomial N' R}
    (h : ∀ ν, φ ν ∈ supported R B) (f : MvPolynomial N R) : aeval φ f ∈ supported R B :=
  aeval_mem_supported (A := .univ) (fun ν _ => h ν) (by simp)

/-- Expanding a polynomial does not lead out of the trees that it reads, as in Lemma 23.11(c). -/
theorem Forest.expandAll_mem_supported {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]
    {σ : System Nd C X} {Src Ty Cmp : Type} {L : CutLaw σ Src Ty Cmp} {Rt Rc : Type} (F : Forest L Rt Rc) [Fintype Ty]
    [Fintype Cmp] (d : NodeClass Rc Ty → ℕ) {p : Rt → Prop} {f : Poly X F.Node}
    (hf : f ∈ supported (Table X) {ν | p ν.1}) : F.expandAll d f ∈ supported (Table X) {ν | p ν.1} :=
  aeval_mem_supported (fun ν hν => supported_mono (fun _ e => e.1.symm.subst (motive := p) hν)
    (F.expand_mem_supported ν _)) hf

/-- The aggregates of a sharing are sums and products of its ingredients, so they lie in any subring that contains
these. -/
theorem Sharing.post_mem {R O Kd T : Type} [CommRing R] [Fintype O] [SetLike T R] [SubsemiringClass T R] {V : T}
    {a b z : O → R} {m p : O → Kd → R} (ha : ∀ o, a o ∈ V) (hb : ∀ o, b o ∈ V) (hz : ∀ o, z o ∈ V)
    (hm : ∀ o l, m o l ∈ V) (hp : ∀ o l, p o l ∈ V) : ∀ l, Sharing.post a b z m p l ∈ V
  | none => sum_mem fun o _ => add_mem (ha o) (hz o)
  | some l => sum_mem fun o _ => add_mem (mul_mem (hm o l) (hb o)) (hp o l)

/-- A class is the only one that is zero steps below it. -/
theorem NodeClass.Below.eq_of_zero {Rc Ty : Type} {c c' : NodeClass Rc Ty} (h : c.Below 0 c') : c' = c :=
  Prod.ext h.1 (h.2.1.eq_of_length h.2.2.symm).symm

end Pke.IndependentFactors
