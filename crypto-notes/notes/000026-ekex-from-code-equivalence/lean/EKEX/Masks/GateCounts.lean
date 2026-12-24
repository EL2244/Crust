import EKEX.Masks.Distinguishers
import EKEX.Geometry.Frames
import EKEX.Cost

/-! # The circuits that prepare the inputs of the coordinate distinguishers are small -/

noncomputable section
namespace EKEX.Masks
open Complexity Geometry
variable {p : ℕ} [Modulus p] {I J : Type} [Coordinates I] [Coordinates J]

theorem cheap_placing (short : Fintype.card I ≤ 2 ^ 14) (A : Finset I) (a : I) :
    Cheap fun x : Pointed p I × Pointed p I => (shuffle A).bind fun π => (shuffle A).map fun π' =>
      (x.1.code.restrict ⇑(Equiv.swap a x.1.point * π), x.2.code.restrict ⇑(Equiv.swap a x.2.point * π')) := by
  cheap

theorem cheap_negating (short : Fintype.card I ≤ 2 ^ 14) (S : Finset I) :
    Cheap fun x : Code p I × Code p I => Law.pure (x.1, negateOn S x.2) := by
  cheap

theorem cheap_scrambling (short : Fintype.card I ≤ 2 ^ 14) (A S : Finset I) :
    Cheap fun x : Code p I × Code p I => (shuffle A).map fun π => ((negateOn S x.1).restrict π, x.2) := by
  cheap

theorem cheap_keeping (short : Fintype.card I ≤ 2 ^ 14) {q : ℕ} (pair : Fin q × Bool ↪ I) :
    Cheap fun x : Code p I × Code p I => Law.pure (keptBy pair x.1, keptBy pair x.2) := by
  have few : q ≤ 2 ^ 14 := by have := Fintype.card_le_of_embedding pair; simp at this; omega
  cheap

/-- The minor of a code with a coordinate. A deleted coordinate is replaced by `o`. -/
def lower (L : Code p J) (o : I) (x : Pointed p (J ⊕ I)) : Pointed p I := ⟨minor L x.code, Sum.elim (fun _ => o) id x.point⟩

theorem cheap_lowering (short : Fintype.card I ≤ 2 ^ 14) (short' : Fintype.card J ≤ 2 ^ 14) (L : Code p J) (o : I) :
    Cheap fun x : Pointed p (J ⊕ I) × Pointed p (J ⊕ I) => Law.pure (lower L o x.1, lower L o x.2) := by
  have general (K : Type) [Coordinates K] (size : Fintype.card K ≤ 2 ^ 15) (C : Code p K) (f : K → I) (g : I → K) :
      Cheap fun x : Pointed p K × Pointed p K => Law.pure
        ((⟨LinearCode.restrict (x.1.code ⊓ C) g, f x.1.point⟩, ⟨LinearCode.restrict (x.2.code ⊓ C) g, f x.2.point⟩) : Pointed p I × Pointed p I) := by
    cheap
  exact general (J ⊕ I) (by simp; omega) _ (Sum.elim (fun _ => o) id) Sum.inr

open Classical in
/-- The code `X`, lengthened by a uniform frame and with its coordinates renamed by `e`. -/
def withFrame {u c : ℕ} (h : ℕ) (e : Fin u ⊕ Fin c ≃ I) (X : Code p (Fin c)) : Law (Code p I) :=
  if SelfOrthogonal h X then (randomFrame X u).map fun b => (lengthen X b).restrict e.symm else .pure ⊥

theorem lengthen_eq (X : Code p I) (b : J → I → ZMod p) : lengthen X b = .ofParityCheck
    ((1 - echelon X).transpose * Matrix.of fun i => Sum.elim (fun j => -b j i) fun k => if i = k then 1 else 0) := by
  refine Submodule.ext fun y => (mem_lengthen.trans (Circuit.mem_iff_check X)).trans (Eq.congr_left ?_)
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm, sub_eq_neg_add]

theorem samples_framing {u c : ℕ} (h : ℕ) (e : Fin u ⊕ Fin c ≃ I) (short : u + c ≤ 2 ^ 14) (o o' : I) :
    Samples (fun x : Code p (Fin 1 ⊕ Fin c) × Code p (Fin 1 ⊕ Fin c) => (withFrame h e (shortened x.2)).bind fun Y =>
      law fun b : Bool => (((⟨Y, o⟩, ⟨Y, if b then o' else o⟩) : Pointed p I × Pointed p I), some b)) preparation ∧
    len (Code p (Fin 1 ⊕ Fin c) × Code p (Fin 1 ⊕ Fin c)) + len (Pointed p I × Pointed p I) ≤ preparation := by
  have size : Fintype.card I ≤ 2 ^ 14 := by simpa [← Fintype.card_congr e] using short
  have few : u ≤ 2 ^ 14 := by omega
  have rest : c ≤ 2 ^ 14 := by omega
  constructor <;> unfold preparation <;> circuit [withFrame, shortened, minor, SelfOrthogonal, lengthen_eq]

end EKEX.Masks
