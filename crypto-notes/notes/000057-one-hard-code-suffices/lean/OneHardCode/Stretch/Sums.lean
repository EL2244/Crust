import OneHardCode.Stretch.Combine

/-!
# Sums of few entries of a list

A syndrome is a sum of few columns. This file has the operations on such sums. To add two of them, put their lists side by side.
To multiply them, take the tensor product of the lists, and of the error vectors.
-/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Fintype

variable {I ι κ U V W : Type} [Fintype ι] [Fintype κ] [AddCommGroup U] [Module F2 U] [AddCommGroup V] [Module F2 V]
  [AddCommGroup W] [Module F2 W] {n u w : ℕ}

/-- The element `x` is a sum of at most `u` entries of the list `G`. -/
def SumOf (G : ι → V) (u : ℕ) (x : V) : Prop := ∃ e, hammingNorm e ≤ u ∧ x = codeword G e

namespace SumOf
variable {G : ι → V} {x y : V}

theorem mono (h : SumOf G u x) (le : u ≤ w) : SumOf G w x := Exists.imp (fun _ h => ⟨h.1.trans le, h.2⟩) h

theorem of_weight (G : ι → V) {e : ι → F2} (h : hammingNorm e ≤ u) : SumOf G u (codeword G e) := ⟨e, h, rfl⟩

theorem entry (G : ι → V) (i : ι) : SumOf G 1 (G i) := by
  classical
  refine ⟨Pi.single i 1, (hammingNorm_le_card fun j other => ?_).trans (Finset.card_singleton i).le, (codeword_single G i).symm⟩
  rw [Pi.single_apply, ite_eq_right (by simpa using other)]

theorem single (x : V) : SumOf (fun _ : Unit => x) 1 x := entry (fun _ : Unit => x) ()

theorem add (h : SumOf G u x) (h' : SumOf G w y) : SumOf G (u + w) (x + y) := by
  obtain ⟨e, few, rfl⟩ := h
  obtain ⟨e', few', rfl⟩ := h'
  exact ⟨e + e', (hammingNorm_add_le e e').trans (Nat.add_le_add few few'), (codeword_add G e e').symm⟩

theorem map (h : SumOf G u x) (φ : V → W) (additive : ∀ x y, φ (x + y) = φ x + φ y) : SumOf (fun i => φ (G i)) u (φ x) := by
  obtain ⟨e, few, rfl⟩ := h
  exact ⟨e, few, map_codeword (.mk' φ additive) G e⟩

/-- Substitution of a short sum for each entry. -/
theorem bind (h : SumOf G u x) (G' : κ → V) (each : ∀ i, SumOf G' w (G i)) : SumOf G' (u * w) x := by
  classical
  obtain ⟨e, few, rfl⟩ := h
  have sum (S : Finset ι) : SumOf G' (S.card * w) (∑ i ∈ S, G i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert i S new ih =>
      rw [Finset.sum_insert new, Finset.card_insert_of_notMem new, Nat.succ_mul, Nat.add_comm]
      exact (each i).add ih
  rw [codeword_def, F2.sum_smul_eq]
  exact (sum _).mono (Nat.mul_le_mul_right w
    (le_trans (Finset.card_le_card fun i hi => by simp [(Finset.mem_filter.1 hi).2]) few))

theorem sublist (h : SumOf G u x) (G' : κ → V) (inside : ∀ i, ∃ k, G' k = G i) : SumOf G' u x :=
  (h.bind (w := 1) G' fun i => let ⟨k, same⟩ := inside i; same ▸ entry G' k).mono (mul_one u).le

theorem append {G' : κ → V} (h : SumOf G u x) (h' : SumOf G' w y) : SumOf (Sum.elim G G') (u + w) (x + y) :=
  (h.sublist (Sum.elim G G') fun i => ⟨.inl i, rfl⟩).add (h'.sublist (Sum.elim G G') fun k => ⟨.inr k, rfl⟩)

/-- A bilinear function of two short sums. -/
theorem map₂ {G' : κ → U} {z : U} (h : SumOf G u x) (h' : SumOf G' w z) (B : V → U → W)
    (left : ∀ x y z, B (x + y) z = B x z + B y z) (right : ∀ x y z, B x (y + z) = B x y + B x z) :
    SumOf (fun j : ι × κ => B (G j.1) (G' j.2)) (u * w) (B x z) :=
  (h.map (B · z) fun _ _ => left _ _ z).bind _ fun i => (h'.map (B (G i)) (right _)).sublist _ fun k => ⟨(i, k), rfl⟩

end SumOf

/-- The entries of a published list can be numbered, with repetitions if there are more numbers than entries. -/
theorem renumber [Nonempty ι] {R : I → V → Prop} {ε : ℝ} (h : Hides ε fun i (G : ι → V) => ∃ x, SumOf G u x ∧ R i x)
    (short : card ι ≤ n) : Hides ε fun i (G : Fin n → V) => ∃ e, hammingNorm e ≤ u ∧ R i (codeword G e) := by
  obtain ⟨read, onto⟩ := exists_numbering ι short
  refine h.map id (fun G k => G (read k)) fun i G ⟨x, few, holds⟩ => ?_
  obtain ⟨e, weight, eq⟩ := few.sublist (fun k => G (read k)) fun j => (onto j).imp fun _ => congrArg G
  exact ⟨e, weight, eq ▸ holds⟩

end OneHardCode.Stretch
