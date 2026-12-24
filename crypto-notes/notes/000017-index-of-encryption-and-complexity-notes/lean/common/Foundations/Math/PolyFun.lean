import Mathlib

/-! Defines functions that are evaluations of a polynomial of degree at most d. Proves that constants qualify,
the bound can be raised, sums and scalar multiples preserve it, and products add the bounds. -/

noncomputable section

namespace Pke

open Polynomial

section Semiring

variable {R ι : Type} [CommSemiring R] {d d' : ℕ} {f g : R → R}

/-- `f` is the evaluation of some polynomial of degree at most `d`. -/
def IsPolyFun (d : ℕ) (f : R → R) : Prop := ∃ p : R[X], p.natDegree ≤ d ∧ ∀ s, f s = p.eval s

namespace IsPolyFun

theorem const (d : ℕ) (c : R) : IsPolyFun d fun _ => c := ⟨C c, by simp, by simp⟩

theorem mono (h : IsPolyFun d f) (le : d ≤ d') : IsPolyFun d' f :=
  h.imp fun _ hp => ⟨hp.1.trans le, hp.2⟩

theorem add (hf : IsPolyFun d f) (hg : IsPolyFun d g) : IsPolyFun d fun s => f s + g s := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun s => by simp only [eval_add, hf, hg]⟩

theorem mul (hf : IsPolyFun d f) (hg : IsPolyFun d' g) : IsPolyFun (d + d') fun s => f s * g s := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  exact ⟨p * q, natDegree_mul_le_of_le hp hq, fun s => by simp only [eval_mul, hf, hg]⟩

theorem const_mul (c : R) (hf : IsPolyFun d f) : IsPolyFun d fun s => c * f s :=
  ((const 0 c).mul hf).mono (zero_add d).le

theorem mul_const (hf : IsPolyFun d f) (c : R) : IsPolyFun d fun s => f s * c := hf.mul (const 0 c)

theorem sum {t : Finset ι} {f : ι → R → R} (h : ∀ i ∈ t, IsPolyFun d (f i)) : IsPolyFun d fun s => ∑ i ∈ t, f i s := by
  induction t using Finset.cons_induction with
  | empty => simpa using const d 0
  | cons i t hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

end IsPolyFun

end Semiring

end Pke
