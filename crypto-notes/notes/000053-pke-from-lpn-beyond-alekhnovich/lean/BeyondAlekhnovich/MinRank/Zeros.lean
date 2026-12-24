import Shared.Complexity.Bits.Projection

/-!
# Lists padded with zeros
-/

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Complexity

variable {X V : Type} {s v : ℕ}

/-- The list `x`, followed by zeros. -/
def withZeros [Zero V] (x : Fin s → V) (i : ℕ) : V := if h : i < s then x ⟨i, h⟩ else 0

theorem withZeros_of_lt [Zero V] (x : Fin s → V) {i : ℕ} (h : i < s) : withZeros x i = x ⟨i, h⟩ := dite_eq_left h

theorem withZeros_of_le [Zero V] (x : Fin s → V) {i : ℕ} (h : s ≤ i) : withZeros x i = 0 := dite_eq_right (not_lt.2 h)

@[simp] theorem withZeros_val [Zero V] (x : Fin s → V) (i : Fin s) : withZeros x i = x i := dite_eq_left i.2

theorem isProj_withZeros [Bits X] [Bits V] [Zero V] {f : X → Fin s → V} (h : IsProj f) (i : ℕ) :
    IsProj fun x => withZeros (f x) i := by
  rcases lt_or_ge i s with lt | ge
  · simpa only [withZeros_of_lt _ lt] using (IsProj.apply (δ := fun _ => V) ⟨i, lt⟩).comp h
  · simpa only [withZeros_of_le _ ge] using IsProj.const 0

/-- A linear combination may be padded to any length `v`, or cut to it if the later coefficients vanish. -/
theorem sum_withZeros [AddCommGroup V] [Module F2 V] (a : Fin s → F2) (x : Fin s → V) (h : ∀ i : Fin s, v ≤ i → a i = 0) :
    ∑ i : Fin v, withZeros a i • withZeros x i = ∑ i, a i • x i := by
  have entry (i : ℕ) : withZeros a i • withZeros x i = ∑ j : Fin s, if j.val = i then a j • x j else 0 := by
    rcases lt_or_ge i s with lt | ge
    · rw [Fintype.sum_eq_single ⟨i, lt⟩ fun j ne => ite_eq_right fun e => ne (Fin.ext e), ite_eq_left rfl, withZeros_of_lt a lt,
        withZeros_of_lt x lt]
    · rw [withZeros_of_le a ge, zero_smul, Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)]
  simp only [entry]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rcases lt_or_ge j.val v with lt | ge
  · rw [Fintype.sum_eq_single (⟨j, lt⟩ : Fin v) fun i ne => ite_eq_right fun e => ne (Fin.ext e.symm), ite_eq_left rfl]
  · simp [h j ge]

end BeyondAlekhnovich.MinRank
