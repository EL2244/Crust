import Shared.Complexity.Computability.Diophantine.Runs
import Shared.Complexity.Computability.Minsky

/-! # Hilbert's tenth problem -/

namespace Complexity

open Diophantine

/-- **The theorem of Davis, Putnam, Robinson and Matiyasevich.** Every enumerable set is Diophantine. -/
theorem IsEnumerable.isDiophantine {A : Set ℕ} (h : IsEnumerable A) : IsDiophantine A := by
  obtain ⟨g, d, b, q, like, _, hg⟩ := h.exists_collatz
  have number (n : ℕ) : goedelNumber n = 2 ^ n - 1 := Nat.eq_sub_of_add_eq <| by
    induction n with
    | zero => rfl
    | succ n ih => rw [goedelNumber_succ]; omega
  simp only [IsDiophantine, hg, number]
  diophantine [dioph_leads like]

theorem IsDiophantine.isEnumerable {A : Set ℕ} (h : IsDiophantine A) : IsEnumerable A := by
  obtain ⟨d, p, h⟩ := isDiophantine_iff.1 h
  obtain ⟨f, hf, eq⟩ : ∃ f : List ℕ → ℤ, TuringComputable f ∧
      ∀ l, f l = MvPolynomial.eval (fun i : Fin (d + 1) => ((l.getD i 0 : ℕ) : ℤ)) p := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨fun _ => c, by computable, by simp⟩
    | add p q a b =>
      obtain ⟨f, hf, e⟩ := a
      obtain ⟨g, hg, e'⟩ := b
      exact ⟨fun l => f l + g l, by computable, by simp [e, e']⟩
    | mul_X p i a =>
      obtain ⟨f, hf, e⟩ := a
      exact ⟨fun l => f l * (l.getD i 0 : ℕ), by computable, by simp [e]⟩
  have enum := IsEnumerable.exists (q := fun (n : ℕ) (l : List ℕ) => l.getD 0 0 = n ∧ f l = 0)
    (IsDecidable.isEnumerable (by computable))
  refine (Set.ext fun n => (h n).trans ⟨?_, ?_⟩ : A = {n | ∃ l : List ℕ, l.getD 0 0 = n ∧ f l = 0}) ▸ enum
  · rintro ⟨x, rfl, zero⟩
    have get (i : Fin (d + 1)) : (List.ofFn x).getD i 0 = x i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.2]; rfl
    exact ⟨List.ofFn x, get 0, by simpa only [eq, get] using zero⟩
  · rintro ⟨l, first, zero⟩
    exact ⟨fun i => l.getD i 0, first, eq l ▸ zero⟩

/-- **Hilbert's tenth problem** is undecidable, even for one polynomial with a parameter. -/
theorem exists_undecidable_diophantine : ∃ A, IsDiophantine A ∧ ¬IsDecidable A :=
  let ⟨A, enum, no, _⟩ := exists_undecidable_enumerable
  ⟨A, enum.isDiophantine, no⟩

end Complexity
