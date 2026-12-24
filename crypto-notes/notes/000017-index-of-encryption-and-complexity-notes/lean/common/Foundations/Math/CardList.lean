import Foundations.Math.CardEx

/-! Cardinality bounds, as powers of a single number, for short lists. -/

noncomputable section

namespace Pke.CardLe

variable {α : Type} {U a : ℕ}

/-- A bound on the number of lists with at most `n` entries, all of which satisfy a property. -/
theorem lists {p : α → Prop} (h : CardLe U {x // p x} a) (n : ℕ) :
    CardLe U {l : List α // (∀ x ∈ l, p x) ∧ l.length ≤ n} ((a + 1) * n) := by
  induction n with
  | zero => exact (eq h.two_le (x := [])).of_imp fun _ hl => List.length_eq_zero_iff.1 (Nat.le_zero.1 hl.2)
  | succ n ih =>
    refine (((eq h.two_le (x := [])).or (h.ex fun x => ih.ex fun l => eq h.two_le (x := x :: l))).of_imp ?_).mono
      (by rw [Nat.mul_succ]; omega)
    rintro (_ | ⟨x, l⟩) ⟨hl, len⟩
    · exact .inl rfl
    · exact .inr ⟨x, hl x List.mem_cons_self, l,
        ⟨fun y hy => hl y (List.mem_cons_of_mem _ hy), Nat.le_of_succ_le_succ len⟩, rfl⟩

end Pke.CardLe
