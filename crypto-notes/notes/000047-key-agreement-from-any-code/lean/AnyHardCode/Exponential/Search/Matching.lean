import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Tactic

/-! # Matching two colorings of the columns

Sort the columns by each coloring, and match them in that order. -/

noncomputable section
namespace AnyHardCode.Sieve
open Complexity Finset

section
variable {n : ℕ} {β : Type}

/-- A permutation that takes the coloring `c` to `c'`, if there is one. -/
def matching [Coded β] (c c' : Fin n → β) : Equiv.Perm (Fin n) := Tuple.sort (enc ∘ c') * (Tuple.sort (enc ∘ c))⁻¹

theorem matching_correct [Coded β] {c c' : Fin n → β} {σ : Equiv.Perm (Fin n)} (hσ : c' ∘ σ = c) (i : Fin n) :
    c' (matching c c' i) = c i := by
  obtain ⟨i, rfl⟩ := (Tuple.sort (enc ∘ c)).surjective i
  rw [matching, ← Equiv.Perm.mul_apply, inv_mul_cancel_right, ← hσ]
  exact enc_injective (congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := enc ∘ c') (σ := σ)) i).symm

/-- The place of an entry after sorting is the number of entries that come before it. -/
theorem sort_symm_eq_card [LinearOrder β] (f : Fin n → β) (j : Fin n) :
    (Tuple.sort f).symm j = #{k | f k ≤ f j ∧ (f k = f j → k < j)} := by
  obtain ⟨i, rfl⟩ := (Tuple.sort f).surjective j
  rw [Equiv.symm_apply_apply, ← Fin.card_Iio]
  refine card_equiv (Tuple.sort f) fun k => ?_
  rw [mem_Iio, mem_filter_univ, ← ((Tuple.eq_sort_iff' (f := f)).1 rfl).lt_iff_lt]
  exact Prod.Lex.toLex_lt_toLex'

end

variable {α : Type} {e : α → Tree} {n : α → ℕ} {β : α → Type} [∀ a, Coded (β a)] {c c' : ∀ a, Fin (n a) → β a}

theorem ptime_sort (hn : PTime e n) (hc : PTime e c) : PTime e fun a => Tuple.sort (enc ∘ c a) := by
  classical
  refine PTime.equivSymm (σ := fun a => (Tuple.sort (enc ∘ c a)).symm) (.equiv (.lam (.fin hn) ?_))
  show PTime _ fun p : Σ a, Fin (n a) => ((Tuple.sort (enc ∘ c p.1)).symm p.2 : ℕ)
  exact PTime.congr (f := fun p => #{k | enc (c p.1 k) ≤ enc (c p.1 p.2) ∧ (c p.1 k = c p.1 p.2 → k < p.2)})
    (by polytime [PDec.enc_le]) fun p => by simp [sort_symm_eq_card, enc_injective.eq_iff]

@[ptime] theorem ptime_matching (hn : PTime e n) (hc : PTime e c) (hc' : PTime e c') :
    PTime e fun a => matching (c a) (c' a) :=
  (ptime_sort hn hc').permMul (ptime_sort hn hc).permInv

end AnyHardCode.Sieve
