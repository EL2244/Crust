import AffineExtractors.Rank

/-!
# Two examples of Section 2

They test the definition of `ρ` against a value that was computed by hand, and show the method in its simplest case.
-/

namespace AffineExtractors

open Finset MvPolynomial

/-- Multiplication by `y₀y₁ + y₂y₃` has rank 6 on a space of dimension 16. -/
theorem rank_example : ρ (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) 𝔽₂) = 6 / 16 := by
  have bit := IsCoin.var (σ := Fin 4) (𝕃 := 𝔽₂)
  have left := (bit 0).mul (bit 1) (by simp)
  have right := (bit 2).mul (bit 3) (by simp)
  have := ρ_add (left.disjoint_vars right (by simp)) left.no_constant right.no_constant
  rw [ρ_mul ((bit 0).disjoint_vars (bit 1) (by simp)), ρ_mul ((bit 2).disjoint_vars (bit 3) (by simp))] at this
  simp only [ρ_X] at this
  linarith

/-- The polynomial (2.1), on a circle of `4t` bits. The sum of the products of three neighbours is at least as balanced
as the XOR of `t` coins of bias `3/4`, even after any quadratic polynomial is added to it. -/
theorem circle_example (t : ℕ) [NeZero t] :
    Uncorrelated (unif (BitString (4 * t))) 2 ((3 / 4) ^ t) fun x => ∑ i, x i * x (i + 1) * x (i + 2) := by
  let term (i : Fin (4 * t)) : MvPolynomial (Fin (4 * t)) 𝔽₂ := X i * X (i + 1) * X (i + 2)
  have next (i : Fin (4 * t)) :
      ((i + 1).val = i + 1 ∨ (i + 1).val + 4 * t = i + 1) ∧ ((i + 2).val = i + 2 ∨ (i + 2).val + 4 * t = i + 2) := by
    have := NeZero.pos t
    have one : (1 : Fin (4 * t)).val = 1 := Nat.mod_eq_of_lt (show 1 < 4 * t by omega)
    have two : (2 : Fin (4 * t)).val = 2 := Nat.mod_eq_of_lt (show 2 < 4 * t by omega)
    rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite, one, two]
    split_ifs <;> omega
  -- Setting every fourth variable to zero leaves every fourth term.
  let slice (i : Fin (4 * t)) : MvPolynomial (Fin (4 * t)) 𝔽₂ := if i.val % 4 = 3 then 0 else X i
  obtain ⟨start, val⟩ : ∃ start : Fin t → Fin (4 * t), ∀ j, (start j).val = 4 * j :=
    ⟨fun j => ⟨4 * j, by omega⟩, fun _ => rfl⟩
  have sliced (i) : bind₁ slice (term i) = if i.val % 4 = 0 then term i else 0 := by
    have := next i
    simp only [term, map_mul, bind₁_X_right, slice]
    split_ifs <;> first | omega | simp
  have survivors : ∑ j, term (start j) = bind₁ slice (∑ i, term i) := by
    simp only [map_sum, sliced, ← sum_filter]
    exact sum_bij (fun j _ => start j) (by simp [val]) (by simp [Fin.ext_iff, val])
      (fun i hi => ⟨⟨i / 4, by omega⟩, mem_univ _, Fin.ext <| (val _).trans <|
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (mem_filter.1 hi).2)⟩) fun _ _ => rfl
  -- These terms have no variable in common, so they are independent coins.
  have product (j : Fin t) : IsCoin {i : Fin (4 * t) | i.val / 4 = j.val} (1 / 8) (term (start j)) := by
    have := next (start j)
    have := val j
    refine (((IsCoin.var _).mul (.var _) ?_).mul (.var _) ?_).mono (fun i => ?_) (by norm_num) <;>
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff] <;> omega
  have coins := (IsCoin.sum (I := univ) (fun j _ => product j)
    fun _ _ _ _ _ h h' => Fin.ext (Eq.trans (Eq.symm h) h')).le_rank
  rw [survivors, card_univ, Fintype.card_fin, show (1 - 2 * (1 / 8) : ℝ) = 3 / 4 by norm_num] at coins
  -- One slice is enough.
  have whole := ρ_bind₁_le (slice := slice) (fun i => by unfold slice; split_ifs <;> simp) (∑ i, term i)
  have form : (∑ i, term i).IsHomogeneous (2 + 1) :=
    .sum _ _ _ fun i _ => ((isHomogeneous_X 𝔽₂ _).mul (isHomogeneous_X 𝔽₂ _)).mul (isHomogeneous_X 𝔽₂ _)
  simpa only [term, map_sum, map_mul, eval_X] using uncorrelated_of_form form (ε := (3 / 4) ^ t) (by linarith)

end AffineExtractors
