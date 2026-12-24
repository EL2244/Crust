import WordEquations.Background.Words

/-!
# Half of the system

The six equations (3.2) fall into two halves, which are exchanged by the reflection that swaps A with B and the index 2
with the index 3. This file has what the proof of Lemma 3.3 says about one half. The words have the paper's names.
-/

namespace WordEquations

variable {α : Type} {A₁ A₂ A₃ B₂ B₃ L₁ L₂ R₁ V₃ : List α} {a₃ : α}

/-- Three of the six equations, when the first border is longer than the third. -/
structure Half (A₁ A₂ A₃ B₂ B₃ L₁ L₂ R₁ R₃ : List α) : Prop where
  first : A₁ ++ R₁ = L₂ ++ A₂
  second : A₃ ++ R₃ = L₁ ++ A₁
  third : B₃ ++ R₃ = L₂ ++ B₂
  lengths : B₃.length < A₁.length ∧ A₁.length ≤ L₂.length

namespace Half

variable (h : Half A₁ A₂ A₃ B₂ B₃ L₁ L₂ R₁ (a₃ :: V₃))
include h

/-- B₃ is a prefix of A₁, which is a prefix of L₂. The pieces between them are a₃C and M. -/
theorem factor : ∃ C M, A₁ = B₃ ++ a₃ :: C ∧ L₂ = A₁ ++ M ∧ R₁ = M ++ A₂ ∧ V₃ = C ++ (M ++ B₂) := by
  obtain ⟨M, hL, hR⟩ := levi h.first h.lengths.2
  have third : (B₃ ++ [a₃]) ++ V₃ = A₁ ++ (M ++ B₂) := by simpa [hL] using h.third
  obtain ⟨C, hA, hV⟩ := levi third (by have := h.lengths; simp; omega)
  exact ⟨C, M, by simpa using hA, hL, hR, hV⟩

/-- If t = ℓ₂ + ℓ₃ − ℓ₁ is not negative, then the letter of B₂ in position t is a₃. -/
theorem letter {t : ℕ} (ht : t + A₁.length = B₂.length + B₃.length) : B₂[t]? = some a₃ := by
  obtain ⟨C, M, rfl, rfl, rfl, rfl⟩ := h.factor
  -- Both a₃C and B₂ are suffixes of the word in the second equation.
  obtain ⟨T, rfl⟩ : a₃ :: C <:+ B₂ :=
    List.suffix_of_suffix_length_le (l₃ := L₁ ++ (B₃ ++ a₃ :: C)) ⟨L₁ ++ B₃, by simp⟩
      ⟨A₃ ++ a₃ :: C ++ M, by simpa using h.second⟩ (by simp at ht ⊢; omega)
  obtain rfl : t = T.length := by simp at ht; omega
  simp

/-- If ℓ₁ ≥ p₁, then the three equations still hold when the last p₁ letters of A₁, L₂ and R₃ are deleted. Both sides of
the third equation become A₁. -/
theorem shorten (long : L₂.length + B₂.length ≤ 2 * A₁.length) :
    ∃ A₁' L₂' V₃', A₁' ++ R₁ = L₂' ++ A₂ ∧ A₃ ++ a₃ :: V₃' = L₁ ++ A₁' ∧ B₃ ++ a₃ :: V₃' = L₂' ++ B₂ ∧
      L₂'.length + B₂.length = A₁.length ∧ A₁'.length + L₂.length = A₁.length + L₂'.length := by
  obtain ⟨C, M, hA, rfl, rfl, rfl⟩ := h.factor
  -- Both M B₂ and A₁ are suffixes of the word in the second equation.
  obtain ⟨A₁', rfl⟩ : M ++ B₂ <:+ A₁ :=
    List.suffix_of_suffix_length_le (l₃ := L₁ ++ A₁) ⟨A₃ ++ a₃ :: C, by simpa using h.second⟩ ⟨L₁, rfl⟩
      (by simp at long ⊢; omega)
  refine ⟨A₁', A₁' ++ M, C, by simp, ?_, by simp [hA], by simp; omega, by simp; omega⟩
  exact List.append_cancel_right (bs := M ++ B₂) (by simpa using h.second)

end Half

end WordEquations
