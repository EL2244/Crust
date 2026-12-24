import WordEquations.Squares
import WordEquations.Background.Substitution

/-!
# The paper's examples

These are not part of the proof. They test that the definitions mean what they should.
-/

namespace WordEquations

/-! ## The opening example -/

/-- The equation abX = Xab. -/
def opening : WordEquation Char := ⟨[letter 'a', letter 'b', var 0], [var 0, letter 'a', letter 'b']⟩

/-- This equation is regular, and XX = Y is not. -/
theorem regular_examples : opening.IsRegular ∧ ¬(⟨[var 0, var 0], [var 1]⟩ : WordEquation Char).IsRegular := by
  unfold WordEquation.IsRegular
  decide

/-- Its solutions are the powers of ab. -/
theorem opening_solutions (σ : ℕ → List Char) :
    opening.IsSolution σ ↔ ∃ k, σ 0 = (List.replicate k ['a', 'b']).flatten := by
  simp only [opening, WordEquation.IsSolution, substitute_letter, substitute_var, substitute_nil, List.append_nil]
  refine ⟨power _, fun ⟨k, hk⟩ => ?_⟩
  simpa [hk] using
    congrArg List.flatten (List.replicate_succ.symm.trans (List.replicate_succ' (n := k) (a := ['a', 'b'])))
where
  power : ∀ X : List Char, 'a' :: 'b' :: X = X ++ ['a', 'b'] → ∃ k, X = (List.replicate k ['a', 'b']).flatten
    | [], _ => ⟨0, rfl⟩
    | [_], h => by simp at h
    | c :: d :: X, h => by
      obtain ⟨rfl, rfl, h⟩ : 'a' = c ∧ 'b' = d ∧ c :: d :: X = X ++ ['a', 'b'] := by simpa using h
      obtain ⟨k, rfl⟩ := power X h
      exact ⟨k + 1, rfl⟩

/-- With the constraint |X| = 2|Y| + c, it is solvable exactly when `c` is even. The paper has `c = 1`. -/
theorem opening_with_constraint (c : ℕ) :
    (∃ σ, ConstrainedEquation.IsSolution ⟨opening, [⟨[(-1, 0), (2, 1)], c⟩]⟩ σ) ↔ 2 ∣ c := by
  simp only [ConstrainedEquation.IsSolution, opening_solutions]
  constructor
  · rintro ⟨σ, ⟨k, hk⟩, constraint⟩
    simp [hk] at constraint
    omega
  · rintro ⟨k, rfl⟩
    exact ⟨fun n => if n = 0 then (List.replicate k ['a', 'b']).flatten else [], ⟨k, rfl⟩, by simp; omega⟩

/-- The variable Y of that constraint is not in the equation. This adds no power: any variables can be added to a
regular equation, without changing its solutions. -/
theorem exists_padded {α : Type} {E : WordEquation α} (regular : E.IsRegular) (l : List ℕ) :
    ∃ F : WordEquation α, F.IsRegular ∧ (∀ σ, F.IsSolution σ ↔ E.IsSolution σ) ∧ l ⊆ F.variables := by
  induction l with
  | nil => exact ⟨E, regular, fun _ => .rfl, List.nil_subset _⟩
  | cons n l ih =>
    obtain ⟨F, regular, same, occur⟩ := ih
    by_cases old : n ∈ F.variables
    · exact ⟨F, regular, same, List.cons_subset.2 ⟨old, occur⟩⟩
    · refine ⟨⟨var n :: F.left, var n :: F.right⟩, ?_, fun σ => (List.append_right_inj (σ n)).trans (same σ), ?_⟩ <;>
        grind [WordEquation.IsRegular, WordEquation.variables, occurrences_var]

/-! ## Section 2 -/

/-- For u = 10, the four divisibility conditions allow v = 100, 8680, 17260, … -/
theorem candidates_for_ten (v : ℤ) : (∀ j : ℕ, j < 4 → 10 + (j : ℤ) ∣ v + j * 10) ↔ 8580 ∣ v - 100 := by
  refine ⟨fun h => ?_, fun _ j _ => by interval_cases j <;> omega⟩
  have : 17160 ∣ 6 * (v - 100) := product_dvd_of_four_conditions h
  have : 12 ∣ v + 20 := h 2 (by omega)
  omega

/-- The upper word of Figure 1 realizes (17, 9, 5) with m = 2. -/
theorem figure_one : Realizes "abacabaaabacababacabaaabacaba".toList 2 ![17, 9, 5] :=
  ⟨by decide, !['b', 'a', 'c'], by decide, fun
    | 0 => ⟨"abacabaaabacaba".toList, by decide⟩
    | 1 => ⟨"abacaba".toList, by decide⟩
    | 2 => ⟨"aba".toList, by decide⟩⟩

/-- The subtraction step for a single word: its longest border is a word of the same kind. The new border is the overlap
of the two copies of the longest one. -/
theorem Realizes.subtract {α : Type} {W : List α} {m x y z : ℤ} (h : Realizes W m ![x, y, z]) (hm : 1 ≤ m)
    (large : m ≤ x - y - z) : ∃ U, U <+: W ∧ U <:+ W ∧ Realizes U m ![y, z, x - y - z] := by
  obtain ⟨total, a, distinct, borders⟩ := h
  obtain ⟨U, length, suffix, next⟩ := borders 0
  have pre : U <+: W := (List.prefix_append ..).trans next
  have shorter {ℓ : ℤ} {b : α} : HasBorder W ℓ b → ℓ < U.length → HasBorder U ℓ b := fun ⟨V, hV, s, p⟩ lt =>
    ⟨V, hV, List.suffix_of_suffix_length_le s suffix (by omega), List.prefix_of_prefix_length_le p pre (by simp; omega)⟩
  have ⟨_, l₁, _⟩ := borders 1
  have ⟨_, l₂, _⟩ := borders 2
  simp only [Matrix.cons_val] at total length l₁ l₂
  refine ⟨U, pre, suffix, by simp; omega, fun i => a (i + 1), distinct.comp (add_left_injective 1), fun
    | 0 => shorter (borders 1) (by simp; omega)
    | 1 => shorter (borders 2) (by simp; omega)
    | 2 => ?_⟩
  obtain ⟨L, rfl⟩ := suffix
  obtain ⟨V, hV⟩ := next
  rw [List.length_append] at total
  obtain ⟨O, hL, hO⟩ := levi (show L ++ U = U ++ a 0 :: V by simpa using hV.symm) (by omega)
  have : U.length = L.length + O.length := by rw [hL, List.length_append]
  exact ⟨O, by simp; omega, ⟨L, hL.symm⟩, V, by simpa using hO.symm⟩

/-- Three large numbers of similar size are forbidden. -/
theorem forbidden_example : ¬Admissible 2 ![12, 11, 10] := fun h => absurd h.one_dominates (by decide)

/-- The horn is infinitely long: for m = 2, three linked words exist for all of (7, 4, 2), (13, 7, 4), (24, 13, 7), … -/
theorem tribonacci_triples (k : ℕ) :
    Linked (fun P => ∃ W : List (Fin 3), Realizes W 2 P) (S.symm^[k] ![7, 4, 2]) := by
  have ⟨h₀, h₁, h₂⟩ : Linked (Nested 2) (S^[k] (S.symm^[k] ![7, 4, 2])) := by
    rw [Function.LeftInverse.iterate S.apply_symm_apply]
    simp [Linked, Nested, link₁_eq, link₂_eq]
  rw [link₁_commute.iterate_right k] at h₁
  rw [link₂_commute.iterate_right k] at h₂
  exact ⟨realized_of_nested_iterate h₀, realized_of_nested_iterate h₁, realized_of_nested_iterate h₂⟩

end WordEquations
