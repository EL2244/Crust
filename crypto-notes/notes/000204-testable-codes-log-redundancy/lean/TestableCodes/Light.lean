import TestableCodes.Light.Correction

/-!
# Light windows fit together (Section 6)

Suppose that a few errors explain the checks of each window. A window sees only a fragment of each error's label
(`Light/Lists.lean`). Since the windows overlap, we can follow the fragments from one window to the next, hoping to
spell out the labels in full. This could go wrong around a loop, where the fragments might come back exchanged, like the
edges of a Möbius strip. The symmetry of the labels excludes such a twist, in four steps (`Light/Extension.lean`,
`Lifts.lean`, `Copy.lean` and `NoTwist.lean`). So the fragments join into sheets (`Light/Sections.lean`), and each sheet
is close to a label (`Light/Correction.lean`). Errors at the few positions with these labels explain the word.
-/

namespace TestableCodes

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν n K D : ℕ} {δ : ℝ} {Λ : LocalCodes F r δ}
  {Z : Labels Λ ν n} {w x : Word n}

namespace LocalLists

/-- Put one error at each position `z j`. Where their labels take the values `f j`, they have the right symbols. -/
theorem Enumerates.push_eq_symbols {L : LocalLists Z K D w} {f : Fin L.size → G F ν → F} (E : L.Enumerates f)
    {z : Fin L.size → Position n} {g : G F ν} (hg : g ∈ L.full) (agree : ∀ j, f j g = Z.label (z j) g) :
    push (Z.label · g) (push z 1) = L.symbols g := by
  have bit_ext : ∀ a b : F₂, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
  refine funext fun y => bit_ext _ _ ?_
  simp only [push_push, ← agree]
  rw [push_ne_zero_iff (E.injective hg).injOn, E.symbols_iff hg]
  simp

variable [NeZero ν] (L : LocalLists Z K D w)

/-- The labels near the sheets give at most `D` errors, which have the right symbols at half of the coordinates. -/
theorem exists_errors (prime : (bits F).Prime) (large : D.factorial ≤ bits F) (η_small : 4 * (D ^ 2 * δ) ≤ 1 / 10 ^ 9)
    (small : D ^ 3 * δ ≤ 1 / 10 ^ 9) :
    ∃ x, hammingNorm x ≤ D ∧ ((unif (G F ν)).pr fun g => push (Z.label · g) x ≠ L.symbols g) ≤ 1 / 2 := by
  obtain ⟨f, E, sheet⟩ := L.exists_sheets prime large
  choose z close using fun j => (sheet j).exists_label η_small
  have few : hammingNorm (push z 1) ≤ D :=
    (hammingNorm_push_le _ _).trans (hammingNorm_le_card_fintype.trans (by simpa using L.size_le))
  refine ⟨push z 1, few, ?_⟩
  calc _ ≤ (unif (G F ν)).pr (· ∉ L.full) + (unif (G F ν)).pr fun g => ∃ j, f j g ≠ Z.label (z j) g := by
        refine Law.pr_le_add _ fun g => ?_
        contrapose!
        exact fun ⟨hg, agree⟩ => E.push_eq_symbols hg agree
    _ ≤ 4 * (D ^ 2 * δ) + L.size * (8 * 10 ^ 6 * (D ^ 2 * δ)) :=
        add_le_add L.large_full (by simpa only [Fintype.card_fin] using Law.pr_exists_le_card_mul_const _ close)
    _ ≤ 4 * (D ^ 2 * δ) + D * (8 * 10 ^ 6 * (D ^ 2 * δ)) := by
        have := Λ.δ_pos
        gcongr
        exact L.size_le
    _ ≤ 1 / 2 := by linarith

/-- Errors that have the right symbols at half of the coordinates explain the word. For if we take them away, then the
windows have lists of size `2 D` that put no symbol at these coordinates, and by Lemma 6.4 such lists are empty. -/
theorem explains_of_symbols (large : 4 * D ≤ K) (small : 4 * (D ^ 2 * δ) ≤ 1 / 300) (few : hammingNorm x ≤ D)
    (often : ((unif (G F ν)).pr fun g => push (Z.label · g) x ≠ L.symbols g) ≤ 1 / 2) : Explains (Z.checks K) x w := by
  have short (t g) : hammingNorm (L.list t g - x) ≤ 2 * D :=
    (hammingNorm_sub_le _ _).trans (by have := L.short t g; omega)
  have subtract {V y} (h : Explains V y w) : Explains V (y - x) (w - x) := by
    rwa [explains_iff, sub_sub_sub_cancel_right, ← explains_iff]
  obtain ⟨L'⟩ : Nonempty (LocalLists Z K (2 * D) (w - x)) :=
    Z.nonempty_localLists (by omega) (by push_cast; linarith) fun t g =>
      weight_le_iff.2 ⟨_, short t g, subtract (L.explains t g)⟩
  -- The new lists have their largest number of symbols at some coordinate where the errors are right.
  obtain ⟨g, full, right⟩ : ∃ g ∈ L'.full, push (Z.label · g) x = L.symbols g := by
    have most := L'.large_full
    rw [Law.pr_not] at most
    obtain ⟨g, -, full, right⟩ := Law.exists_of_pr_lt _ (E := (· ∈ L'.full)) (often.trans_lt (by linarith [L'.δ_small]))
    exact ⟨g, full, not_not.1 right⟩
  have none : L'.symbols g = 0 := by
    rw [L'.symbols_eq_push (subtract (L.explains_singleton (mem_window_self (.left 0) g))) (short ..), push_sub, right,
      symbols, sub_self]
  have passes : Explains (Z.checks K) 0 (w - x) := L'.explains_of_size_eq_zero (by rw [← full, none, hammingNorm_zero])
  simpa only [explains_iff, sub_zero] using passes

end LocalLists

/-- **Proposition 6.1.** If at most `D` errors explain the checks of each window, then at most `D` errors explain all
the checks at once. -/
theorem Labels.weight_le_of_light [NeZero ν] (Z : Labels Λ ν n) (prime : (bits F).Prime) (large : D.factorial ≤ bits F)
    (hD : 4 ≤ D) (hK : 4 * D ≤ K) (small : D ^ 3 * δ ≤ 1 / 10 ^ 9)
    (light : ∀ t g, weight (Z.localChecks K (window t g)) w ≤ D) : weight (Z.checks K) w ≤ D := by
  have η_small : 4 * (D ^ 2 * δ) ≤ 1 / 10 ^ 9 := calc
    _ ≤ D * (D ^ 2 * δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (mul_nonneg (sq_nonneg _) Λ.δ_pos.le)
    _ ≤ 1 / 10 ^ 9 := by linarith
  obtain ⟨L⟩ := Z.nonempty_localLists (by omega) (by linarith) light
  obtain ⟨x, few, often⟩ := L.exists_errors prime large η_small small
  exact weight_le_iff.2 ⟨x, few, L.explains_of_symbols hK (by linarith) few often⟩

end TestableCodes
