import LearningDnf.Labels.Terms

/-! # A useful term of a hard formula

About half of the labels are 1, so some term of the formula often holds, and such a term is short. -/

noncomputable section
namespace LearningDnf
open Pke Terms

variable {m L : ℕ}

/-- **Corollary 8.2.** If the likely terms of the hard formulas are short, then one such term of each makes them a draw. -/
theorem draw_of_labels {C : Class (2 ^ m)} (d : HardLabels C L) (pos : 0 < m) (four : 4 ≤ L)
    (formulas : ∀ ω, ∃ F, F.length ≤ 2 ^ m ∧ IsOr F (d.f ω) ∧
      ∀ T ∈ F, 1 / (8 * 2 ^ m) ≤ (law (d.point ω)).pr (Holds T) → Short (4 * m) T) :
    ∃ d' : Draw m L, ∀ B, d.Smooth B → d'.Smooth B := by
  have term (ω : d.Ω) : ∃ T : Fin (4 * m) → Name (2 ^ m), (∀ x, termValue T x = 1 → d.f ω x = 1) ∧
      ((1 / 4 ≤ (law (d.point ω)).pr fun x => d.f ω x = 1) →
        1 / (8 * 2 ^ m) ≤ (law (d.point ω)).pr fun x => termValue T x = 1) := by
    obtain ⟨F, few, or, short⟩ := formulas ω
    by_cases often : 1 / 4 ≤ (law (d.point ω)).pr fun x => d.f ω x = 1
    · obtain ⟨T, mem, likely⟩ := exists_likely_term few or m.two_pow_pos often
      rw [Nat.cast_pow, Nat.cast_ofNat] at likely
      obtain ⟨names, same⟩ := short T mem likely
      exact ⟨names, fun x h => (or x).2 ⟨T, mem, (same x).1 h⟩, fun _ => likely.trans_eq (Chance.pr_congr _ same).symm⟩
    · -- Otherwise take the constant 0.
      exact ⟨fun _ => (none, 0), fun x h => absurd ((Chance.prod_bits_eq_one _).1 h ⟨0, by omega⟩) (by simp [Name.value]),
        fun h => absurd h often⟩
  choose term never_errs likely using term
  exact ⟨⟨⟨d.Ω, d.Ξ, d.f, d.point, fun ω => let ⟨F, few, or, _⟩ := formulas ω; ⟨F, few, or⟩, d.random⟩,
    term, never_errs, (often_true d four).trans (Law.pr_mono _ likely)⟩, fun _ h => h⟩

/-- Under a smooth distribution a term with more than 4 log N literals is still rare. -/
theorem short_of_smooth {D : Law (V (2 ^ m))} (smooth : ∀ x, D.pr (· = x) ≤ (4 ^ m : ℕ) / 2 ^ 2 ^ m) (four : 4 ≤ m)
    {T : Term (2 ^ m)} (likely : 1 / (8 * 2 ^ m) ≤ D.pr (Holds T)) : Short (4 * m) T := by
  by_contra wide
  have rare := likely.trans ((pr_le_of_smooth smooth _).trans
    (mul_le_mul_of_nonneg_left (rare_of_not_short wide) (Nat.cast_nonneg _)))
  have large : (16 : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.pow_le_pow_right two_pos four
  have : ((4 ^ m : ℕ) : ℝ) * (1 / 2 ^ (4 * m)) = 1 / (2 ^ m * 2 ^ m) := by
    rw [show 4 ^ m = 2 ^ m * 2 ^ m from Nat.mul_pow 2 2 m, mul_comm 4, pow_mul]
    push_cast
    field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)] at rare
  nlinarith

end LearningDnf
