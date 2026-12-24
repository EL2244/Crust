import LowDegreeSharing.Statements
import LowDegreeSharing.Tightness.MiddleLayers
import LowDegreeSharing.Tightness.Slices
import LowDegreeSharing.Tightness.Perfect

/-!
# The exponent is tight for linear and quadratic dealers

The paper cites the matching schemes. Here they are constructed, in two steps. In almost every access structure, no
unauthorized coalition is much larger than an authorized one (`Tightness/MiddleLayers`), and every access structure with
that property has a short scheme (`Tightness/Slices`).
-/

namespace LowDegreeSharing

open Filter Finset Real

/-- An access structure has a short scheme if no unauthorized coalition is much larger than an authorized one. This is
`Separable.of_close_sizes`, with blocks of a large constant size. -/
theorem exists_scheme_of_close_sizes {d : ℕ} (hd : d = 1 ∨ d = 2) {η : ℝ} (pos : 0 < η) :
    ∃ θ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ Γ : AccessStructure n,
      (∀ A B, Γ.Authorizes A → ¬Γ.Authorizes B → #B ≤ #A + θ * n) →
        ∃ P : Scheme n, P.IsJointlyPolynomial (ZMod 2) d ∧ P.Realizes Γ 0 0 ∧ P.size ≤ 2 ^ (n / (d + 1) + η * n : ℝ) := by
  obtain ⟨w, wpos, wide⟩ := ((eventually_gt_atTop 0).and
    (show ∀ᶠ w : ℕ in atTop, logb 2 (w + 1) ≤ η / 8 * w by growth)).exists
  obtain ⟨θ, θpos, hθ⟩ : ∃ θ > 0, θ * w = η / 4 := ⟨η / 4 / w, by positivity, by field_simp⟩
  refine ⟨θ, θpos, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    show ∀ᶠ n : ℕ in atTop, logb 2 (n * (18 * (n + 1))) + (2 * w + η / 4 * ((d + 1) * w)) ≤ η / 2 * n by growth]
    with n npos large Γ close
  obtain ⟨b, room, snug⟩ : ∃ b, n ≤ (d + 1) * b * w ∧ (d + 1) * b * w ≤ n + (d + 1) * w :=
    ⟨n / ((d + 1) * w) + 1, by linarith [Nat.lt_mul_div_succ n (Nat.mul_pos d.succ_pos wpos), Nat.succ_eq_add_one d],
      by linarith [Nat.mul_div_le n ((d + 1) * w)]⟩
  set k := ⌈θ * n⌉₊
  obtain ⟨P, polynomial, realizes, size⟩ := Separable.exists_scheme (Γ := Γ) <|
    .of_close_sizes (b := b) (w := w) (k := k) hd (Nat.ceil_pos.2 (by positivity)) (by simpa using room) fun A hA B hB =>
      ⟨mt (Γ.mono · hA) hB, by exact_mod_cast (close A B hA hB).trans (add_le_add le_rfl (Nat.le_ceil _))⟩
  refine ⟨P, polynomial, realizes, size.trans ?_⟩
  have snug : ((d + 1) * b * w : ℝ) ≤ n + (d + 1) * w := mod_cast snug
  have parts : (b * w - w : ℝ) ≤ n / (d + 1) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have exceptions : (k * w : ℝ) ≤ η / 4 * n + w := by
    rw [← hθ]
    linarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ θ * n)).le w.cast_nonneg]
  have profiles := mul_le_mul_of_nonneg_left wide (by positivity : (0 : ℝ) ≤ (d + 1) * b)
  calc _ = (2 : ℝ) ^ ((b * w : ℕ) + (k * w : ℕ) + (2 * ((d + 1) * b) : ℕ) * logb 2 (w + 1) +
        logb 2 (n * (18 * (n + 1)))) := by
        simp only [rpow_add two_pos]
        rw [two_rpow_mul_logb (by positivity), two_rpow_logb (by positivity)]
        simp only [rpow_natCast, Fintype.card_fin]
        push_cast
        ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [mul_le_mul_of_nonneg_left snug pos.le])

/-- **Almost every access structure has a scheme that meets the lower bound.** -/
theorem exponent_is_tight : ExponentIsTight := fun _ hd _ pos =>
  have ⟨_, θpos, schemes⟩ := exists_scheme_of_close_sizes hd pos
  (almostAll_close_sizes θpos).mono schemes

/-- Split the secret among the members of each authorized coalition. -/
theorem linear_schemes_exist : LinearSchemesExist := fun _ Γ =>
  have separable := Separable.any (Yes := {A | Γ.Authorizes A}) (No := {B | ¬Γ.Authorizes B})
    (fun X : {X // Γ.Authorizes X} => {A | X.1 ⊆ A}) (fun A hA => ⟨⟨A, hA⟩, subset_refl A⟩)
    fun X => (Separable.allOf X.1).mono subset_rfl fun _ => mt (Γ.mono · X.2)
  separable.exists_scheme.imp fun _ h => ⟨h.1, h.2.1⟩

end LowDegreeSharing
