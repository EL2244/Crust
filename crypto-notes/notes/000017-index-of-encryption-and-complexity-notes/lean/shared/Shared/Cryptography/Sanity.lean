import Shared.Cryptography.Efficient
import Shared.Cryptography.Monotonic

/-! # Checks on the definitions

The obvious non-examples fail, and security against circuits implies security against algorithms. -/

noncomputable section
namespace Cryptography
open Complexity Filter

variable {X Y PK SK C : Type} [Bits X] [Bits Y] [Bits PK] [Bits C] {S : ℕ} {ε : ℝ}

/-- A function that a small circuit inverts, such as the identity or a constant, is not one-way. -/
theorem OneWay.one_le [Finite X] [Nonempty X] {f : X → Y} {g : Y → X} (h : OneWay f S ε) (circ : HasCirc g S)
    (inverts : ∀ x, f (g (f x)) = f x) : 1 ≤ ε := by
  simpa [inverts] using h g circ

/-- Guessing succeeds sometimes, so no function is one-way beyond the length of its input. -/
theorem OneWay.inv_card_le [Fintype X] [Nonempty X] {f : X → Y} (h : OneWay f S ε) : 1 / Fintype.card X ≤ ε := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [← pr_unif_eq x₀]
  exact le_trans (Law.pr_mono _ fun x eq => congrArg f eq.symm) (h (fun _ => x₀) (IsProj.const x₀).hasCirc)

/-- A scheme hides nothing if a small circuit reads the message from the public key and the ciphertext. -/
theorem Encryption.Hides.one_le {E : Encryption PK SK F2 C} {D : PK × C → F2} (h : E.Hides S ε) (circ : HasCirc D S)
    (reads : ∀ m, (E.view fun _ => m).map D = .pure m) : 1 ≤ ε := by
  have gap : |((E.view fun _ => 1).map D).pr (· = 1) - ((E.view fun _ => 0).map D).pr (· = 1)| ≤ ε := h 1 0 D circ
  rw [reads, reads] at gap
  simpa [Law.pr_eq] using gap

/-- An inverse polynomial is not negligible. -/
theorem not_negligible_inv_pow (c : ℕ) : ¬Negligible fun n => 1 / (n : ℝ) ^ c := fun h => by
  obtain ⟨n, le, large⟩ := ((h.abs_le_inv_pow (c + 1)).and (eventually_gt_atTop 1)).exists
  have large : (1 : ℝ) < n := by exact_mod_cast large
  exact absurd ((le_abs_self _).trans le)
    (not_le.2 (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ large c.lt_succ_self)))

/-- A function that is one-way against circuits is one-way against algorithms. -/
theorem uniformlyOneWay_of_polynomially {a b : ℕ → ℕ} {f : ∀ n, Str (a n) → Str (b n)} (ha : PolyTime a) (hb : PolyTime b)
    (h : Polynomially fun n => OneWay (f n)) : UniformlyOneWay f := fun A hA => by
  have ha := ha.ptime
  have hb := hb.ptime
  obtain ⟨s, hs, circ⟩ := hA.hasRandomCirc
  refine negligible_iff.2 (h.of_reduces (.linear (by monotonic) (monotonic_le _) (.const 0) hs (.const 1)
    (.of_forall fun n S ε _ secure => ?_)))
  obtain ⟨r, -, g, hg, eq⟩ := circ n
  rw [abs_of_nonneg (Law.const_le_ex _ fun _ => Law.pr_nonneg _ _), Nat.cast_one, one_mul]
  simp only [eq]
  refine le_trans (Law.ex_comm (unif (Str (a n))) (unif (Str r)) _).le (Law.ex_le_const _ fun ρ => ?_)
  exact secure (fun y => g (y, ρ)) ((hg.comp_proj (by fun_prop)).mono (Nat.le_add_left ..))

end Cryptography
