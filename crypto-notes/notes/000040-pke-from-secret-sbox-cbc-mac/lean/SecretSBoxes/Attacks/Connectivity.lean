import SecretSBoxes.Exponents
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.GrowthTactic

/-!
# Linking all the entries

In both attacks on random messages, a lucky sample or pair of samples links one entry of the table to another. This is
the usual union bound over cuts, which shows that `N ^ (1 + ε)` random links connect all `N` entries.
-/

namespace SecretSBoxes.Attacks
open Filter Finset
variable {w : ℕ}

/-- No link leads out of the set `A`. -/
def Closed (link : Word w → Word w → Prop) (A : Finset (Word w)) : Prop := ∀ v ∈ A, ∀ v', link v v' → v' ∈ A

/-- Every word can be reached from every other. -/
def Connected (link : Word w → Word w → Prop) : Prop := ∀ A, A.Nonempty → Closed link A → A = univ

theorem Connected.mono {link link' : Word w → Word w → Prop} (h : Connected link) (more : ∀ v v', link v v' → link' v v') :
    Connected link' := fun A nonempty closed => h A nonempty fun v inside v' linked => closed v inside v' (more v v' linked)

/-- The sum of `q ^ |A|` over the nonempty sets of words is about `N q`, if that is small. -/
theorem sum_pow_card_le {q : ℝ} (nonneg : 0 ≤ q) (small : N w * q ≤ 1) :
    ∑ A ∈ univ.erase (∅ : Finset (Word w)), q ^ #A ≤ 2 * (N w * q) := by
  have binomial : ∑ A : Finset (Word w), q ^ #A = (1 + q) ^ N w := by
    simpa only [one_pow, mul_one, card_word, add_comm] using Fintype.sum_pow_mul_eq_add_pow (Word w) q 1
  rw [sum_erase_eq_sub (mem_univ _), binomial, card_empty, pow_zero]
  linarith [Real.one_add_pow_le_exp_mul (x := q) (by linarith) (N w), Real.exp_le_one_add_two_mul (by positivity) small]

/-- Random links are connected if a cut whose smaller side has `k` words is missed with probability at most
`exp (-k N ^ ε)`. -/
theorem eventually_connected {ε : ℝ} (pos : 0 < ε) : ∀ᶠ w in atTop,
    ∀ {Ω : Type} (μ : Law Ω) (link : Ω → Word w → Word w → Prop),
      (∀ A, (μ.pr fun ω => Closed (link ω) A) ≤ Real.exp (-((min #A #Aᶜ : ℕ) * (N w : ℝ) ^ ε))) →
      1 - 1 / N w ≤ μ.pr fun ω => Connected (link ω) := by
  have tiny : ∀ᶠ m : ℕ in atTop, 4 * (m * Real.exp (-(m : ℝ) ^ ε)) ≤ 1 / m := by growth
  filter_upwards [for_large_N tiny] with w small Ω μ link cut
  have := one_le_N w
  set q := Real.exp (-(N w : ℝ) ^ ε)
  -- Name each cut by its smaller side.
  have smallerSide ω (h : ¬Connected (link ω)) :
      ∃ A ∈ univ.erase ∅, #A ≤ #Aᶜ ∧ (Closed (link ω) A ∨ Closed (link ω) Aᶜ) := by
    simp only [Connected, not_forall] at h
    obtain ⟨A, nonempty, closed, proper⟩ := h
    rcases le_total #A #Aᶜ with h | h
    · exact ⟨A, by simpa using nonempty.ne_empty, h, .inl closed⟩
    · exact ⟨Aᶜ, by simpa using proper, by rwa [compl_compl], .inr (by rwa [compl_compl])⟩
  have oneCut A : (μ.pr fun ω => #A ≤ #Aᶜ ∧ (Closed (link ω) A ∨ Closed (link ω) Aᶜ)) ≤ 2 * q ^ #A := by
    by_cases h : #A ≤ #Aᶜ
    · have out := cut A
      have back := cut Aᶜ
      rw [min_eq_left h, ← mul_neg, Real.exp_nat_mul] at out
      rw [compl_compl, min_eq_right h, ← mul_neg, Real.exp_nat_mul] at back
      exact (μ.pr_le_add fun _ h => h.2).trans (by linarith)
    · rw [μ.pr_eq_zero fun _ both => h both.1]
      positivity
  have union := ((μ.pr_mono smallerSide).trans (μ.pr_exists_mem_le _ _)).trans (sum_le_sum fun A _ => oneCut A)
  rw [μ.pr_not, ← mul_sum] at union
  have : 1 / (N w : ℝ) ≤ 1 := (div_le_one (by linarith)).2 this
  linarith [sum_pow_card_le (w := w) (q := q) (by positivity) (by linarith)]

end SecretSBoxes.Attacks
