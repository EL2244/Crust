import Mathlib
import Shared.Probability.Basic
import Shared.Probability.Entropy.MinEntropy

/-!
# Prediction advantage

Definition 9.2, and the fact that the advantage is an average under conditioning.
-/

noncomputable section

namespace SuperlinearShares

/-- The bit `b` as the sign `2b - 1`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sign_true : sign true = 1 := rfl
@[simp] theorem sign_false : sign false = -1 := rfl
@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp
@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp

theorem sign_mul_le_abs (b : Bool) (x : ℝ) : sign b * x ≤ |x| := by
  simpa [abs_mul] using le_abs_self (sign b * x)

theorem exists_sign_mul_eq_abs (x : ℝ) : ∃ b, sign b * x = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨true, by simp [abs_of_nonneg h]⟩
  · exact ⟨false, by simp [abs_of_nonpos h]⟩

variable {Ω α β : Type} (μ : Law Ω) (S : Ω → Bool) (X : Ω → α)

theorem ex_sign_mul_sign (G : Ω → Bool) :
    (μ.ex fun ω => sign (G ω) * sign (S ω)) = 2 * (μ.pr fun ω => G ω = S ω) - 1 := by
  rw [μ.ex_congr (ψ := fun ω => if G ω = S ω then 1 else -1) fun ω => by cases G ω <;> cases S ω <;> simp, μ.ex_ite]
  ring

/-- `adv(S | X)`: how much better than a coin toss the bit `S` can be guessed from `X`. -/
def advantage : ℝ := 2 * μ.guessProb S X - 1

/-- The advantage is the largest correlation of a guess with the bit. -/
theorem le_advantage (g : α → Bool) : (μ.ex fun ω => sign (g (X ω)) * sign (S ω)) ≤ advantage μ S X := by
  rw [ex_sign_mul_sign, advantage]
  linarith [μ.pr_le_guessProb S X g]

theorem exists_eq_advantage : ∃ g : α → Bool, (μ.ex fun ω => sign (g (X ω)) * sign (S ω)) = advantage μ S X := by
  obtain ⟨g, best, -⟩ := μ.exists_best_guess S X
  exact ⟨g, by rw [ex_sign_mul_sign, advantage, best]⟩

theorem advantage_le_one : advantage μ S X ≤ 1 := by
  obtain ⟨g, best⟩ := exists_eq_advantage μ S X
  exact best ▸ μ.ex_le_const fun ω => (sign_mul_le_abs _ _).trans (abs_sign _).le

theorem advantage_nonneg : 0 ≤ advantage μ S X := by
  have yes := le_advantage μ S X fun _ => true
  have no := le_advantage μ S X fun _ => false
  rw [μ.ex_const_mul] at yes no
  simp only [sign_true, sign_false] at yes no
  linarith

/-- A variable that determines `X` predicts at least as well. -/
theorem advantage_mono (Y : Ω → β) (h : ∀ ω ω', Y ω = Y ω' → X ω = X ω') : advantage μ S X ≤ advantage μ S Y := by
  classical
  obtain ⟨g, best⟩ := exists_eq_advantage μ S X
  refine le_trans (best ▸ (μ.ex_congr fun ω => ?_).le) (le_advantage μ S Y fun y => ∃ ω, Y ω = y ∧ g (X ω))
  congr 2
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨fun yes => ⟨ω, rfl, yes⟩, fun ⟨ω', same, yes⟩ => h ω' ω same ▸ yes⟩

theorem advantage_congr (Y : Ω → β) (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') : advantage μ S X = advantage μ S Y :=
  le_antisymm (advantage_mono μ S X Y fun _ _ => (h _ _).2) (advantage_mono μ S Y X fun _ _ => (h _ _).1)

/-- Equation (9.1): the advantage from `X` and `W` is the average advantage from `X` once `W` has been revealed. -/
theorem ex_advantage_cond (W : Ω → β) :
    ((μ.map W).ex fun w => advantage (μ.cond (W · = w)) S X) = advantage μ S fun ω => (X ω, W ω) := by
  apply le_antisymm
  · choose g best using fun w => exists_eq_advantage (μ.cond (W · = w)) S X
    simp only [← best]
    rw [μ.ex_ex_cond W fun w ω => sign (g w (X ω)) * sign (S ω)]
    exact le_advantage μ S (fun ω => (X ω, W ω)) fun x => g x.2 x.1
  · obtain ⟨g, best⟩ := exists_eq_advantage μ S fun ω => (X ω, W ω)
    rw [← best, ← μ.ex_ex_cond W fun w ω => sign (g (X ω, w)) * sign (S ω)]
    exact Law.ex_mono _ fun w => le_advantage _ S X fun x => g (x, w)

/-- A model in which `x` has law `π` and the signed weight of the bit is `ψ x` predicts the advantage `E |ψ|`. If the
prediction is off, then some guess does better in truth than in the model, by as much. -/
theorem exists_guess_of_advantage_sub (π : Law α) (ψ : α → ℝ) :
    ∃ g : α → Bool, |advantage μ S X - π.ex fun x => abs (ψ x)| ≤
      (μ.ex fun ω => sign (g (X ω)) * sign (S ω)) - π.ex fun x => sign (g x) * ψ x := by
  rcases le_total (π.ex fun x => |ψ x|) (advantage μ S X) with h | h
  · obtain ⟨g, best⟩ := exists_eq_advantage μ S X
    refine ⟨g, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 h), best]
    linarith [π.ex_mono fun x => sign_mul_le_abs (g x) (ψ x)]
  · choose g best using fun x => exists_sign_mul_eq_abs (ψ x)
    refine ⟨fun x => !g x, ?_⟩
    simp only [abs_of_nonpos (sub_nonpos.2 h), sign_not, neg_mul, Law.ex_neg, best]
    linarith [le_advantage μ S X g]

end SuperlinearShares
