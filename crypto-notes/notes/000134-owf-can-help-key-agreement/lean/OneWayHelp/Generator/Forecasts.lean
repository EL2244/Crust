import Shared.Cryptography.Definitions.Attackers
import Shared.Probability.Uniform

/-!
# Forecasts of a bit, and the hybrid argument

A *forecast* of a bit is an integer between `-M` and `M`. Its sign is a guess at the bit, and its absolute value says
how confident the guess is.
-/

noncomputable section
namespace OneWayHelp.Generator
open Complexity Finset Function

/-- A bit as `±1`. -/
def sign (b : F2) : ℤ := if b = 1 then 1 else -1

/-- The bit that a forecast favours. -/
def guess (k : ℤ) : F2 := if 0 ≤ k then 1 else 0

theorem sign_cases (b : F2) : sign b = 1 ∨ sign b = -1 := ite_eq_or_eq ..

theorem toInt_cases : ∀ b : Bool, b.toInt = 1 ∨ b.toInt = 0 := by decide

theorem sign_mul_sign (a b : F2) : (sign a * sign b : ℝ) = if a = b then 1 else -1 := by
  have : ∀ a b : F2, sign a * sign b = if a = b then 1 else -1 := by unfold sign; decide
  rw [← Int.cast_mul, this]
  split_ifs <;> simp

theorem sign_guess_mul (k : ℤ) : (sign (guess k) * k : ℝ) = k.natAbs := by
  have : sign (guess k) * k = k.natAbs := by
    by_cases h : 0 ≤ k
    · rw [guess, ite_eq_left h, sign, ite_eq_left rfl]; omega
    · rw [guess, ite_eq_right h, sign, ite_eq_right (by decide)]; omega
  rw [← Int.cast_mul, this, Int.cast_natCast]

theorem ex_toInt {X : Type} (μ : Law X) (D : X → Bool) :
    (μ.ex fun x => (D x).toInt) = μ.pr fun x => D x = true := by
  rw [Law.pr_eq]
  exact μ.ex_congr fun x => by cases D x <;> simp

variable {M : ℕ}

/-- A bit drawn as the forecast `k` says: the guess with probability `|k| / M`, and otherwise the fresh bit `u`. -/
def simulate (k : ℤ) (level : Fin M) (u : F2) : F2 := if k.natAbs ≤ level.val then u else guess k

variable [NeZero M]

theorem pr_le_level {k : ℕ} (h : k ≤ M) : ((unif (Fin M)).pr fun level => k ≤ level.val) = 1 - k / M := by
  have below : ((unif (Fin M)).pr fun level => level.val < k) = k / M := by
    rw [pr_unif, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right h]
  rw [← below, ← Law.pr_not]
  exact Law.pr_congr _ fun _ => not_lt.symm

/-- Replacing a simulated bit by the true one changes a function by its slope times the error of the forecast. -/
theorem slope_mul_error {k : ℤ} (h : k.natAbs ≤ M) (φ : F2 → ℝ) (b : F2) :
    (φ 1 - φ 0) * (M * sign b - k) =
      2 * M * (unif (Fin M)).ex fun level => (unif F2).ex fun u => φ b - φ (simulate k level u) := by
  have pos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have affine (b : F2) : φ b = (φ 0 + φ 1) / 2 + sign b * (φ 1 - φ 0) / 2 := by
    obtain rfl | rfl := (by decide : ∀ b : F2, b = 0 ∨ b = 1) b
    · rw [sign, ite_eq_right (by decide)]; push_cast; ring
    · rw [sign, ite_eq_left rfl]; push_cast; ring
  have inner (level : Fin M) : ((unif F2).ex fun u => φ b - φ (simulate k level u)) =
      if k.natAbs ≤ level.val then φ b - (φ 0 + φ 1) / 2 else φ b - φ (guess k) := by
    unfold simulate
    split_ifs
    · rw [ex_unif_F2]; ring
    · exact Law.ex_const ..
  rw [Law.ex_congr _ inner, Law.ex_ite, pr_le_level h, affine b, affine (guess k), ← sign_guess_mul]
  obtain e | e := sign_cases (guess k) <;> rw [e] <;> push_cast <;> field_simp <;> ring

/-! ## The hybrid argument -/

variable {I S X : Type} {t : ℕ}

/-- The entries of `x` whose rank is below `k`, and those of `y` elsewhere. -/
def splice (rank : I ≃ Fin t) (k : ℕ) (x y : I → X) : I → X := fun p => if (rank p).val < k then x p else y p

theorem sum_fin_sub (H : ℕ → ℝ) (N : ℕ) : ∑ i : Fin N, (H (i + 1) - H i) = H N - H 0 :=
  (Fin.sum_univ_eq_sum_range (fun k => H (k + 1) - H k) N).trans (sum_range_sub H N)

/-- One entry of a uniform table may be drawn afresh. -/
theorem ex_unif_update [Finite I] [DecidableEq I] [Finite S] [Nonempty S] (p : I) (φ : (I → S) → ℝ) :
    (unif (I → S)).ex φ = (unif (I → S)).ex fun s => (unif S).ex fun a => φ (update s p a) := by
  rw [unif_fun]
  exact Law.ex_pi_update _ p φ

/-- Independent entries are exchanged one at a time. -/
theorem hybrid_sum [Fintype I] [DecidableEq I] [Finite S] [Nonempty S] (rank : I ≃ Fin t) (g : (I → X) → ℝ)
    (x y : I → S → X) :
    ((unif (I → S)).ex fun s => g fun p => x p (s p)) - ((unif (I → S)).ex fun s => g fun p => y p (s p)) =
      (unif (I → S)).ex fun s => ∑ p, (unif S).ex fun a =>
        g (update (splice rank (rank p) (fun p => x p (s p)) fun p => y p (s p)) p (x p a)) -
          g (update (splice rank (rank p) (fun p => x p (s p)) fun p => y p (s p)) p (y p a)) := by
  let H (k : ℕ) : ℝ := (unif (I → S)).ex fun s => g (splice rank k (fun p => x p (s p)) fun p => y p (s p))
  have total : H t - H 0 = ∑ p, (H (rank p + 1) - H (rank p)) :=
    ((rank.sum_comp fun k : Fin t => H (k + 1) - H k).trans (sum_fin_sub H t)).symm
  rw [Law.ex_sum]
  refine Eq.trans ?_ (total.trans (sum_congr rfl fun p _ => ?_))
  · exact congrArg₂ _ (Law.ex_congr _ fun s => congrArg g (funext fun p => (ite_eq_left (rank p).2).symm))
      (Law.ex_congr _ fun s => congrArg g (funext fun p => (ite_eq_right (Nat.not_lt_zero _)).symm))
  simp only [Law.ex_sub]
  refine congrArg₂ _ ((ex_unif_update p _).trans ?_) ((ex_unif_update p _).trans ?_)
  all_goals
    refine Law.ex_congr _ fun s => Law.ex_congr _ fun a => congrArg g (funext fun q => ?_)
    obtain rfl | ne := eq_or_ne q p
    · simp [splice]
    · have : (rank q).val ≠ (rank p).val := fun e => ne (rank.injective (Fin.ext e))
      simp only [splice, update_of_ne ne] <;> exact if_congr (by omega) rfl rfl

end OneWayHelp.Generator
