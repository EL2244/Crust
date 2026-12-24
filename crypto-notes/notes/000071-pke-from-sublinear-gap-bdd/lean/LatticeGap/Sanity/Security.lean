import LatticeGap.Scheme.Correct
import Shared.Cryptography.Efficient
import Shared.Cryptography.Levels
import Shared.Probability.Conditioning
/-! # Checks on the notion of security -/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter Real

/-- The scheme that sends its bit in the clear. -/
def inTheClear : Encryption Unit Unit F2 F2 := ⟨.pure ((), ()), fun _ m => .pure m, fun _ c => some c⟩

/-- **A broken scheme is not secure.** -/
theorem not_isSecure_inTheClear : ¬ IsSecure fun _ => inTheClear := fun secure => by
  have small := negligible_def.1 (secure (fun _ v => .pure v.2) (by efficient)) 1
  obtain ⟨n, le, large⟩ := (small.and (eventually_gt_atTop 1)).exists
  have one : (1 : ℝ) ≤ 1 / n := by simpa [advantage, Encryption.view, inTheClear, Law.pr_pure] using le
  exact one.not_gt ((div_lt_one (by positivity)).2 (mod_cast large))

/-- A test with unlimited time draws a secret key that fits the public key, and decrypts. -/
theorem exists_advantage_of_correct {PK SK C : Type} {E : Encryption PK SK F2 C} {δ : ℝ} (correct : E.Correct δ) :
    ∃ D, 1 - 2 * δ ≤ advantage D (E.view fun _ => 0) (E.view fun _ => 1) := by
  classical
  let D (v : PK × C) : Law F2 := (E.gen.cond (·.1 = v.1)).map fun k => if E.dec k.2 v.2 = some 1 then 1 else 0
  have accepts (m : F2) : ((E.view fun _ => m).bind D).pr (· = 1) =
      E.gen.ex fun k => (E.enc k.1 m).pr (E.dec k.2 · = some 1) := by
    rw [← E.gen.ex_ex_cond Prod.fst fun key k => (E.enc key m).pr (E.dec k.2 · = some 1)]
    simp only [Encryption.view, D, Law.pr_eq, Law.ex_bind, Law.ex_map]
    exact Law.ex_congr _ fun k => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => by simp)
  have zero : (E.gen.ex fun k => (E.enc k.1 0).pr (E.dec k.2 · = some 1)) ≤ δ :=
    le_trans (Law.ex_mono _ fun k => Law.pr_mono _ fun c h => by simp [h]) (correct 0)
  have one := correct 1
  simp only [Encryption.error, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const] at one
  refine ⟨D, le_trans ?_ (neg_le_abs _)⟩
  rw [accepts, accepts]
  linarith

/-- **The reduction's oracle exists.** The encryptions of 0 and of 1 are far apart, so the scheme's security is a matter
of computation alone. -/
theorem exists_distinguisher : ∀ᶠ n : ℕ in atTop, ∀ (P : PrimeChoice) (ℓ : ℕ),
    ∃ D, 1 - 2 * exp (-ℓ / 8) ≤ advantage D (view P n ℓ 0) (view P n ℓ 1) :=
  scheme_is_correct.mono fun _ correct P ℓ => exists_advantage_of_correct (correct P ℓ)

end LatticeGap
