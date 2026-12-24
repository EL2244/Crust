import WalkingOut.Machines
import WalkingOut.SearchToDecision
import WalkingOut.Security.Asymptotics
import Shared.Cryptography.PublicKey.Guessing

/-!
# Key agreement from code equivalence (Theorem 1.1)

If the mask is hard to find, then masks hide (`masks_hide`). If masks hide, the walk is secure (`walk_is_secure`). It is
correct in any case (`walk_is_correct`), and two machines can carry it out (`walk_runs_in_polynomial_time`).
-/

namespace WalkingOut
open Complexity Cryptography

/-- A key bit that cannot be guessed looks uniform, which is the library's notion of security. -/
theorem Secure.looks_uniform {A B M : Type} [Bits M] {P : Protocol A B M F2} {S : ℕ} {ε : ℝ}
    (secure : Secure (execution P) (S + 1) ε) : P.Secure S ε :=
  have same : ∀ x y : F2, x = y ↔ F2.toBool x = F2.toBool y := by decide
  Unpredictable.looks_uniform fun _ size =>
    (P.session.pr_congr fun _ => same _ _).trans_le (secure _ size.toBool)

/-- **The walk is correct and secure** if the mask is hard to find. -/
theorem security_under_search : Statements.SecurityUnderSearch := fun F _ _ _ _ field hard =>
  ⟨walk_is_correct F, walk_is_secure F field (masks_hide field hard)⟩

/-- **Theorem 1.1, with its protocol.** -/
theorem key_agreement_by_the_walk : Statements.KeyAgreementByTheWalk := by
  intro F _ _ _ _ field hard
  obtain ⟨correct, secure⟩ := security_under_search F field hard
  -- The machines differ from the walk by at most `2⁻ⁿ`, which is added to the error and to Eve's advantage.
  choose b a m P efficient messages implements using walk_runs_in_polynomial_time F
  refine ⟨b, a, m, P, implements, efficient, fun n => by rw [messages]; omega, ?error, ?advantage⟩
  case error =>
    filter_upwards [correct] with n correct
    calc (P n).error
      _ ≤ error (walk F n (n / 2) n) + 1 / 2 ^ n := error_execution (P n) ▸ (implements n).error_le
      _ ≤ 1 / 2 ^ n + 1 / 2 ^ n := by gcongr
      _ = 2 / 2 ^ n := by ring
  case advantage =>
    -- The reduction runs Eve once, adds one gate, and loses a factor of 2.
    refine (secure.and Negligible.inv_two_pow.polynomially).of_reduces <|
      .linear (by monotonic) (by monotonic) (.const 1) (.const 1) (.const 2) <| .of_forall ?_
    rintro n S ε - ⟨secure, tiny⟩
    exact Secure.looks_uniform (((implements n).secure secure).mono (by omega) (by push_cast; linarith))

/-- **Theorem 1.1 (key agreement from code equivalence).** -/
theorem key_agreement_from_code_equivalence : Statements.KeyAgreementFromCodeEquivalence := fun F _ _ _ _ field hard =>
  let ⟨b, a, m, P, _, agreement⟩ := key_agreement_by_the_walk F field hard
  ⟨b, a, m, P, agreement⟩

/-- **Key agreement exists.** The error `2 · 2⁻ⁿ` is negligible. -/
theorem out_of_minicrypt : Statements.OutOfMinicrypt := by
  intro F _ _ _ _ field hard
  obtain ⟨b, a, m, P, efficient, messages, correct, secure⟩ := key_agreement_from_code_equivalence F field hard
  have negligible : Polynomially fun n _ ε => (P n).error ≤ ε :=
    Level.error_mul Negligible.inv_two_pow.polynomially (.const 2) (by simpa [div_eq_mul_inv] using correct)
  exact ⟨b, a, m, P, efficient, messages, negligible.and secure⟩

end WalkingOut
