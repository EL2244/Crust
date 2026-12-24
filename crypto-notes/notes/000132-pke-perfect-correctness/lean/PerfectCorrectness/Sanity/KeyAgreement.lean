import PerfectCorrectness.KeyAgreement.Runs
import Shared.Probability.Part

/-!
# Our two notions of key agreement lie on either side of the usual one

The library's key agreement has negligible error. It meets our hypothesis, and it follows from our conclusion.
-/

namespace PerfectCorrectness
open Complexity Cryptography Filter KeyAgreement

variable {μ : ℕ → ℕ}

theorem faultyKeyAgreementIn_of_keyAgreementIn {L : Level} [L.IsStandard] (h : KeyAgreementIn μ L) :
    FaultyKeyAgreementIn μ L := by
  obtain ⟨a, b, m, P, efficient, few, secure⟩ := h
  refine ⟨a, b, m, fun _ => 0, fun n => mapKey (P n) fun x _ => x, isEfficient_mapKey efficient (by efficient),
    .of_forall few, ?_, ?_⟩
  · filter_upwards [Level.polynomially secure (by monotonic) 1, eventually_ge_atTop 4] with n h large
    exact (error_mapKey _).trans (h.1.trans (one_div_natCast_le (S := 4) (by decide) (by simpa using large)))
  · refine Level.of_reduces secure <| .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) <|
      .of_forall fun n S ε _ ⟨error, secure⟩ => ?_
    exact KeyHidden.mapKey ((keyHidden_of_secure secure).mono (by omega) (by push_cast; linarith)) (by fun_prop)
      (law_bijective (Equiv.funUnique (Fin 1) F2).symm.bijective)

theorem PerfectKeyAgreementIn.keyAgreementExists (h : PerfectKeyAgreementIn μ) : KeyAgreementExists Polynomially := by
  obtain ⟨a, b, m, P, efficient, -, correct, secure⟩ := h (fun _ => 1) (by efficient)
  refine ⟨_, a, b, m, fun n => mapKey (P n) fun k => k 0, isEfficient_mapKey efficient (by efficient), fun _ => le_rfl,
    secure.imp (.of_forall fun n S ε secure => ?_)⟩
  have error := (error_mapKey fun k : Str 1 => k 0).trans_eq (correct n)
  exact ⟨error.trans (Indist.nonneg secure),
    (secure_of_keyHidden ((keyHidden_of_secure secure).mapKey (.apply 0) (law_apply 0))).mono le_rfl
      (by linarith [correct n])⟩

end PerfectCorrectness
