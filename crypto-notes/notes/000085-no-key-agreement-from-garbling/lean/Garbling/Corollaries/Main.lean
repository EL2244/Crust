import Garbling.Corollaries.Statements
import Garbling.Corollaries.Usual
import Garbling.Corollaries.Weaker
import Garbling.Main

/-!
# Proofs of the corollaries

They use only the statement of Theorem 7.3, and so they also test that statement.
-/

namespace Garbling

theorem no_usual_of_no_construction {X : Primitive} (h : IsEmpty (Construction X)) : IsEmpty (UsualConstruction X) :=
  ⟨fun C => h.false C.toConstruction⟩

theorem noUsualConstruction : NoUsualConstruction :=
  let ⟨ℓ, empty⟩ := noKeyAgreementFromGarbling
  ⟨ℓ, fun L => no_usual_of_no_construction (empty L)⟩

theorem noUsualBlindConstruction : NoUsualBlindConstruction :=
  let ⟨ℓ, empty⟩ := noKeyAgreementFromBlindGarbling
  ⟨ℓ, fun L free => no_usual_of_no_construction (empty L free)⟩

theorem no_unpredictable_of_no_construction {X : Primitive} (h : IsEmpty (Construction X)) :
    IsEmpty (UnpredictableConstruction X) := ⟨fun C => h.false C.toConstruction⟩

theorem noUnpredictableConstruction : NoUnpredictableConstruction :=
  let ⟨ℓ, empty⟩ := noKeyAgreementFromGarbling
  ⟨ℓ, fun L => no_unpredictable_of_no_construction (empty L),
    fun L => no_unpredictable_of_no_construction ((provides_plainGarbling ℓ L).no_construction (empty _))⟩

theorem noUnpredictableBlindConstruction : NoUnpredictableBlindConstruction :=
  let ⟨ℓ, empty⟩ := noKeyAgreementFromBlindGarbling
  ⟨ℓ, fun L free => no_unpredictable_of_no_construction (empty L free)⟩

theorem noKeyAgreementFromPlainGarbling : NoKeyAgreementFromPlainGarbling :=
  let ⟨ℓ, empty⟩ := noKeyAgreementFromGarbling
  ⟨ℓ, fun L => (provides_plainGarbling ℓ L).no_construction (empty _)⟩

theorem noKeyAgreementFromOneWayFunctions : NoKeyAgreementFromOneWayFunctions :=
  let ⟨_, empty⟩ := noKeyAgreementFromGarbling
  (provides_oneWayFunction ⟨fun _ _ _ => .ret default, fun _ _ _ => trivial⟩ false).no_construction (empty _)

end Garbling
