import Authority.AuthorityProofs.Join
import Authority.AuthorityProofs.TapeKeyHop
import Authority.AuthorityProofs.StalePointHop
import Authority.AuthorityProofs.DeviceHop
import Authority.AuthorityProofs.Link
import Authority.AuthorityProofs.ValidatorParts
import Authority.AuthorityProofs.Plain
import Authority.AuthorityProofs.Calls
import Validator.ValidatorProofs.Real
import Validator.ValidatorProofs.Apart
import Validator.ValidatorProofs.Always
/-! The clauses on V alone. -/
namespace ByteValidator
theorem boundsZ : Bounds theN := partsZ.elim fun R => bounds_of (W := mkZ.via Raws.of) (R.via _)
  (hop01_of _ fun _ _ h c x r bs => RealCalls.allU (fun p _ o _ => by rw [h p o]) c (Raws.of x) r bs) hop23 (hop45_of devOf_Z)
  (link_of _ fun c x r g bs _ e => let ⟨a, u, v⟩ := plain c x r g bs (Option.ne_none_iff_exists'.2 ⟨_, e⟩); ⟨_, a, rfl, u, v.symm⟩)
theorem base_of : Apart ∧ Few theN.1 ∧ Reals theN.1 ∧ Always theN.1 ∧ Listed theN.1 ∧ Calls theN :=
  have f := Few.via (W := mkZ) Raws.of fewU; have r := Reals.via (W := mkZ) Raws.of reals; have a := Always.via (W := mkZ) Raws.of always
  ⟨apart, f, r, a, listed f a, calls_of apart r⟩
end ByteValidator
#print axioms ByteValidator.boundsZ
#print axioms ByteValidator.base_of
