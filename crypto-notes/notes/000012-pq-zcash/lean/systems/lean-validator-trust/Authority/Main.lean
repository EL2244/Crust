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
/-! All clauses but Takes, for any payer. -/
namespace ByteValidator
theorem boundsZ (Y : Payer) : Bounds (plainZ Y) := (partsZ Y).elim fun R => bounds_of (W := (mkZ Y).via Raws.of) (R.via _)
  (hop01_of _ fun _ _ h c x r bs => RealCalls.allU (fun p _ o _ => by rw [h p o]) c (Raws.of x) r bs) hop23 (hop45_of devOf_Z)
  (link_of _ fun c x r g bs _ e => let ⟨a, u, v⟩ := (plain Y).2 c x r g bs (Option.ne_none_iff_exists'.2 ⟨_, e⟩); ⟨_, a, rfl, u, v.symm⟩)
theorem joined_of {Y : Payer} (h : Takes (mkZ Y)) : Joined (plainZ Y) :=
  have f := Few.via (W := mkZ Y) Raws.of fewU; have r := Reals.via (W := mkZ Y) Raws.of reals; have a := Always.via (W := mkZ Y) Raws.of always
  ⟨apart, f, r, a, listed f a, calls_of apart r, plain Y, boundsZ Y, h.via _⟩
end ByteValidator
#print axioms ByteValidator.boundsZ
#print axioms ByteValidator.joined_of
