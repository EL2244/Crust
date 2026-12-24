import Theft
import MlDsaRelation
/-! ML-DSA as a registered scheme of Theft.lean. -/
namespace HiddenSigRelation
open Standards Standards.Fips204
variable [P : ParameterSet] (hγ : γ₂ = (q - 1) / 32)
/-- Keys, expansions, signatures and witnesses (z, E). -/
inductive Str
  | key (pk : PublicKey)
  | expanded (x : Expanded)
  | sig (σ : Signature)
  | wit (z : Vector Fips204.R ℓ) (E : Vector Fips204.R k)
  | none
variable {D : Type} (n : Nat) (frame : Msg D Str → Bits)
/-- frame gives the framed message M'. -/
def mldsa (Y : Sys D Str) : Sys D Str := { Y with
  exp := fun _ s => match s with
    | .key pk => ((expand pk).map .expanded).getD .none
    | _ => .none
  Ver := fun _ pk m s => ∃ p σ, pk = .key p ∧ s = .sig σ ∧ ML_DSA.Verify_internal p (frame m) σ = some true
  R := fun _ xk m w => ∃ x z E, xk = .expanded x ∧ w = .wit z E ∧ R hγ n x (frame m) z E
  dec := fun _ xk m w => match xk, w with
    | .expanded x, .wit z E =>
      if ok : (∀ i : Fin ℓ, Within (-(γ₁ - 1 : Nat)) γ₁ z[i]) ∧ ones (big E) ≤ ω then
        .sig (sigEncode (challenge hγ x (frame m) E) z (big E) ok)
      else .none
    | _, _ => .none }
/-- The field kf of a log holds for every key. -/
theorem mldsa_kf (Y a pk m w) :
    let Z := mldsa hγ n frame Y
    Z.R a (Z.exp a pk) m w → Z.Ver a pk m (Z.dec a (Z.exp a pk) m w) := by
  rintro Z ⟨x, z, E, e, rfl, r⟩
  rw [e]
  obtain pk | _ | _ | _ | _ := pk <;> try cases e
  have e' : expand pk = some x := by
    change ((expand pk).map Str.expanded).getD .none = _ at e
    cases h : expand pk <;> rw [h] at e <;> cases e; rfl
  obtain ⟨ok, v⟩ := R_sound hγ e' r
  exact ⟨_, _, rfl, dif_pos ok, v⟩
end HiddenSigRelation
#print axioms HiddenSigRelation.mldsa_kf
